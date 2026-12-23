// Pass 2 of Stage 02's additive side-table resolver: links type-alias and conformance targets, then resolves declaration headers, statements, locals, expressions, patterns, and call routes into `ResolvedSideTable` using per-body transient scopes.

use super::ResolveSink;
use super::declarations::item_source_id;
use super::symbols::{
    NS_CONFORMANCE, NS_DOMAIN, NS_FIELD, NS_MATHEMATICAL, NS_TYPE, NS_VALUE, QualifiedNameLookup,
    SideTableSymbolIndex, SideTableSymbolKind, contains_double_colon, hash_and_check_sep,
    names_file_alias, with_identifier_path_segments, with_prefix_and_str_path_segments,
    with_str_path_segments,
};
use crate::source_symbols::is_builtin_type_spelling;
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

pub(crate) fn resolve_all_bodies(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    deferred_body_items: &[ItemHandle],
) {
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

    let mut remaining_deferred: Vec<(ItemHandle, SymbolId)> = Vec::new();
    let deferred_item_set: arena::FlatFnvMap<u32, ()> = if deferred_body_items.is_empty() {
        arena::FlatFnvMap::new()
    } else {
        let mut set = arena::FlatFnvMap::with_capacity(deferred_body_items.len());
        for &handle in deferred_body_items {
            set.insert(handle.arena_index(), ());
        }
        set
    };
    const PARALLEL_BODY_THRESHOLD: usize = 256;
    let workers = worker_budget::current_workers();
    let parallel_candidate =
        root_items.len() >= PARALLEL_BODY_THRESHOLD && workers > 1 && sink.member_types.is_none();
    let active_items: Vec<(ItemHandle, SymbolId)> = if parallel_candidate {
        let mut active = Vec::with_capacity(root_items.len());
        for &item_handle in root_items {
            if !deferred_item_set.is_empty()
                && deferred_item_set.contains_key(item_handle.arena_index())
                && let Some(symbol) = sink.item_symbol(item_handle)
            {
                remaining_deferred.push((item_handle, symbol));
                continue;
            }
            let source_id = item_source_id(ast, ast.root_item(item_handle));
            let module_scope = symbols.ensure_source_module(source_id);
            active.push((item_handle, module_scope));
        }
        active
    } else {
        Vec::new()
    };
    if active_items.len() >= PARALLEL_BODY_THRESHOLD {
        let was_frozen = symbols.is_frozen();
        let saved_builtins = symbols.freeze_for_parallel_bodies();
        let transient_base = symbols.next_transient_symbol_index();
        let base_parameter_symbols_len = 0usize;
        let chunk_count = (workers.saturating_mul(2))
            .clamp(2, 16)
            .min(active_items.len());
        let chunk_size = active_items.len().div_ceil(chunk_count);
        let dense_index = sink.dense_index;
        let base_side_table: &symbol_resolved_trees::side_table::ResolvedSideTable =
            &*sink.side_table;
        let base_symbols: &SideTableSymbolIndex = &*symbols;

        use worker_budget::prelude::*;
        type ChunkWrites = (Vec<(u32, u32)>, Vec<(u32, u32)>, Vec<(u32, u32)>);
        let chunk_results: Vec<(
            symbol_resolved_trees::side_table::ResolvedSideTable,
            ChunkWrites,
            usize,
            Vec<SymbolId>,
        )> = active_items
            .par_chunks(chunk_size)
            .map(|chunk_items| {
                let mut local_symbols = base_symbols.clone();
                local_symbols.set_transient_symbol_index(transient_base);
                let mut local_side_table = base_side_table.fork_for_body_chunk();
                let mut local_sink = ResolveSink {
                    dense_index,
                    side_table: &mut local_side_table,
                    member_types: None,
                    parallel_overlay: Some(super::ParallelBodyOverlay::with_capacity(
                        base_side_table,
                        chunk_items.len(),
                    )),
                    pending_expressions: Vec::new(),
                    recursion_depth: 0,
                    current_item: None,
                };
                for &(item_handle, module_scope) in chunk_items {
                    if let Some(overlay) = &mut local_sink.parallel_overlay {
                        overlay.begin_body();
                    }
                    local_symbols.begin_body_scope();
                    resolve_item_body(
                        ast,
                        &mut local_sink,
                        &mut local_symbols,
                        module_scope,
                        item_handle,
                    );
                    local_symbols.reset_body_scope();
                }
                let writes = local_sink
                    .parallel_overlay
                    .take()
                    .expect("parallel chunk holds body overlay")
                    .into_writes();
                drop(local_sink);
                let emitted = local_symbols
                    .next_transient_symbol_index()
                    .saturating_sub(transient_base);
                let builtins = local_symbols.take_transient_builtin_types();
                (local_side_table, writes, emitted, builtins)
            })
            .collect();

        let mut transient_delta = 0usize;
        let mut merged_builtins = Vec::new();
        for (chunk_table, (expr_writes, type_writes, local_writes), emitted, builtins) in
            chunk_results
        {
            sink.side_table.merge_body_chunk(
                chunk_table,
                base_parameter_symbols_len,
                &expr_writes,
                &type_writes,
                &local_writes,
                transient_base,
                transient_delta,
            );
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
        if !was_frozen {
            symbols.unfreeze_after_parallel_bodies(saved_builtins);
        }
    } else if parallel_candidate {
        for (item_handle, module_scope) in active_items {
            symbols.begin_body_scope();
            resolve_item_body(ast, sink, symbols, module_scope, item_handle);
            symbols.reset_body_scope();
        }
    } else {
        for &item_handle in root_items {
            if !deferred_item_set.is_empty()
                && deferred_item_set.contains_key(item_handle.arena_index())
                && let Some(symbol) = sink.item_symbol(item_handle)
            {
                remaining_deferred.push((item_handle, symbol));
                continue;
            }
            let source_id = item_source_id(ast, ast.root_item(item_handle));
            let module_scope = symbols.ensure_source_module(source_id);
            symbols.begin_body_scope();
            resolve_item_body(ast, sink, symbols, module_scope, item_handle);
            symbols.reset_body_scope();
        }
    }
    while !remaining_deferred.is_empty() {
        let mut deferred_symbol_set: arena::FlatFnvMap<u32, ()> =
            arena::FlatFnvMap::with_capacity(remaining_deferred.len());
        for &(_, symbol) in &remaining_deferred {
            deferred_symbol_set.insert(symbol.raw(), ());
        }
        let mut referenced_symbols: arena::FlatFnvMap<u32, ()> = arena::FlatFnvMap::new();
        for &sym_raw in sink.side_table.expr_syms.as_slice() {
            if sym_raw != 0 && deferred_symbol_set.contains_key(sym_raw) {
                referenced_symbols.insert(sym_raw, ());
            }
        }
        for &(_, selected) in &sink.side_table.selected_machines {
            let sym_raw = selected.raw();
            if deferred_symbol_set.contains_key(sym_raw) {
                referenced_symbols.insert(sym_raw, ());
            }
        }
        for entry in &sink.side_table.call_routes {
            if let CallRouteKind::ParameterMember(target) = entry.route.kind
                && deferred_symbol_set.contains_key(target.raw())
            {
                referenced_symbols.insert(target.raw(), ());
            }
        }
        let mut woken = Vec::new();
        for (index, &(item_handle, symbol)) in remaining_deferred.iter().enumerate() {
            if referenced_symbols.contains_key(symbol.raw()) {
                woken.push((index, item_handle));
            }
        }
        if woken.is_empty() {
            break;
        }
        for &(index, _) in woken.iter().rev() {
            remaining_deferred.remove(index);
        }
        for &(_, item_handle) in &woken {
            let source_id = item_source_id(ast, ast.root_item(item_handle));
            let module_scope = symbols.ensure_source_module(source_id);
            symbols.begin_body_scope();
            resolve_item_body(ast, sink, symbols, module_scope, item_handle);
            symbols.reset_body_scope();
        }
    }
    if !remaining_deferred.is_empty() {
        let mut existing_deferred: arena::FlatFnvMap<u32, ()> = arena::FlatFnvMap::with_capacity(
            sink.side_table.deferred_body_symbols.len() + remaining_deferred.len(),
        );
        for &existing in &sink.side_table.deferred_body_symbols {
            existing_deferred.insert(existing.raw(), ());
        }
        for (_, symbol) in remaining_deferred {
            if existing_deferred.insert(symbol.raw(), ()).is_none() {
                sink.side_table.deferred_body_symbols.push(symbol);
            }
        }
    }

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
            let param_name = symbols.intern_identifier(ast, &parameter.name);
            symbols.insert_symbol(
                SideTableSymbolKind::GenericConstParam,
                Some(scope),
                param_name,
                source_id,
                false,
                None,
            );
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
                    symbols.insert_symbol(
                        SideTableSymbolKind::Parameter,
                        Some(arrow_scope),
                        binder_name,
                        source_id,
                        false,
                        None,
                    );
                }
                resolve_expression(ast, sink, symbols, arrow_scope, source_id, body, false);
            }
            MathematicalDefinitionBody::Assumption => {}
        }
        symbols.reset_body_scope();
    }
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
                    for argument in &application.arguments {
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
            resolve_conformance_bounds(
                ast,
                sink,
                symbols,
                item_scope,
                source_id,
                &data.conformance_bounds,
            );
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
            let mut direct_field_names: Vec<u32> = Vec::new();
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
                        direct_field_names.push(field_name_id);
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
            for field_name in direct_field_names {
                symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(fact_scope),
                    field_name,
                    source_id,
                    false,
                    None,
                );
            }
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
                    (declaration.source_id == source_id
                        && definition.name.as_str(ast) == "CallingPolicy")
                        .then_some(policy)
                })();
                sink.side_table.calling_contracts.push((calling, contract));
            }
            resolve_conformance_bounds(
                ast,
                sink,
                symbols,
                item_scope,
                source_id,
                &trait_def.conformance_bounds,
            );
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
                    && let Some(Item::Trait(base)) = ast
                        .root_item_handles()
                        .iter()
                        .copied()
                        .find(|&handle| sink.item_symbol(handle) == Some(parent))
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
            let mut trait_field_names: Vec<u32> = Vec::new();
            for field in ast.items.trait_fields(trait_def.fields) {
                trait_field_names.push(symbols.intern_identifier(ast, &field.name));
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
            for field_name in trait_field_names {
                symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(fact_scope),
                    field_name,
                    source_id,
                    false,
                    None,
                );
            }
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
            resolve_conformance_bounds(
                ast,
                sink,
                symbols,
                item_scope,
                source_id,
                &alias.conformance_bounds,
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
                for argument in &application.arguments {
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
                                .side_table
                                .conformance_member_symbol(item_scope.raw(), ordinal)
                        {
                            sink.side_table.selected_machines.push((member, symbol));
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
                let param_name = symbols.intern_identifier(ast, &param.name);
                symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(measure_scope),
                    param_name,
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
    resolve_conformance_bounds(
        ast,
        sink,
        symbols,
        machine_scope,
        source_id,
        &machine.conformance_bounds,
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
            let param = ast.items.state_parameter(param_handle);
            if param.type_reference.is_valid() {
                let resolved = resolve_type_reference(
                    ast,
                    sink,
                    symbols,
                    state_scope,
                    source_id,
                    param.type_reference,
                );
                if state_ordinal == 0 && (machine.is_public || public_conformance.is_some()) {
                    check_interface_type(
                        ast,
                        sink,
                        symbols,
                        resolved,
                        param.name.source_span(),
                        public_conformance,
                    );
                }
            }
            let param_name_id = symbols.intern_identifier(ast, &param.name);
            if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                state_scope,
                param_name_id,
                SideTableSymbolKind::Parameter,
            ) {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::DuplicateParameter,
                    param.name.source_span(),
                    Some(existing),
                    Some(state_scope),
                );
                continue;
            }
            symbols.insert_symbol(
                SideTableSymbolKind::Parameter,
                Some(state_scope),
                param_name_id,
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
    let sig_scope = symbols.insert_symbol(
        SideTableSymbolKind::BlockScope,
        Some(owner_scope),
        0,
        source_id,
        false,
        None,
    );
    for param in ast.items.type_parameters(signature.type_parameters) {
        let name_id = symbols.intern_identifier(ast, &param.name);
        let kind = if param.kind.is_const_or_value() {
            SideTableSymbolKind::GenericConstParam
        } else {
            SideTableSymbolKind::GenericParam
        };
        let symbol = symbols.insert_symbol(kind, Some(sig_scope), name_id, source_id, false, None);
        sink.side_table
            .parameter_symbols
            .push((param.name.source_span(), symbol));
    }
    resolve_type_parameter_types(
        ast,
        sink,
        symbols,
        sig_scope,
        source_id,
        signature.type_parameters,
    );
    let body_scope = symbols.insert_symbol(
        SideTableSymbolKind::BlockScope,
        Some(sig_scope),
        0,
        source_id,
        false,
        None,
    );
    for &param_handle in ast.items.state_parameters(signature.parameters) {
        let param = ast.items.state_parameter(param_handle);
        if param.type_reference.is_valid() {
            resolve_type_reference(
                ast,
                sink,
                symbols,
                body_scope,
                source_id,
                param.type_reference,
            );
        }
        let name_id = symbols.intern_identifier(ast, &param.name);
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

fn resolve_conformance_bounds(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    bounds: &[syntax_trees::item::GenericConformanceBound],
) {
    for bound in bounds {
        if let QualifiedNameLookup::Resolved {
            symbol: required, ..
        } = symbols.resolve_path_str(
            sink.read_side_table(),
            scope,
            source_id,
            bound.trait_name.as_str(ast),
            NS_TYPE | NS_CONFORMANCE,
        ) && let Some(parameter) =
            symbols.lexical_candidate(scope, bound.binder.as_str(ast), NS_TYPE | NS_VALUE)
        {
            sink.side_table.parameter_bounds.push((parameter, required));
        } else {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::UndeclaredType,
                bound.trait_name.source_span(),
                None,
                None,
            );
        }
        for &arg in ast.type_references.type_reference_handles(bound.arguments) {
            resolve_generic_argument_type_reference(ast, sink, symbols, scope, source_id, arg);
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
                    let param_name_id = symbols.intern_identifier(ast, &param.name);
                    if let Some(param_sym) = symbols.find_direct_child_by_name_and_kind(
                        scope,
                        param_name_id,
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
                    let p = ast.items.state_parameter(handle);
                    if p.type_reference.is_valid() {
                        resolve_type_reference(
                            ast,
                            sink,
                            symbols,
                            scope,
                            source_id,
                            p.type_reference,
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
        let contract_scope = if contract.binding.is_some() || is_ensures {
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

fn resolve_mathematical_type(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: MathematicalTypeHandle,
) {
    if !handle.is_valid() {
        return;
    }
    if !sink.enter_depth(SourceSpan::new(source_id, source_text::Span::new(0, 0))) {
        return;
    }
    resolve_mathematical_type_inner(ast, sink, symbols, scope, source_id, handle);
    sink.leave_depth();
}

fn resolve_mathematical_type_inner(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: MathematicalTypeHandle,
) {
    match ast.items.mathematical_type(handle) {
        MathematicalTypeNode::Ordinary(type_ref) => {
            if type_ref.is_valid() {
                resolve_reference(
                    ast,
                    sink,
                    symbols,
                    scope,
                    source_id,
                    *type_ref,
                    TypePosition::Mathematical,
                );
            }
        }
        MathematicalTypeNode::Arrow {
            binder,
            domain,
            codomain,
        } => {
            resolve_mathematical_type(ast, sink, symbols, scope, source_id, *domain);
            let next_scope = if let Some(binder_ident) = binder {
                let block_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                let name_id = symbols.intern_identifier(ast, binder_ident);
                symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(block_scope),
                    name_id,
                    source_id,
                    false,
                    None,
                );
                block_scope
            } else {
                scope
            };
            resolve_mathematical_type(ast, sink, symbols, next_scope, source_id, *codomain);
        }
        MathematicalTypeNode::Application { callee, arguments } => {
            resolve_mathematical_type(ast, sink, symbols, scope, source_id, *callee);
            for &arg in ast.expressions.expression_handles(*arguments) {
                resolve_expression(ast, sink, symbols, scope, source_id, arg, false);
            }
        }
    }
}

fn resolve_generic_argument_type_reference(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
) -> Option<SymbolId> {
    resolve_reference(
        ast,
        sink,
        symbols,
        scope,
        source_id,
        handle,
        TypePosition::Argument,
    )
}

fn resolve_service_reach_reference(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
) -> Option<SymbolId> {
    resolve_reference(
        ast,
        sink,
        symbols,
        scope,
        source_id,
        handle,
        TypePosition::Reach,
    )
}

fn resolve_invocation_reference(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    invoke: TypeReferenceHandle,
) {
    if invoke.is_valid()
        && let TypeReferenceNode::Named(identifier) = ast.type_references.type_reference(invoke)
    {
        let text = identifier.as_str(ast);
        with_str_path_segments(text, |segments| {
            match symbols.resolve_qualified_path(
                sink.read_side_table(),
                scope,
                source_id,
                segments,
                NS_VALUE | NS_TYPE,
            ) {
                QualifiedNameLookup::Resolved { symbol, .. } => {
                    sink.bind_type_symbol(invoke, symbol);
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::UndeclaredIdentifier,
                        identifier.source_span(),
                        None,
                        Some(parent),
                    );
                }
                QualifiedNameLookup::NotFound => {
                    // `invokes |alias|::LeafBoundary` may name a package-private `boundary trait`
                    // declared in an imported module to declare the synchronous invocation ceiling;
                    // private non-trait declarations remain strictly refused.
                    let private_boundary_trait = (segments.len() == 2)
                        .then(|| {
                            let alias_name =
                                semantic_vocabulary::SourceLocator::alias_component(segments[0])?;
                            let alias_entry = symbols.lookup_file_alias(
                                sink.read_side_table(),
                                source_id,
                                alias_name,
                            )?;
                            let member_name_id = symbols.names.lookup(segments[1])?;
                            let child = symbols.find_direct_child_in_namespace(
                                alias_entry.target_scope,
                                member_name_id,
                                NS_TYPE,
                            )?;
                            (symbols.record(child)?.kind == SideTableSymbolKind::Trait)
                                .then_some(child)
                        })
                        .flatten();
                    if let Some(trait_symbol) = private_boundary_trait {
                        sink.bind_type_symbol(invoke, trait_symbol);
                    } else {
                        SideTableSymbolIndex::record_refusal(
                            sink.side_table,
                            ResolveRefusalKind::UndeclaredIdentifier,
                            identifier.source_span(),
                            None,
                            None,
                        );
                    }
                }
            }
        });
    } else {
        resolve_type_reference(ast, sink, symbols, scope, source_id, invoke);
    }
}

pub(crate) fn resolve_type_reference(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
) -> Option<SymbolId> {
    resolve_reference(
        ast,
        sink,
        symbols,
        scope,
        source_id,
        handle,
        TypePosition::Type,
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TypePosition {
    Type,
    Argument,
    Reach,
    Pattern,
    Mathematical,
}

fn resolve_reference(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
    position: TypePosition,
) -> Option<SymbolId> {
    if !handle.is_valid() {
        return None;
    }
    if let Some(existing) = sink.type_symbol(handle) {
        return Some(existing);
    }
    // Iteratively unwrap linear type spines (`Slice`, `Reference`, `Generic` single-arg
    // wrappers) on a heap stack so deep valid types (e.g. 1,000-level `[[...u8...]]` or
    // `Wrap<Wrap<...>>`) never grow the Rust call stack while still failing closed at
    // `MAX_ITERATIVE_DEPTH`.
    let mut current_handle = handle;
    let mut current_position = position;
    let mut returns_inner = true;
    let mut iterative_depth: u16 = 0;
    let mut deferred_generic_args: Vec<(TypeReferenceHandle, u16)> = Vec::new();
    let mut top_resolved: Option<SymbolId> = None;
    let mut top_recorded = false;
    loop {
        if !current_handle.is_valid() {
            break;
        }
        if let Some(existing) = sink.type_symbol(current_handle) {
            if !top_recorded && returns_inner {
                top_resolved = Some(existing);
            }
            break;
        }
        if iterative_depth >= ResolveSink::MAX_ITERATIVE_DEPTH {
            sink.record_depth_limit(SourceSpan::new(source_id, source_text::Span::new(0, 0)));
            break;
        }
        match ast.type_references.type_reference(current_handle) {
            TypeReferenceNode::Slice { element_type } => {
                returns_inner = false;
                current_handle = *element_type;
                current_position = TypePosition::Type;
                iterative_depth += 1;
            }
            TypeReferenceNode::Reference { referee, .. } => {
                current_handle = *referee;
                current_position = TypePosition::Type;
                iterative_depth += 1;
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                let arg_handles = ast.type_references.type_reference_handles(*arguments);
                if arg_handles.len() == 1 {
                    let base_symbol = resolve_named_or_generic_base(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        current_handle,
                        current_position,
                    );
                    if !top_recorded {
                        if returns_inner {
                            top_resolved = base_symbol;
                        }
                        top_recorded = true;
                    }
                    current_handle = arg_handles[0];
                    current_position = TypePosition::Argument;
                    returns_inner = false;
                    iterative_depth += 1;
                } else {
                    if !sink.enter_depth(SourceSpan::new(source_id, source_text::Span::new(0, 0))) {
                        break;
                    }
                    let resolved = resolve_reference_inner(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        current_handle,
                        current_position,
                    );
                    sink.leave_depth();
                    if !top_recorded && returns_inner {
                        top_resolved = resolved;
                    }
                    break;
                }
            }
            TypeReferenceNode::Named(_)
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {
                if !sink.enter_depth(SourceSpan::new(source_id, source_text::Span::new(0, 0))) {
                    break;
                }
                let resolved = resolve_reference_inner(
                    ast,
                    sink,
                    symbols,
                    scope,
                    source_id,
                    current_handle,
                    current_position,
                );
                sink.leave_depth();
                if !top_recorded && returns_inner {
                    top_resolved = resolved;
                }
                break;
            }
        }
    }
    let _ = &mut deferred_generic_args;
    top_resolved
}

// Match Omega's literal_application without rewriting syntax. Named widths
// and computed expressions still need the ordinary argument walk.
fn literal_boolean_width(
    ast: &SyntaxTrees,
    node: &TypeReferenceNode,
    text: &str,
) -> Result<Option<u64>, ResolveRefusalKind> {
    let TypeReferenceNode::Generic {
        lifetime_arguments,
        arguments,
        ..
    } = node
    else {
        return Ok(None);
    };
    if !text.starts_with("bool") || !is_builtin_type_spelling(text) {
        return Ok(None);
    }
    let invalid = ResolveRefusalKind::InvalidConstructorApplication;
    let [argument] = ast.type_references.type_reference_handles(*arguments) else {
        return Err(invalid);
    };
    if text != "bool" || !lifetime_arguments.is_empty() || !argument.is_valid() {
        return Err(invalid);
    }
    let TypeReferenceNode::ConstExpression(expr) = ast.type_references.type_reference(*argument)
    else {
        return Ok(None);
    };
    if !ast.expressions.contains_expression(*expr) {
        return Err(ResolveRefusalKind::InvalidHandle);
    }
    let ExpressionNode::Integer(literal) = ast.expressions.expression(*expr) else {
        return Ok(None);
    };
    if literal.landing().is_some() {
        return Ok(None);
    }
    literal
        .value_u64()
        .filter(|&width| width > 0)
        .map(Some)
        .ok_or(invalid)
}

fn resolve_named_or_generic_base(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
    position: TypePosition,
) -> Option<SymbolId> {
    let node = ast.type_references.type_reference(handle);
    let (TypeReferenceNode::Named(name)
    | TypeReferenceNode::Generic {
        base_name: name, ..
    }) = node
    else {
        return None;
    };
    let text = name.as_str(ast);
    let named = matches!(node, TypeReferenceNode::Named(_));
    let reach = named && position == TypePosition::Reach;
    if reach && text == "_" {
        return None;
    }
    let namespaces = match position {
        TypePosition::Argument => NS_TYPE | NS_VALUE | NS_MATHEMATICAL | NS_CONFORMANCE,
        TypePosition::Pattern => NS_TYPE | NS_VALUE,
        TypePosition::Mathematical => NS_TYPE | NS_MATHEMATICAL | NS_VALUE,
        TypePosition::Type | TypePosition::Reach => NS_TYPE,
    };
    let canonical;
    let (text, namespaces) = match literal_boolean_width(ast, node, text) {
        Ok(Some(width)) => {
            canonical = format!("bool{width}");
            (canonical.as_str(), NS_TYPE)
        }
        Ok(None) => (text, namespaces),
        Err(kind) => {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                kind,
                name.source_span(),
                None,
                None,
            );
            return None;
        }
    };
    let result = match symbols.resolve_path_str(
        sink.read_side_table(),
        scope,
        source_id,
        text,
        namespaces,
    ) {
        QualifiedNameLookup::Resolved { symbol, .. } => Ok(symbol),
        QualifiedNameLookup::UnknownMember { parent } => Err(Some(parent)),
        QualifiedNameLookup::NotFound
            if reach && !contains_double_colon(text) && !text.as_bytes().contains(&b'|') =>
        {
            symbols
                .lookup_core_service_in_reaches(text)
                .or_else(|| symbols.find_unique_public_top_level_trait(text))
                .ok_or(None)
        }
        QualifiedNameLookup::NotFound => Err(None),
    };
    let arguments = if let TypeReferenceNode::Generic { arguments, .. } = node {
        ast.type_references.type_reference_handles(*arguments)
    } else {
        &[]
    };
    match result {
        Ok(symbol) => {
            sink.bind_type_symbol(handle, symbol);
            validate_package_type_application(
                ast,
                sink,
                symbols,
                symbol,
                name.source_span(),
                arguments,
            );
        }
        Err(parent) => {
            if let Some(refusal) = with_str_path_segments(text, |segments| {
                private_import(sink, symbols, source_id, segments, name.source_span())
            }) {
                sink.side_table.record_refusal(refusal);
            } else {
                symbols.missing_type(sink.side_table, scope, handle, name.source_span(), parent);
            }
        }
    }
    result.ok()
}

fn resolve_reference_inner(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
    position: TypePosition,
) -> Option<SymbolId> {
    let node = ast.type_references.type_reference(handle);
    match node {
        TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => {
            let resolved = resolve_named_or_generic_base(
                ast, sink, symbols, scope, source_id, handle, position,
            );
            if let TypeReferenceNode::Generic { arguments, .. } = node {
                for &argument in ast.type_references.type_reference_handles(*arguments) {
                    resolve_generic_argument_type_reference(
                        ast, sink, symbols, scope, source_id, argument,
                    );
                }
            }
            resolved
        }
        TypeReferenceNode::StaticSelection(argument)
        | TypeReferenceNode::ConstructorCarrier(argument) => {
            let namespaces = if position == TypePosition::Argument {
                NS_TYPE | NS_VALUE
            } else {
                NS_TYPE
            };
            let resolved = resolve_static_machine_argument(
                ast, sink, symbols, scope, source_id, argument, namespaces,
            );
            if let Some(symbol) = resolved {
                sink.bind_type_symbol(handle, symbol);
            }
            resolved
        }
        TypeReferenceNode::Reference { referee, .. } => {
            resolve_type_reference(ast, sink, symbols, scope, source_id, *referee)
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let base_sym = resolve_type_reference(ast, sink, symbols, scope, source_id, *base_type);
            let constraints = ast.type_references.constraints(*constraints);
            let single = constraints.len() == 1;
            for (ordinal, domain_constraint) in constraints.iter().enumerate() {
                let domain_text = domain_constraint.name.as_str(ast);
                let mut domain_lookup = symbols.resolve_path_str(
                    sink.read_side_table(),
                    scope,
                    source_id,
                    domain_text,
                    NS_DOMAIN | NS_TYPE,
                );
                if matches!(
                    domain_lookup,
                    QualifiedNameLookup::NotFound | QualifiedNameLookup::UnknownMember { .. }
                ) && !domain_text.contains("::")
                    && !domain_text.starts_with('|')
                    && let Some(owner_sym) = base_sym
                    && let Some(owner_rec) = symbols.record(owner_sym)
                    && let Some(leaf_name_id) = symbols.names.lookup(domain_text)
                {
                    let candidate = symbols
                        .find_direct_child_in_namespace(owner_sym, leaf_name_id, NS_DOMAIN)
                        .or_else(|| {
                            owner_rec.parent().and_then(|owner_module| {
                                symbols.find_direct_domain_for_carrier(
                                    owner_module,
                                    leaf_name_id,
                                    symbols.domain_path_name_id(owner_sym),
                                    Some(owner_rec.name_id),
                                )
                            })
                        });
                    if let Some(domain_sym) = candidate
                        && let Some(domain_rec) = symbols.record(domain_sym)
                        && (domain_rec.source_id == source_id || domain_rec.is_public())
                    {
                        domain_lookup = QualifiedNameLookup::Resolved {
                            symbol: domain_sym,
                            call_route: None,
                            public_only: false,
                        };
                    }
                }
                match domain_lookup {
                    QualifiedNameLookup::Resolved { symbol, .. }
                        if symbols
                            .record(symbol)
                            .is_some_and(|row| row.kind == SideTableSymbolKind::Domain) =>
                    {
                        // A lone domain still names the constrained occurrence.
                        // The base type retains its own independent symbol.
                        if single {
                            sink.bind_type_symbol(handle, symbol);
                        }
                        if symbols.unique_domain_declaration(symbol) {
                            if !single && let Some(dependencies) = &mut sink.member_types {
                                dependencies.push(symbol);
                            }
                            if !sink.side_table.bind_constraint_domain(
                                sink.dense_index,
                                handle,
                                ordinal,
                                symbol,
                            ) {
                                SideTableSymbolIndex::record_refusal(
                                    sink.side_table,
                                    ResolveRefusalKind::InvalidHandle,
                                    domain_constraint.name.source_span(),
                                    Some(symbol),
                                    None,
                                );
                            }
                        }
                    }
                    QualifiedNameLookup::NotFound | QualifiedNameLookup::UnknownMember { .. } => {
                        SideTableSymbolIndex::record_refusal(
                            sink.side_table,
                            ResolveRefusalKind::UndeclaredType,
                            domain_constraint.name.source_span(),
                            None,
                            None,
                        )
                    }
                    QualifiedNameLookup::Resolved { .. } => {}
                }
                for &arg in ast
                    .type_references
                    .type_reference_handles(domain_constraint.arguments)
                {
                    resolve_generic_argument_type_reference(
                        ast, sink, symbols, scope, source_id, arg,
                    );
                }
            }
            base_sym
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            resolve_type_reference(ast, sink, symbols, scope, source_id, *element_type);
            match length {
                FixedArrayLength::ConstParameter(ident) | FixedArrayLength::ConstCall(ident) => {
                    let text = ident.as_str(ast);
                    match symbols.resolve_path_str(
                        sink.read_side_table(),
                        scope,
                        source_id,
                        text,
                        NS_VALUE | NS_TYPE,
                    ) {
                        QualifiedNameLookup::Resolved { symbol, .. } => {
                            sink.bind_type_symbol(handle, symbol);
                        }
                        QualifiedNameLookup::NotFound
                        | QualifiedNameLookup::UnknownMember { .. } => {
                            SideTableSymbolIndex::record_refusal(
                                sink.side_table,
                                ResolveRefusalKind::UndeclaredIdentifier,
                                ident.source_span(),
                                None,
                                None,
                            )
                        }
                    }
                }
                FixedArrayLength::Expression(length_ref) => {
                    resolve_type_reference(ast, sink, symbols, scope, source_id, *length_ref);
                }
                FixedArrayLength::Literal(_) => {}
            }
            None
        }
        TypeReferenceNode::Slice { element_type } => {
            resolve_type_reference(ast, sink, symbols, scope, source_id, *element_type);
            None
        }
        TypeReferenceNode::Callable { signature } => {
            if signature.is_valid() {
                let sig = ast.items.state_signature(*signature);
                resolve_state_signature(ast, sink, symbols, scope, source_id, sig);
            }
            None
        }
        TypeReferenceNode::ConstExpression(expr) => {
            resolve_expression(ast, sink, symbols, scope, source_id, *expr, false)
        }
        TypeReferenceNode::SomeOpening(ident) => {
            if is_builtin_type_spelling(ident.as_str(ast)) {
                sink.side_table.record_refusal(ResolveRefusal {
                    kind: ResolveRefusalKind::BindingNameConflict,
                    span: ident.source_span(),
                    existing_symbol: None,
                    related_symbol: None,
                    type_lookup: Some(TypeLookup::BuiltinSomeOpening(handle)),
                });
                return None;
            }
            let name_id = symbols.intern_identifier(ast, ident);
            if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                scope,
                name_id,
                SideTableSymbolKind::GenericParam,
            ) {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::BindingNameConflict,
                    ident.source_span(),
                    Some(existing),
                    None,
                );
                return None;
            }
            let sym = symbols.insert_symbol(
                SideTableSymbolKind::GenericParam,
                Some(scope),
                name_id,
                source_id,
                false,
                None,
            );
            sink.bind_type_symbol(handle, sym);
            Some(sym)
        }
        TypeReferenceNode::Unit => {
            let unit = symbols.lexical_candidate(SymbolId::ROOT, "Unit", NS_TYPE);
            if let Some(symbol) = unit {
                sink.bind_type_symbol(handle, symbol);
            }
            unit
        }
    }
}

fn validate_package_type_application(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &SideTableSymbolIndex,
    base_symbol: SymbolId,
    base_span: SourceSpan,
    arg_handles: &[TypeReferenceHandle],
) {
    let target = symbols.follow_alias_target(base_symbol);
    let Some(item_handle) = symbols.item_handle(target) else {
        return;
    };
    let type_params = match ast.root_item(item_handle) {
        Item::Data(data) => ast.items.type_parameters(data.type_parameters),
        Item::TypeAlias(alias) => ast.items.type_parameters(alias.type_parameters),
        Item::Capability(_)
        | Item::Conformance(_)
        | Item::Const(_)
        | Item::Domain(_)
        | Item::Measure(_)
        | Item::Package(_)
        | Item::Use(_)
        | Item::Machine(_)
        | Item::Trait(_) => return,
    };
    if type_params.is_empty() && arg_handles.is_empty() {
        return;
    }
    let hidden_some_count = type_params
        .iter()
        .filter(|param| matches!(param.kind, TypeParameterKind::SomeType))
        .count();
    let public_count = type_params.len().saturating_sub(hidden_some_count);

    // The parser stores lifetime arguments separately from the type arguments.
    if arg_handles.iter().any(|&argument| {
        matches!(
            ast.type_references.type_reference(argument),
            TypeReferenceNode::SomeOpening(_)
        )
    }) {
        if arg_handles.len() > type_params.len() {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::InvalidConstructorApplication,
                base_span,
                None,
                Some(target),
            );
            return;
        }
        for (arg_index, &arg_handle) in arg_handles.iter().enumerate() {
            if let TypeReferenceNode::SomeOpening(ident) =
                ast.type_references.type_reference(arg_handle)
                && !matches!(
                    type_params.get(arg_index).map(|param| &param.kind),
                    Some(TypeParameterKind::SomeType)
                )
            {
                sink.side_table.record_refusal(ResolveRefusal {
                    kind: ResolveRefusalKind::InvalidConstructorApplication,
                    span: ident.source_span(),
                    existing_symbol: None,
                    related_symbol: Some(target),
                    type_lookup: Some(TypeLookup::SomeOpeningSlot),
                });
            }
        }
    } else if hidden_some_count > 0 && arg_handles.len() != public_count {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::InvalidConstructorApplication,
            base_span,
            None,
            Some(target),
        );
    }
}

fn resolve_applied_member(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    symbol: SymbolId,
    span: SourceSpan,
    member: Option<&StaticMachineArgument>,
) -> Option<SymbolId> {
    let Some(member) = member.filter(|_| {
        symbols
            .record(symbol)
            .is_some_and(|record| record.kind == SideTableSymbolKind::Conformance)
    }) else {
        return Some(symbol);
    };
    let [name] = member.path.as_ref() else {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::UndeclaredIdentifier,
            span,
            None,
            Some(symbol),
        );
        return None;
    };
    let member_name = symbols.intern_identifier(ast, name);
    let Some(selected) = symbols.find_direct_child_by_name_and_kind(
        symbol,
        member_name,
        SideTableSymbolKind::Machine,
    ) else {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::UndeclaredIdentifier,
            name.source_span(),
            None,
            Some(symbol),
        );
        return None;
    };

    Some(selected)
}
/// Diagnose an inaccessible owner without granting access to its members.
fn private_import(
    sink: &ResolveSink<'_>,
    symbols: &SideTableSymbolIndex,
    source_id: SourceId,
    segments: &[&str],
    span: SourceSpan,
) -> Option<ResolveRefusal> {
    let [qualifier, owner, ..] = segments else {
        return None;
    };
    let alias = semantic_vocabulary::SourceLocator::alias_component(qualifier)?;
    let binding = symbols.lookup_file_alias(sink.read_side_table(), source_id, alias)?;
    let symbol = symbols.find_direct_child_in_namespace(
        binding.target_scope,
        symbols.names.lookup(owner)?,
        NS_VALUE | NS_TYPE,
    )?;
    let record = symbols.record(symbol)?;
    if record.is_public() {
        return None;
    }
    let type_lookup = if record.kind == SideTableSymbolKind::Data {
        Some(TypeLookup::PrivateData(symbols.item_handle(symbol)?))
    } else if matches!(
        record.kind,
        SideTableSymbolKind::Machine | SideTableSymbolKind::Trait
    ) {
        None
    } else {
        return None;
    };
    Some(ResolveRefusal {
        kind: ResolveRefusalKind::PrivateInterface,
        span,
        existing_symbol: Some(symbol),
        related_symbol: None,
        type_lookup,
    })
}

fn resolve_static_machine_argument(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    argument: &StaticMachineArgument,
    namespace_mask: u32,
) -> Option<SymbolId> {
    if argument.type_reference.is_valid() {
        return resolve_generic_argument_type_reference(
            ast,
            sink,
            symbols,
            scope,
            source_id,
            argument.type_reference,
        );
    }
    if let Some(application) = &argument.application {
        for sub_arg in &application.arguments {
            resolve_static_machine_argument(
                ast,
                sink,
                symbols,
                scope,
                source_id,
                sub_arg,
                NS_TYPE | NS_VALUE | NS_CONFORMANCE,
            );
        }
    }
    if argument.path.is_empty() {
        return None;
    }
    with_identifier_path_segments(ast, &argument.path, |segments| {
        if segments.len() == 1 && matches!(segments[0], "true" | "false") {
            return None;
        }
        let lookup = if segments.len() == 1 {
            let arg_span = argument.path[0].source_span();
            let pinned_param = if !arg_span.span.is_empty() {
                let matches_pinned_sym = |param_sym: SymbolId| {
                    symbols.record(param_sym).is_some_and(|record| {
                        matches!(
                            record.kind,
                            SideTableSymbolKind::GenericParam
                                | SideTableSymbolKind::GenericConstParam
                        ) && record.parent().is_some_and(|owner| {
                            let mut cursor = Some(scope);
                            let mut depth = 0usize;
                            while let Some(cur) = cursor {
                                if cur == owner {
                                    return true;
                                }
                                if depth >= 64 {
                                    break;
                                }
                                depth += 1;
                                cursor = symbols.record(cur).and_then(|r| r.parent());
                            }
                            false
                        })
                    })
                };
                if let Some(overlay) = &mut sink.parallel_overlay {
                    overlay
                        .find_matching_parameter_symbol(
                            &sink.side_table.parameter_symbols,
                            arg_span,
                            matches_pinned_sym,
                        )
                        .or_else(|| {
                            overlay
                                .base_side_table
                                .parameter_symbols
                                .iter()
                                .find(|&&(decl_span, param_sym)| {
                                    decl_span == arg_span && matches_pinned_sym(param_sym)
                                })
                                .map(|&(_, param_sym)| param_sym)
                        })
                } else {
                    sink.side_table
                        .parameter_symbols
                        .iter()
                        .find(|&&(decl_span, param_sym)| {
                            decl_span == arg_span && matches_pinned_sym(param_sym)
                        })
                        .map(|&(_, param_sym)| param_sym)
                }
            } else {
                None
            };
            if let Some(symbol) = pinned_param {
                QualifiedNameLookup::Resolved {
                    symbol,
                    call_route: None,
                    public_only: false,
                }
            } else {
                symbols.resolve_qualified_path(
                    sink.read_side_table(),
                    scope,
                    source_id,
                    segments,
                    namespace_mask | NS_CONFORMANCE,
                )
            }
        } else {
            symbols.resolve_qualified_path(
                sink.read_side_table(),
                scope,
                source_id,
                segments,
                namespace_mask | NS_CONFORMANCE,
            )
        };
        match lookup {
            QualifiedNameLookup::Resolved { symbol, .. } => {
                let symbol = resolve_applied_member(
                    ast,
                    sink,
                    symbols,
                    symbol,
                    argument.path[0].source_span(),
                    argument
                        .application
                        .as_ref()
                        .and_then(|application| ast.expressions.static_member(application.member)),
                )?;
                if let Some(name) = argument.path.last()
                    && let Some(declaration) = symbols.record(symbol)
                {
                    let descriptor = match declaration.kind {
                        SideTableSymbolKind::Data => StaticDescriptor::Data(symbol),
                        SideTableSymbolKind::Machine => StaticDescriptor::Machine(symbol),
                        SideTableSymbolKind::Conformance => StaticDescriptor::Conformance {
                            symbol,
                            implemented_trait: declaration.alias_target_symbol(),
                        },
                        SideTableSymbolKind::Root
                        | SideTableSymbolKind::Module
                        | SideTableSymbolKind::State
                        | SideTableSymbolKind::Trait
                        | SideTableSymbolKind::Domain
                        | SideTableSymbolKind::BuiltinType
                        | SideTableSymbolKind::TypeAlias
                        | SideTableSymbolKind::Constant
                        | SideTableSymbolKind::Capability
                        | SideTableSymbolKind::GenericParam
                        | SideTableSymbolKind::Parameter
                        | SideTableSymbolKind::Local
                        | SideTableSymbolKind::Variant
                        | SideTableSymbolKind::Field
                        | SideTableSymbolKind::LifetimeParam
                        | SideTableSymbolKind::BlockScope
                        | SideTableSymbolKind::PatternBinding
                        | SideTableSymbolKind::MathematicalDefinition
                        | SideTableSymbolKind::Proposition
                        | SideTableSymbolKind::BuiltinFunction
                        | SideTableSymbolKind::Measure
                        | SideTableSymbolKind::GenericConstParam
                        | SideTableSymbolKind::FixedCore
                        | SideTableSymbolKind::Namespace => StaticDescriptor::Declaration(symbol),
                    };
                    if sink
                        .side_table
                        .bind_static_descriptor(name.source_span(), descriptor)
                    {
                        return Some(symbol);
                    }
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::InvalidHandle,
                        name.source_span(),
                        Some(symbol),
                        None,
                    );
                    return None;
                }
                Some(symbol)
            }
            QualifiedNameLookup::UnknownMember { parent } => {
                let span = argument
                    .path
                    .last()
                    .map_or(SourceSpan::default(), |ident| ident.source_span());
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    if (namespace_mask & NS_TYPE) != 0 && (namespace_mask & NS_VALUE) == 0 {
                        ResolveRefusalKind::UndeclaredType
                    } else {
                        ResolveRefusalKind::UndeclaredIdentifier
                    },
                    span,
                    None,
                    Some(parent),
                );
                None
            }
            QualifiedNameLookup::NotFound => {
                if let Some(refusal) = private_import(
                    sink,
                    symbols,
                    source_id,
                    segments,
                    argument.path[0].source_span(),
                ) {
                    sink.side_table.record_refusal(refusal);
                    return None;
                }
                let span = argument
                    .path
                    .first()
                    .map_or(SourceSpan::default(), |ident| ident.source_span());
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    if (namespace_mask & NS_TYPE) != 0 && (namespace_mask & NS_VALUE) == 0 {
                        ResolveRefusalKind::UndeclaredType
                    } else {
                        ResolveRefusalKind::UndeclaredIdentifier
                    },
                    span,
                    None,
                    None,
                );
                None
            }
        }
    })
}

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

fn resolve_statement(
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
                && let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                    scope,
                    local_name_id,
                    SideTableSymbolKind::Local,
                )
            {
                sink.side_table.record_refusal(ResolveRefusal {
                    kind: ResolveRefusalKind::DuplicateDeclaration,
                    span: local.name.source_span(),
                    existing_symbol: Some(existing),
                    related_symbol: Some(scope),
                    type_lookup: Some(TypeLookup::DuplicateLocal(handle)),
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

            for field in ast.expressions.match_fields(local.pattern_fields) {
                if let MatchFieldAction::Bind(bound_ident) = &field.action {
                    let bound_name = symbols.intern_identifier(ast, bound_ident);
                    symbols.insert_symbol(
                        SideTableSymbolKind::PatternBinding,
                        Some(scope),
                        bound_name,
                        source_id,
                        false,
                        None,
                    );
                }
            }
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
            for arm in &dispatch.arms {
                let arm_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                for slot in &arm.patterns {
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

fn resolve_expression(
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
                for arg in &app.arguments {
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
            resolve_expression(ast, sink, symbols, scope, source_id, binary.left, false);
            resolve_expression(ast, sink, symbols, scope, source_id, binary.right, false);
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
            && symbols.is_build_scope_source(symbols.record(binding.target_scope)?.source_id)
        {
            return None;
        }
        return Some(operation);
    }
    // Also allow bare package-alias product selectors such as `api::Status::Ready`
    // when the leading segment does not refer to a Build-scope file alias.
    if let Some(binding) = symbols.lookup_file_alias(sink.read_side_table(), source_id, first_text)
        && symbols.is_build_scope_source(symbols.record(binding.target_scope)?.source_id)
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
        || owner.source_id != callee.source_id
        || variant.source_id != callee.source_id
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
            NS_TYPE | NS_VALUE,
        );
    }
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

    let resolved_callee = if call.callee.is_valid() {
        if let ExpressionNode::Name {
            members,
            application,
        } = ast.expressions.expression(call.callee)
        {
            if let Some(app) = application {
                for arg in &app.arguments {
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
                        if symbols
                            .record(parent)
                            .is_some_and(|record| record.kind == SideTableSymbolKind::Conformance)
                            && let [.., owner, _] = member_idents
                        {
                            sink.side_table.record_refusal(ResolveRefusal {
                                kind: ResolveRefusalKind::UndeclaredIdentifier,
                                span: owner.source_span(),
                                existing_symbol: None,
                                related_symbol: Some(parent),
                                type_lookup: Some(TypeLookup::ImplementationOperation(call.callee)),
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

fn check_ambiguous_case_domain_membership(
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
