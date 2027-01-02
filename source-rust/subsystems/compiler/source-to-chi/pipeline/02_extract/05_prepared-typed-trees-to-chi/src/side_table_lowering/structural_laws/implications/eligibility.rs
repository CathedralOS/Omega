// Declaration-identity eligibility and dependency-order topological sorting for
// named mathematical definitions (`wiki/spec/proofs/mathematical_bindings.md`, `#30675`).
//
// Determines which `MathematicalDefinition` items enter `MathematicalSignature`
// strictly from resolved declaration identity and typed dependencies rather than
// body-shape heuristics, then orders eligible declarations so every dependency
// precedes its dependents.

use super::*;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use syntax_trees::declarations::ItemHandle;
use syntax_trees::expression::{
    BinaryOperator, MatchFieldAction, MatchPattern, StaticMachineArgument,
};
use syntax_trees::item::{DataMember, DataProperties, ProofFact, TypeParameter, TypeParameterKind};
use terminal_check_tables::mathematics::MathematicalExportSelection;

#[derive(Clone, Copy)]
pub(super) enum ContractDefinitionKind {
    Predicate(Option<TypeReferenceHandle>),
    ScalarValue,
}

#[derive(Clone, Copy)]
pub(super) enum MathDeclarationSource {
    Definition(arena::Handle<syntax_trees::item::MathematicalDefinition>),
    BoundaryAssumption(ItemHandle),
}

pub(super) type EligibleDefinitionEntry = (
    SymbolId,
    MathDeclarationSource,
    Option<(ExpressionHandle, ContractDefinitionKind)>,
);

fn math_source_name_span(
    syntax: &syntax_trees::SyntaxTrees,
    source: MathDeclarationSource,
) -> source_text::SourceSpan {
    match source {
        MathDeclarationSource::Definition(handle) => syntax
            .root_mathematical_definition(handle)
            .name
            .source_span(),
        MathDeclarationSource::BoundaryAssumption(handle) => match syntax.root_item(handle) {
            Item::Machine(machine) => machine.name.source_span(),
            _ => source_text::SourceSpan::default(),
        },
    }
}

fn check_boundary_assumption(
    context: &SideTableContext<'_>,
    machine: &Machine,
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
) -> bool {
    let syntax = context.syntax;
    let Some(&entry_state) = syntax.items.state_handles(machine.states).first() else {
        return false;
    };
    let state = syntax.items.state(entry_state);
    let mut local_params: Vec<SymbolId> = Vec::new();
    let mut representable = true;
    for parameter in syntax.items.type_parameters(machine.type_parameters) {
        representable &= check_static_parameter(
            context,
            parameter,
            &mut local_params,
            symbol_to_index,
            active_data,
            deps,
            /*allow_plain_type=*/ false,
            /*allow_const_level=*/ false,
        );
    }
    for &param_handle in syntax.items.state_parameters(state.parameters) {
        let param = syntax.items.state_parameter(param_handle);
        representable &= check_type_reference(
            context,
            param.type_reference,
            &local_params,
            symbol_to_index,
            active_data,
            deps,
            /*in_level=*/ false,
        );
        if let Some(sym) = context.resolved.parameter_symbol(param.name.source_span()) {
            local_params.push(sym);
        }
    }
    representable &= check_type_reference(
        context,
        state.return_type,
        &local_params,
        symbol_to_index,
        active_data,
        deps,
        /*in_level=*/ false,
    );
    representable
}

fn is_ordinary_scalar_boundary_assumption(
    context: &SideTableContext<'_>,
    machine: &Machine,
) -> bool {
    let syntax = context.syntax;
    let Some(&entry_state) = syntax.items.state_handles(machine.states).first() else {
        return false;
    };
    let state = syntax.items.state(entry_state);
    for parameter in syntax.items.type_parameters(machine.type_parameters) {
        match parameter.kind {
            TypeParameterKind::Type => {}
            TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference } => {
                if parameter.bounds != DataProperties::default()
                    || (type_reference.is_valid()
                        && is_foundation_type_ref(context, type_reference))
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    for &param_handle in syntax.items.state_parameters(state.parameters) {
        let param = syntax.items.state_parameter(param_handle);
        if !param.type_reference.is_valid()
            || has_non_shared_reference(syntax, param.type_reference)
            || is_foundation_type_ref(context, param.type_reference)
        {
            return false;
        }
    }
    state.return_type.is_valid()
        && !has_non_shared_reference(syntax, state.return_type)
        && !is_foundation_type_ref(context, state.return_type)
}

pub(super) fn ordered_eligible_definition_groups(
    context: &SideTableContext<'_>,
    subject_sources: Option<&[bool]>,
    standalone_signature: bool,
    selected_exports: &[MathematicalExportSelection],
    entry: MachineId,
) -> Checked<Vec<Vec<EligibleDefinitionEntry>>> {
    let syntax = context.syntax;
    let math_def_count = context.resolved.mathematical_definitions.len();
    let mut all_defs: Vec<(SymbolId, MathDeclarationSource)> = context
        .resolved
        .mathematical_definitions
        .iter()
        .map(|&(symbol, handle)| (symbol, MathDeclarationSource::Definition(handle)))
        .collect();
    for &item_handle in syntax.root_item_handles() {
        let Item::Machine(machine) = syntax.root_item(item_handle) else {
            continue;
        };
        let Some(symbol) = context
            .resolved
            .item_symbol(context.dense_index, item_handle)
        else {
            continue;
        };
        let has_ensures = syntax
            .items
            .capability_contracts(machine.contracts)
            .iter()
            .any(|contract| {
                matches!(
                    contract.kind,
                    syntax_trees::item::CapabilityContractKind::Ensures
                )
            });
        if !has_ensures
            && crate::side_table_lowering::declarations::is_standalone_mathematical_assumption(
                context,
                symbol.raw(),
                machine,
            )
        {
            all_defs.push((
                symbol,
                MathDeclarationSource::BoundaryAssumption(item_handle),
            ));
        }
    }
    let count = all_defs.len();
    if count == 0 {
        if let Some(missing) = selected_exports.first() {
            return Err(crate::reject(
                entry,
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                format!(
                    "selected mathematical export `{}` was not found in resolved mathematical definitions",
                    missing.canonical_name
                ),
            ));
        }
        return Ok(Vec::new());
    }

    let mut symbol_to_index: Vec<(SymbolId, usize)> = all_defs
        .iter()
        .enumerate()
        .map(|(index, &(symbol, _))| (symbol, index))
        .collect();
    symbol_to_index.sort_unstable_by_key(|&(symbol, _)| symbol.raw());

    let mut required = context.required_mathematics.to_vec();
    if required.len() != math_def_count {
        return Err(
            Unserved::Declaration("missing mathematical definition roots").at_machine(entry),
        );
    }
    required.resize(count, false);
    // A standalone signature owns the whole syntax tree. A compile-time
    // invocation without a source map owns only its reachable dependencies.
    if subject_sources.is_none() && context.sources.is_none() {
        if standalone_signature {
            required.fill(true);
        }
    } else {
        for (index, &(_, source)) in all_defs.iter().enumerate() {
            let span = math_source_name_span(syntax, source);
            let subject = match subject_sources {
                Some(mask) => mask.get(span.source_id.0).copied(),
                None => context
                    .sources
                    .and_then(|files| files.get(span.source_id))
                    .map(|file| file.origin == source_admission::SourceOrigin::User),
            };
            required[index] |= subject.ok_or_else(|| {
                crate::reject(
                    entry,
                    crate::SourceOrigin::of(span),
                    "missing mathematical definition subject membership".to_owned(),
                )
            })?;
        }
    }
    let mut is_selected_export = vec![false; count];
    for selection in selected_exports {
        let Some(root_index) = lookup_math_def_handle(&symbol_to_index, selection.symbol) else {
            return Err(crate::reject(
                entry,
                crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
                format!(
                    "selected mathematical export `{}` was not found in resolved mathematical definitions",
                    selection.canonical_name
                ),
            ));
        };
        is_selected_export[root_index] = true;
        required[root_index] = true;
    }

    let quotient_relations = collect_quotient_relation_symbols(context);

    // Follow requirements towards dependencies. A failed representation check
    // cannot remove a root or any of its callers from the validation subject.
    let mut pending: Vec<_> = (0..count).rev().filter(|&index| required[index]).collect();
    if pending.is_empty() {
        return Ok(Vec::new());
    }
    let mut deps = vec![Vec::new(); count];
    let mut contract_kind: Vec<Option<(ExpressionHandle, ContractDefinitionKind)>> =
        vec![None; count];
    let mut structural_only = vec![false; count];
    let mut structural_machines: Vec<Option<(source_text::SourceSpan, SymbolId)>> =
        vec![None; count];
    let mut active_data = Vec::new();
    while let Some(index) = pending.pop() {
        let (def_symbol, def_source) = all_defs[index];
        let mut references = References {
            definitions: &mut deps[index],
            machine: None,
        };
        match def_source {
            MathDeclarationSource::BoundaryAssumption(item_handle) => {
                let Item::Machine(machine) = syntax.root_item(item_handle) else {
                    continue;
                };
                if !check_boundary_assumption(
                    context,
                    machine,
                    &symbol_to_index,
                    &mut active_data,
                    &mut references,
                ) {
                    if !is_selected_export[index]
                        && is_ordinary_scalar_boundary_assumption(context, machine)
                    {
                        deps[index].clear();
                        contract_kind[index] = Some((
                            ExpressionHandle::invalid(),
                            ContractDefinitionKind::ScalarValue,
                        ));
                    } else {
                        return Err(crate::reject(
                            entry,
                            crate::SourceOrigin::of(machine.name.source_span()),
                            format!(
                                "mathematical assumption `{}` is not representable in the mathematical kernel",
                                machine.name.as_str(syntax)
                            ),
                        ));
                    }
                }
            }
            MathDeclarationSource::Definition(def_handle) => {
                let definition = syntax.root_mathematical_definition(def_handle);
                if !is_selected_export[index]
                    && is_structural_quotient_relation(
                        context,
                        def_symbol,
                        definition,
                        &quotient_relations,
                    )
                {
                    let mut found_machine = None;
                    if !check_structural_definition_body(
                        context,
                        definition,
                        &symbol_to_index,
                        &mut references,
                        &mut found_machine,
                    ) {
                        return Err(reject_unrepresentable_definition(
                            context,
                            entry,
                            definition,
                            references.machine,
                        ));
                    }
                    structural_only[index] = true;
                    structural_machines[index] = found_machine;
                } else if !check_definition(
                    context,
                    definition,
                    &symbol_to_index,
                    &mut active_data,
                    &mut references,
                ) {
                    let kernel_machine = references.machine;
                    let mut structural_ok = false;
                    if !is_selected_export[index]
                        && is_structural_or_contract_candidate(context, definition)
                    {
                        deps[index].clear();
                        let mut structural_refs = References {
                            definitions: &mut deps[index],
                            machine: None,
                        };
                        let mut found_machine = None;
                        if check_structural_definition_body(
                            context,
                            definition,
                            &symbol_to_index,
                            &mut structural_refs,
                            &mut found_machine,
                        ) {
                            structural_only[index] = true;
                            structural_machines[index] = found_machine;
                            structural_ok = true;
                        } else {
                            return Err(reject_unrepresentable_definition(
                                context,
                                entry,
                                definition,
                                structural_refs.machine.or(kernel_machine),
                            ));
                        }
                    }
                    if !structural_ok {
                        let name = definition.name.as_str(syntax);
                        if kernel_machine.is_some() {
                            return Err(reject_unrepresentable_definition(
                                context,
                                entry,
                                definition,
                                kernel_machine,
                            ));
                        }
                        if let Some((body, kind)) = contract_definition(context, definition) {
                            deps[index].clear();
                            let mut symbols = Vec::new();
                            crate::side_table_lowering::declarations::collect_machine_refs_in_expr(
                                context,
                                body,
                                &mut symbols,
                            );
                            let mut uses_proof_foundation = false;
                            for raw in symbols {
                                let Some(symbol) = SymbolId::new(raw) else {
                                    return Err(Unserved::Expression(
                                        "invalid predicate reference",
                                    )
                                    .at_machine(entry));
                                };
                                if let Some(dependency) = lookup_math_def(&symbol_to_index, symbol)
                                {
                                    deps[index].push(dependency);
                                } else if let Some(intrinsic) = context.resolved.intrinsic(raw)
                                    && is_proof_foundation_operation(intrinsic)
                                {
                                    uses_proof_foundation = true;
                                } else if let Some(item) = context.item_for_symbol(raw)
                                    && let Item::Machine(machine) = syntax.items.item(item)
                                    && context.resolved.intrinsic(raw).is_none()
                                {
                                    return Err(crate::reject(
                                        entry,
                                        crate::SourceOrigin::of(
                                            syntax.expressions.source_span(body),
                                        ),
                                        format!(
                                            "mathematical definition `{name}`: machine `{}` has no checked mathematical meaning",
                                            machine.name.as_str(syntax)
                                        ),
                                    ));
                                }
                            }
                            if !uses_proof_foundation {
                                contract_kind[index] = Some((body, kind));
                            } else {
                                return Err(reject_unrepresentable_definition(
                                    context, entry, definition, None,
                                ));
                            }
                        } else {
                            return Err(reject_unrepresentable_definition(
                                context, entry, definition, None,
                            ));
                        }
                    }
                }
            }
        }
        let edges = &mut deps[index];
        edges.retain(|&dependency| dependency != index);
        edges.sort_unstable();
        edges.dedup();
        for &dependency in edges.iter() {
            if !required[dependency] {
                required[dependency] = true;
                pending.push(dependency);
            }
        }
    }

    // Any definition depending on a contract-level or structural-only definition
    // cannot enter the mathematical kernel; promote eligible dependents or fail
    // closed on kernel-only / exported declarations.
    let mut changed = true;
    while changed {
        changed = false;
        for index in 0..count {
            if !required[index] || contract_kind[index].is_some() || structural_only[index] {
                continue;
            }
            let MathDeclarationSource::Definition(def_handle) = all_defs[index].1 else {
                continue;
            };
            if let Some(&dep) = deps[index].iter().find(|&&dep| structural_only[dep]) {
                let definition = syntax.root_mathematical_definition(def_handle);
                if !is_selected_export[index]
                    && is_structural_or_contract_candidate(context, definition)
                {
                    structural_only[index] = true;
                    structural_machines[index] =
                        structural_machines[index].or(structural_machines[dep]);
                    changed = true;
                } else {
                    return Err(reject_unrepresentable_definition(
                        context,
                        entry,
                        definition,
                        structural_machines[dep],
                    ));
                }
            } else if deps[index]
                .iter()
                .any(|&dependency| contract_kind[dependency].is_some())
            {
                let definition = syntax.root_mathematical_definition(def_handle);
                if let Some((body, kind)) = contract_definition(context, definition) {
                    contract_kind[index] = Some((body, kind));
                    changed = true;
                } else {
                    return Err(reject_unrepresentable_definition(
                        context, entry, definition, None,
                    ));
                }
            }
        }
    }

    let file_ranks = compute_file_ranks(context);
    let rank_of = |index: usize| -> (usize, usize) {
        let source_id = math_source_name_span(syntax, all_defs[index].1).source_id;
        let file_rank = file_ranks
            .iter()
            .position(|&candidate| candidate == source_id)
            .unwrap_or(usize::MAX);
        (file_rank, index)
    };

    // Compute strongly connected components (Tarjan) over eligible definitions so
    // mutually recursive definitions over a mutual inductive block are grouped
    // together while acyclic definitions remain singleton groups.
    struct TarjanState {
        next_index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        components: Vec<Vec<usize>>,
    }

    fn strongconnect(
        node: usize,
        deps: &[Vec<usize>],
        structural_only: &[bool],
        state: &mut TarjanState,
    ) {
        let idx = state.next_index;
        state.next_index += 1;
        state.indices[node] = Some(idx);
        state.lowlink[node] = idx;
        state.stack.push(node);
        state.on_stack[node] = true;

        for &dep in &deps[node] {
            if structural_only[dep] {
                continue;
            }
            if state.indices[dep].is_none() {
                strongconnect(dep, deps, structural_only, state);
                if state.lowlink[dep] < state.lowlink[node] {
                    state.lowlink[node] = state.lowlink[dep];
                }
            } else if state.on_stack[dep] {
                let dep_idx = state.indices[dep].unwrap_or(usize::MAX);
                if dep_idx < state.lowlink[node] {
                    state.lowlink[node] = dep_idx;
                }
            }
        }

        if state.lowlink[node] == idx {
            let mut component = Vec::new();
            while let Some(member) = state.stack.pop() {
                state.on_stack[member] = false;
                component.push(member);
                if member == node {
                    break;
                }
            }
            state.components.push(component);
        }
    }

    let mut tarjan = TarjanState {
        next_index: 0,
        indices: vec![None; count],
        lowlink: vec![0; count],
        on_stack: vec![false; count],
        stack: Vec::new(),
        components: Vec::new(),
    };
    for (node, &needed) in required.iter().enumerate() {
        if needed && !structural_only[node] && tarjan.indices[node].is_none() {
            strongconnect(node, &deps, &structural_only, &mut tarjan);
        }
    }

    let comp_count = tarjan.components.len();
    let mut node_to_comp = vec![usize::MAX; count];
    let mut comp_ranks: Vec<(usize, usize)> = Vec::with_capacity(comp_count);
    for (comp_id, members) in tarjan.components.iter_mut().enumerate() {
        members.sort_unstable_by_key(|&member| rank_of(member));
        for &member in members.iter() {
            node_to_comp[member] = comp_id;
        }
        let min_rank = members
            .first()
            .copied()
            .map(rank_of)
            .unwrap_or((usize::MAX, usize::MAX));
        comp_ranks.push(min_rank);
    }

    let mut comp_deps: Vec<Vec<usize>> = vec![Vec::new(); comp_count];
    let mut comp_dependents: Vec<Vec<usize>> = vec![Vec::new(); comp_count];
    for (owner, owner_deps) in deps.iter().enumerate() {
        let owner_comp = node_to_comp[owner];
        if owner_comp == usize::MAX {
            continue;
        }
        for &dep in owner_deps {
            let dep_comp = node_to_comp[dep];
            if dep_comp != usize::MAX && dep_comp != owner_comp {
                comp_deps[owner_comp].push(dep_comp);
            }
        }
    }
    let mut comp_in_degree = vec![0usize; comp_count];
    for comp_id in 0..comp_count {
        comp_deps[comp_id].sort_unstable();
        comp_deps[comp_id].dedup();
        comp_in_degree[comp_id] = comp_deps[comp_id].len();
        for &dep_comp in &comp_deps[comp_id] {
            comp_dependents[dep_comp].push(comp_id);
        }
    }

    // Kahn's topological sort over the SCC DAG, tie-broken by each SCC's minimum
    // `(file_rank, decl_ordinal)` so independent definitions keep deterministic
    // import-then-declaration order.
    let mut ready: BinaryHeap<Reverse<(usize, usize, usize)>> = BinaryHeap::new();
    for comp_id in 0..comp_count {
        if comp_in_degree[comp_id] == 0 {
            let (file_rank, ordinal) = comp_ranks[comp_id];
            ready.push(Reverse((file_rank, ordinal, comp_id)));
        }
    }

    let mut emitted = vec![false; comp_count];
    let mut ordered = Vec::with_capacity(comp_count);
    while let Some(Reverse((_, _, comp_id))) = ready.pop() {
        if emitted[comp_id] {
            continue;
        }
        emitted[comp_id] = true;
        ordered.push(
            tarjan.components[comp_id]
                .iter()
                .map(|&member| {
                    let (symbol, handle) = all_defs[member];
                    (symbol, handle, contract_kind[member])
                })
                .collect(),
        );
        for &dependent_comp in &comp_dependents[comp_id] {
            if emitted[dependent_comp] {
                continue;
            }
            comp_in_degree[dependent_comp] -= 1;
            if comp_in_degree[dependent_comp] == 0 {
                let (file_rank, ordinal) = comp_ranks[dependent_comp];
                ready.push(Reverse((file_rank, ordinal, dependent_comp)));
            }
        }
    }

    Ok(ordered)
}

fn compute_file_ranks(context: &SideTableContext<'_>) -> Vec<source_text::SourceId> {
    let syntax = context.syntax;
    let mut source_order: Vec<source_text::SourceId> = Vec::new();
    for &(_, handle) in &context.resolved.mathematical_definitions {
        let source_id = syntax
            .root_mathematical_definition(handle)
            .name
            .source_span()
            .source_id;
        if !source_order.contains(&source_id) {
            source_order.push(source_id);
        }
    }
    for &item_handle in syntax.root_item_handles() {
        let Item::Machine(machine) = syntax.root_item(item_handle) else {
            continue;
        };
        if machine.bodyless && machine.boundary {
            let source_id = machine.name.source_span().source_id;
            if !source_order.contains(&source_id) {
                source_order.push(source_id);
            }
        }
    }
    let mut sorted_sources: Vec<source_text::SourceId> = Vec::with_capacity(source_order.len());
    let mut visited_sources: Vec<source_text::SourceId> = Vec::with_capacity(source_order.len());
    fn visit_source(
        source: source_text::SourceId,
        aliases: &[(source_text::SourceId, Box<str>, source_text::SourceId)],
        present: &[source_text::SourceId],
        visited: &mut Vec<source_text::SourceId>,
        sorted: &mut Vec<source_text::SourceId>,
    ) {
        if visited.contains(&source) {
            return;
        }
        visited.push(source);
        for &(importer, _, target) in aliases {
            if importer == source {
                visit_source(target, aliases, present, visited, sorted);
            }
        }
        if present.contains(&source) {
            sorted.push(source);
        }
    }
    for &source_id in &source_order {
        visit_source(
            source_id,
            &context.resolved.file_alias_spellings,
            &source_order,
            &mut visited_sources,
            &mut sorted_sources,
        );
    }
    sorted_sources
}

fn lookup_math_def(symbol_to_index: &[(SymbolId, usize)], symbol: SymbolId) -> Option<usize> {
    symbol_to_index
        .binary_search_by_key(&symbol.raw(), |&(candidate, _)| candidate.raw())
        .ok()
        .map(|pos| symbol_to_index[pos].1)
}

fn lookup_math_def_handle(
    symbol_to_index: &[(SymbolId, usize)],
    symbol: SymbolHandle,
) -> Option<usize> {
    if symbol.generation() != 1 {
        return None;
    }
    symbol_to_index
        .binary_search_by_key(&symbol.arena_index(), |&(candidate, _)| candidate.raw())
        .ok()
        .map(|position| symbol_to_index[position].1)
}

fn is_kernel_intrinsic(intrinsic: IntrinsicDeclaration) -> bool {
    matches!(
        intrinsic,
        IntrinsicDeclaration::UniverseLevel
            | IntrinsicDeclaration::TypeWitness
            | IntrinsicDeclaration::Strict
            | IntrinsicDeclaration::Identity
            | IntrinsicDeclaration::ProofEmpty
            | IntrinsicDeclaration::ProofAbsurd
            | IntrinsicDeclaration::ProofBoxIntro
            | IntrinsicDeclaration::ProofUnbox
            | IntrinsicDeclaration::ProofOpenBox
            | IntrinsicDeclaration::ProofSquashIntro
            | IntrinsicDeclaration::ProofOpenSquash
            | IntrinsicDeclaration::ProofReflexivity
            | IntrinsicDeclaration::ProofEliminateIdentity
            | IntrinsicDeclaration::ProofMaximumLevel
    )
}

struct References<'a> {
    definitions: &'a mut Vec<usize>,
    machine: Option<(source_text::SourceSpan, SymbolId)>,
}

fn has_non_shared_reference(
    syntax: &syntax_trees::SyntaxTrees,
    reference: TypeReferenceHandle,
) -> bool {
    if !reference.is_valid() {
        return false;
    }
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Reference {
            referee, access, ..
        } => {
            *access != language_core::ReferenceAccess::Shared
                || has_non_shared_reference(syntax, *referee)
        }
        TypeReferenceNode::Constrained { base_type, .. } => {
            has_non_shared_reference(syntax, *base_type)
        }
        TypeReferenceNode::FixedArray { element_type, .. }
        | TypeReferenceNode::Slice { element_type } => {
            has_non_shared_reference(syntax, *element_type)
        }
        TypeReferenceNode::Generic { arguments, .. } => syntax
            .type_references
            .type_reference_handles(*arguments)
            .iter()
            .any(|&arg| has_non_shared_reference(syntax, arg)),
        _ => false,
    }
}

fn is_foundation_type_ref(context: &SideTableContext<'_>, reference: TypeReferenceHandle) -> bool {
    if !reference.is_valid() {
        return false;
    }
    if let Some(symbol) = context.resolved.type_symbol(context.dense_index, reference)
        && let Some(intrinsic) = context.resolved.intrinsic(symbol.raw())
        && is_kernel_intrinsic(intrinsic)
    {
        return true;
    }
    false
}

fn contract_definition(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::MathematicalDefinition,
) -> Option<(ExpressionHandle, ContractDefinitionKind)> {
    let MathematicalDefinitionBody::Definition(body) = definition.body else {
        return None;
    };
    if !body.is_valid() {
        return None;
    }
    let syntax = context.syntax;
    for parameter in syntax.items.type_parameters(definition.type_parameters) {
        if !matches!(
            parameter.kind,
            TypeParameterKind::Type
                | TypeParameterKind::Const { .. }
                | TypeParameterKind::Value { .. }
        ) {
            return None;
        }
        if !matches!(parameter.kind, TypeParameterKind::Type)
            && parameter.bounds != DataProperties::default()
        {
            return None;
        }
    }
    for &param_handle in syntax.items.mathematical_parameters(definition.parameters) {
        let param = syntax.items.mathematical_parameter(param_handle);
        match syntax.items.mathematical_type(param.ty) {
            MathematicalTypeNode::Ordinary(param_ref) => {
                if has_non_shared_reference(syntax, *param_ref)
                    || is_foundation_type_ref(context, *param_ref)
                {
                    return None;
                }
            }
            MathematicalTypeNode::Application { callee, arguments }
                if param.relevance == language_core::BindingRelevance::Erased
                    && syntax.expressions.expression_handles(*arguments).len() == 2
                    && matches!(
                        syntax.items.mathematical_type(*callee),
                        MathematicalTypeNode::Ordinary(callee_ref)
                            if context
                                .resolved
                                .type_symbol(context.dense_index, *callee_ref)
                                .and_then(|sym| context.resolved.intrinsic(sym.raw()))
                                == Some(IntrinsicDeclaration::Identity)
                    ) => {}
            MathematicalTypeNode::Arrow { .. } | MathematicalTypeNode::Application { .. } => {
                return None;
            }
        }
    }
    if !definition.result.is_valid() {
        return context
            .sources
            .is_none()
            .then_some((body, ContractDefinitionKind::Predicate(None)));
    }
    let MathematicalTypeNode::Ordinary(result) = syntax.items.mathematical_type(definition.result)
    else {
        return None;
    };
    if let Some(symbol) = context.resolved.type_symbol(context.dense_index, *result)
        && context.resolved.intrinsic(symbol.raw()) == Some(IntrinsicDeclaration::Strict)
    {
        return Some((body, ContractDefinitionKind::Predicate(Some(*result))));
    }
    if has_non_shared_reference(syntax, *result) || is_foundation_type_ref(context, *result) {
        return None;
    }
    Some((body, ContractDefinitionKind::ScalarValue))
}

pub(super) fn is_scalar_integer_predicate(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::MathematicalDefinition,
) -> bool {
    if !definition.type_parameters.is_empty() {
        return false;
    }
    let syntax = context.syntax;
    let params = syntax.items.mathematical_parameters(definition.parameters);
    if params.is_empty() {
        return false;
    }
    params.iter().all(|&handle| {
        let param = syntax.items.mathematical_parameter(handle);
        let MathematicalTypeNode::Ordinary(reference) = syntax.items.mathematical_type(param.ty)
        else {
            return false;
        };
        context
            .type_reference_type(*reference)
            .and_then(|ty| {
                crate::side_table_lowering::contracts::scalar_type_from_type_id(context, ty)
            })
            .is_some_and(|scalar| matches!(scalar, semantic_vocabulary::ScalarType::Integer(_)))
    })
}

fn check_definition(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::MathematicalDefinition,
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
) -> bool {
    let syntax = context.syntax;
    let body_and_inner = match definition.body {
        MathematicalDefinitionBody::Definition(body) => Some((body, &[][..])),
        MathematicalDefinitionBody::DependentArrow { binders, body } => {
            Some((body, syntax.items.mathematical_parameters(binders)))
        }
        MathematicalDefinitionBody::Assumption => None,
    };

    let mut local_params: Vec<SymbolId> = Vec::new();
    // Inspect the term even if its annotation is outside the kernel fragment.
    // Keep the failure while locating any unsupported reference in the body.
    let mut representable = true;
    let static_params = syntax.items.type_parameters(definition.type_parameters);
    for parameter in static_params {
        representable &= check_static_parameter(
            context,
            parameter,
            &mut local_params,
            symbol_to_index,
            active_data,
            deps,
            /*allow_plain_type=*/ false,
            /*allow_const_level=*/ false,
        );
    }

    for &param_handle in syntax.items.mathematical_parameters(definition.parameters) {
        let param = syntax.items.mathematical_parameter(param_handle);
        representable &= check_mathematical_type(
            context,
            param.ty,
            &local_params,
            symbol_to_index,
            active_data,
            deps,
        );
        if let Some(sym) = context.resolved.parameter_symbol(param.name.source_span()) {
            local_params.push(sym);
        }
    }

    representable &= check_mathematical_type(
        context,
        definition.result,
        &local_params,
        symbol_to_index,
        active_data,
        deps,
    );

    let Some((body, inner_binders)) = body_and_inner else {
        return representable;
    };

    for &param_handle in inner_binders {
        let param = syntax.items.mathematical_parameter(param_handle);
        representable &= check_mathematical_type(
            context,
            param.ty,
            &local_params,
            symbol_to_index,
            active_data,
            deps,
        );
        if let Some(sym) = context.resolved.parameter_symbol(param.name.source_span()) {
            local_params.push(sym);
        }
    }

    representable &= check_expression(
        context,
        body,
        &local_params,
        symbol_to_index,
        active_data,
        deps,
        /*in_level=*/ false,
    );
    representable
}

#[allow(clippy::too_many_arguments)]
fn check_static_parameter(
    context: &SideTableContext<'_>,
    parameter: &TypeParameter,
    local_params: &mut Vec<SymbolId>,
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
    allow_plain_type: bool,
    allow_const_level: bool,
) -> bool {
    if parameter.bounds != DataProperties::default() {
        return false;
    }
    let Some(param_sym) = context
        .resolved
        .parameter_symbol(parameter.name.source_span())
    else {
        return false;
    };
    let ok = match &parameter.kind {
        TypeParameterKind::Type => allow_plain_type,
        TypeParameterKind::Const { type_reference } => {
            allow_const_level
                && type_reference.is_valid()
                && context
                    .resolved
                    .type_symbol(context.dense_index, *type_reference)
                    .and_then(|sym| context.resolved.intrinsic(sym.raw()))
                    == Some(IntrinsicDeclaration::UniverseLevel)
        }
        TypeParameterKind::Value { type_reference } => check_type_reference(
            context,
            *type_reference,
            local_params,
            symbol_to_index,
            active_data,
            deps,
            /*in_level=*/ false,
        ),
        TypeParameterKind::Proposition {
            contract: Some(prop_sig),
        } => {
            let saved_len = local_params.len();
            let mut prop_ok = true;
            for &param_handle in context.syntax.items.state_parameters(prop_sig.parameters) {
                let param = context.syntax.items.state_parameter(param_handle);
                if !check_type_reference(
                    context,
                    param.type_reference,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    /*in_level=*/ false,
                ) {
                    prop_ok = false;
                    break;
                }
                if let Some(sym) = context.resolved.parameter_symbol(param.name.source_span()) {
                    local_params.push(sym);
                }
            }
            if prop_ok {
                prop_ok = check_type_reference(
                    context,
                    prop_sig.result,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    /*in_level=*/ false,
                );
            }
            local_params.truncate(saved_len);
            prop_ok
        }
        TypeParameterKind::Implementation
        | TypeParameterKind::Proof { .. }
        | TypeParameterKind::Machine { .. }
        | TypeParameterKind::Proposition { contract: None }
        | TypeParameterKind::SomeType => false,
    };
    if ok {
        local_params.push(param_sym);
    }
    ok
}

fn check_mathematical_type(
    context: &SideTableContext<'_>,
    handle: MathematicalTypeHandle,
    local_params: &[SymbolId],
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
) -> bool {
    if !handle.is_valid() {
        return false;
    }
    let syntax = context.syntax;
    match syntax.items.mathematical_type(handle) {
        MathematicalTypeNode::Ordinary(reference) => check_type_reference(
            context,
            *reference,
            local_params,
            symbol_to_index,
            active_data,
            deps,
            /*in_level=*/ false,
        ),
        MathematicalTypeNode::Arrow {
            binder,
            domain,
            codomain,
        } => {
            if !check_mathematical_type(
                context,
                *domain,
                local_params,
                symbol_to_index,
                active_data,
                deps,
            ) {
                return false;
            }
            let mut extended: Vec<SymbolId> = local_params.to_vec();
            if let Some(name) = binder
                && let Some(sym) = context.resolved.parameter_symbol(name.source_span())
            {
                extended.push(sym);
            }
            check_mathematical_type(
                context,
                *codomain,
                &extended,
                symbol_to_index,
                active_data,
                deps,
            )
        }
        MathematicalTypeNode::Application { callee, arguments } => {
            if !check_mathematical_type(
                context,
                *callee,
                local_params,
                symbol_to_index,
                active_data,
                deps,
            ) {
                return false;
            }
            syntax
                .expressions
                .expression_handles(*arguments)
                .iter()
                .all(|&arg| {
                    check_expression(
                        context,
                        arg,
                        local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                        /*in_level=*/ false,
                    )
                })
        }
    }
}

fn check_data_symbol(
    context: &SideTableContext<'_>,
    data_symbol: SymbolId,
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
) -> bool {
    if active_data.contains(&data_symbol) {
        return true;
    }
    let Some(item_handle) = context.item_for_symbol(data_symbol.raw()) else {
        return false;
    };
    let Item::Data(data) = context.syntax.items.item(item_handle) else {
        return false;
    };
    if data.supply_mode != language_core::DataSupplyMode::CheckedShape
        || data.generic_instance.is_some()
        || data.access_policy.is_some()
        || !data.lifetime_parameters.is_empty()
    {
        return false;
    }

    active_data.push(data_symbol);
    let result = check_data_definition(
        context,
        data_symbol,
        data,
        symbol_to_index,
        active_data,
        deps,
    );
    active_data.pop();
    result
}

fn check_data_definition(
    context: &SideTableContext<'_>,
    data_symbol: SymbolId,
    data: &syntax_trees::item::DataDefinition,
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
) -> bool {
    let syntax = context.syntax;
    let type_parameters = syntax.items.type_parameters(data.type_parameters);

    if let Some(quotient) = &data.quotient {
        let mut local_params: Vec<SymbolId> = Vec::new();
        for parameter in type_parameters {
            if !check_static_parameter(
                context,
                parameter,
                &mut local_params,
                symbol_to_index,
                active_data,
                deps,
                /*allow_plain_type=*/ true,
                /*allow_const_level=*/ true,
            ) {
                return false;
            }
        }
        if !check_type_reference(
            context,
            quotient.carrier,
            &local_params,
            symbol_to_index,
            active_data,
            deps,
            /*in_level=*/ false,
        ) {
            return false;
        }
        let Some(rel_sym) = context.resolved.quotient_relation(data_symbol.raw()) else {
            return false;
        };
        if !local_params.contains(&rel_sym) {
            let Some(dep_idx) = lookup_math_def(symbol_to_index, rel_sym) else {
                return false;
            };
            deps.definitions.push(dep_idx);
        }
        for &arg_ref in syntax
            .type_references
            .type_reference_handles(quotient.relation_arguments)
        {
            if !check_type_reference(
                context,
                arg_ref,
                &local_params,
                symbol_to_index,
                active_data,
                deps,
                /*in_level=*/ true,
            ) {
                return false;
            }
        }
        return true;
    }

    let members = syntax.items.data_members(data.members);
    let has_variants = members
        .iter()
        .any(|member| matches!(member, DataMember::Variant(_)));
    let has_fields = members
        .iter()
        .any(|member| matches!(member, DataMember::Field(_)));
    if has_variants && has_fields {
        return false;
    }

    if has_variants {
        if data.properties.erased {
            return false;
        }
        let mut local_params: Vec<SymbolId> = Vec::new();
        for parameter in type_parameters {
            if !check_static_parameter(
                context,
                parameter,
                &mut local_params,
                symbol_to_index,
                active_data,
                deps,
                /*allow_plain_type=*/ true,
                /*allow_const_level=*/ false,
            ) {
                return false;
            }
        }
        for member in members {
            let DataMember::Variant(variant) = member else {
                return false;
            };
            if !variant.requires_facts.is_empty() {
                return false;
            }
            let saved_len = local_params.len();
            for field in syntax.items.data_payload_fields(variant.payload) {
                let field_ok = if let Some(math_ty) = field.mathematical_type {
                    check_mathematical_type(
                        context,
                        math_ty,
                        &local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                    )
                } else {
                    check_type_reference(
                        context,
                        field.type_reference,
                        &local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                        /*in_level=*/ false,
                    )
                };
                if !field_ok {
                    local_params.truncate(saved_len);
                    return false;
                }
                if let Some(sym) = context.resolved.parameter_symbol(field.name.source_span()) {
                    local_params.push(sym);
                }
            }
            local_params.truncate(saved_len);
        }
        for fact in syntax.items.proof_facts(data.requires_facts) {
            match fact {
                ProofFact::Expression(expression) => {
                    if !check_sum_requires_expression(
                        context,
                        *expression,
                        &local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                    ) {
                        return false;
                    }
                }
                ProofFact::Membership(_) => return false,
            }
        }
        return true;
    }

    // Record data (including zero-field records).
    if data.properties.erased {
        return false;
    }
    let mut local_params: Vec<SymbolId> = Vec::new();
    for parameter in type_parameters {
        if !check_static_parameter(
            context,
            parameter,
            &mut local_params,
            symbol_to_index,
            active_data,
            deps,
            /*allow_plain_type=*/ true,
            /*allow_const_level=*/ false,
        ) {
            return false;
        }
    }
    for member in members {
        let DataMember::Field(field) = member else {
            return false;
        };
        if field.relevance == language_core::BindingRelevance::Erased {
            return false;
        }
        let field_ok = if let Some(math_ty) = field.mathematical_type {
            check_mathematical_type(
                context,
                math_ty,
                &local_params,
                symbol_to_index,
                active_data,
                deps,
            )
        } else {
            check_type_reference(
                context,
                field.type_reference,
                &local_params,
                symbol_to_index,
                active_data,
                deps,
                /*in_level=*/ false,
            )
        };
        if !field_ok {
            return false;
        }
        if let Some(sym) = context.resolved.parameter_symbol(field.name.source_span()) {
            local_params.push(sym);
        }
    }
    for fact in syntax.items.proof_facts(data.requires_facts) {
        match fact {
            ProofFact::Expression(expression) => {
                if !check_expression(
                    context,
                    *expression,
                    &local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    /*in_level=*/ false,
                ) {
                    return false;
                }
            }
            ProofFact::Membership(_) => return false,
        }
    }
    true
}

fn check_sum_requires_expression(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
    local_params: &[SymbolId],
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
) -> bool {
    if !expression.is_valid() {
        return false;
    }
    let expressions = &context.syntax.expressions;
    match expressions.expression(expression) {
        ExpressionNode::Block(block)
            if context
                .syntax
                .statements
                .block_statements(block.statements)
                .is_empty()
                && block.tail.is_valid() =>
        {
            check_sum_requires_expression(
                context,
                block.tail,
                local_params,
                symbol_to_index,
                active_data,
                deps,
            )
        }
        ExpressionNode::Binary(binary)
            if matches!(binary.operator, BinaryOperator::Or | BinaryOperator::And) =>
        {
            check_sum_requires_expression(
                context,
                binary.left,
                local_params,
                symbol_to_index,
                active_data,
                deps,
            ) && check_sum_requires_expression(
                context,
                binary.right,
                local_params,
                symbol_to_index,
                active_data,
                deps,
            )
        }
        ExpressionNode::Membership(_) => true,
        _ => check_expression(
            context,
            expression,
            local_params,
            symbol_to_index,
            active_data,
            deps,
            /*in_level=*/ false,
        ),
    }
}

fn check_type_symbol(
    context: &SideTableContext<'_>,
    symbol: SymbolId,
    local_params: &[SymbolId],
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
) -> bool {
    if local_params.contains(&symbol) {
        return true;
    }
    if is_boolean_symbol(context, symbol) {
        return true;
    }
    if let Some(intrinsic) = context.resolved.intrinsic(symbol.raw())
        && is_kernel_intrinsic(intrinsic)
    {
        return true;
    }
    if let Some(dep_idx) = lookup_math_def(symbol_to_index, symbol) {
        deps.definitions.push(dep_idx);
        return true;
    }
    if let Some((owner, _)) = context.resolved.variant_owner(symbol) {
        return check_data_symbol(context, owner, symbol_to_index, active_data, deps);
    }
    check_data_symbol(context, symbol, symbol_to_index, active_data, deps)
}

fn check_type_reference(
    context: &SideTableContext<'_>,
    reference: TypeReferenceHandle,
    local_params: &[SymbolId],
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
    in_level: bool,
) -> bool {
    if !reference.is_valid() {
        return false;
    }
    if is_boolean_type_reference(context, reference) {
        return true;
    }
    let syntax = context.syntax;
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::ConstExpression(expression) => check_expression(
            context,
            *expression,
            local_params,
            symbol_to_index,
            active_data,
            deps,
            /*in_level=*/ true,
        ),
        TypeReferenceNode::Named(_) => {
            let Some(symbol) = context.resolved.type_symbol(context.dense_index, reference) else {
                return false;
            };
            check_type_symbol(
                context,
                symbol,
                local_params,
                symbol_to_index,
                active_data,
                deps,
            )
        }
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            lifetime_arguments,
        } => {
            if !lifetime_arguments.is_empty() {
                return false;
            }
            let arg_handles = syntax.type_references.type_reference_handles(*arguments);
            if foundation_wrapper(context, std::slice::from_ref(base_name)).is_some() {
                return arg_handles.iter().all(|&arg| {
                    check_type_reference(
                        context,
                        arg,
                        local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                        /*in_level=*/ false,
                    )
                });
            }
            let Some(symbol) = context.resolved.type_symbol(context.dense_index, reference) else {
                return false;
            };
            let args_may_be_levels = matches!(
                context.resolved.intrinsic(symbol.raw()),
                Some(IntrinsicDeclaration::TypeWitness | IntrinsicDeclaration::Strict)
            ) || lookup_math_def(symbol_to_index, symbol).is_some()
                || in_level;
            if !check_type_symbol(
                context,
                symbol,
                local_params,
                symbol_to_index,
                active_data,
                deps,
            ) {
                return false;
            }
            arg_handles.iter().all(|&arg| {
                check_type_reference(
                    context,
                    arg,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    args_may_be_levels,
                )
            })
        }
        TypeReferenceNode::StaticSelection(selection) => {
            let is_wrapper = foundation_wrapper(context, &selection.path).is_some();
            if let Some(application) = &selection.application {
                if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
                    return false;
                }
                for arg in application.arguments.iter() {
                    if !check_static_argument(
                        context,
                        arg,
                        local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                    ) {
                        return false;
                    }
                }
                if is_wrapper {
                    return true;
                }
            }
            let Some(symbol) = context.resolved.type_symbol(context.dense_index, reference) else {
                return false;
            };
            check_type_symbol(
                context,
                symbol,
                local_params,
                symbol_to_index,
                active_data,
                deps,
            )
        }
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => false,
    }
}

fn check_static_argument(
    context: &SideTableContext<'_>,
    argument: &StaticMachineArgument,
    local_params: &[SymbolId],
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
) -> bool {
    if argument.evidence_projection.is_some() {
        // Matches `parameters::static_carrier_type` -> `project_static_evidence_argument`,
        // which projects a dependent record field from a local parameter or pattern binder.
        return match context
            .resolved
            .static_argument_symbol(context.dense_index, argument)
        {
            Some(symbol) => {
                local_params.contains(&symbol)
                    || (context.item_for_symbol(symbol.raw()).is_none()
                        && context.resolved.intrinsic(symbol.raw()).is_none()
                        && lookup_math_def(symbol_to_index, symbol).is_none())
            }
            None => true,
        };
    }
    if argument.const_literal.is_some() {
        return true;
    }
    if argument.type_reference.is_valid() {
        return check_type_reference(
            context,
            argument.type_reference,
            local_params,
            symbol_to_index,
            active_data,
            deps,
            /*in_level=*/ true,
        );
    }
    if let Some(application) = &argument.application {
        if !application.lifetime_arguments.is_empty() || application.member.is_valid() {
            return false;
        }
        if context
            .resolved
            .static_argument_symbol(context.dense_index, argument)
            .is_some_and(|symbol| is_boolean_symbol(context, symbol))
        {
            return true;
        }
        for nested in application.arguments.iter() {
            if !check_static_argument(
                context,
                nested,
                local_params,
                symbol_to_index,
                active_data,
                deps,
            ) {
                return false;
            }
        }
    }
    if foundation_wrapper(context, &argument.path).is_some() {
        return true;
    }
    if let Some(symbol) = context
        .resolved
        .static_argument_symbol(context.dense_index, argument)
    {
        return check_type_symbol(
            context,
            symbol,
            local_params,
            symbol_to_index,
            active_data,
            deps,
        );
    }
    // Unresolved static path (e.g. a local level or type parameter without an explicit symbol slot).
    true
}

fn check_expression(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
    local_params: &[SymbolId],
    symbol_to_index: &[(SymbolId, usize)],
    active_data: &mut Vec<SymbolId>,
    deps: &mut References<'_>,
    in_level: bool,
) -> bool {
    if !expression.is_valid() {
        return false;
    }
    let expressions = &context.syntax.expressions;
    match expressions.expression(expression) {
        ExpressionNode::Boolean(_) => true,
        ExpressionNode::Integer(_) => in_level,
        ExpressionNode::Binary(binary) => {
            if in_level && binary.operator == BinaryOperator::Add {
                check_expression(
                    context,
                    binary.left,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    true,
                ) && check_expression(
                    context,
                    binary.right,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    true,
                )
            } else {
                let is_boolean_binary = match binary.operator {
                    BinaryOperator::And | BinaryOperator::Or => true,
                    BinaryOperator::Equal | BinaryOperator::NotEqual => {
                        is_boolean_expression(context, binary.left)
                            && is_boolean_expression(context, binary.right)
                    }
                    _ => false,
                };
                !in_level
                    && is_boolean_binary
                    && check_expression(
                        context,
                        binary.left,
                        local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                        false,
                    )
                    && check_expression(
                        context,
                        binary.right,
                        local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                        false,
                    )
            }
        }
        ExpressionNode::TypeExpression(type_ref) => check_type_reference(
            context,
            *type_ref,
            local_params,
            symbol_to_index,
            active_data,
            deps,
            /*in_level=*/ false,
        ),
        ExpressionNode::Cast(cast_handle) => {
            let cast = expressions.cast(*cast_handle);
            let is_quotient_cast = cast.target_type.is_valid()
                && context
                    .resolved
                    .type_symbol(context.dense_index, cast.target_type)
                    .is_some_and(|sym| quotients::is_quotient_data(context, sym));
            let is_boolean_cast = cast.target_type.is_valid()
                && is_boolean_type_reference(context, cast.target_type)
                && is_boolean_expression(context, cast.value);
            cast.form == language_core::cast_form::CastForm::Value
                && (is_quotient_cast || is_boolean_cast)
                && check_type_reference(
                    context,
                    cast.target_type,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    /*in_level=*/ false,
                )
                && check_expression(
                    context,
                    cast.value,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    /*in_level=*/ false,
                )
        }
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = expressions.struct_literal(*literal_handle);
            if literal.application_type.is_valid()
                && !check_type_reference(
                    context,
                    literal.application_type,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    /*in_level=*/ false,
                )
            {
                return false;
            }
            if let Some(symbol) = context
                .resolved
                .expression_symbol(context.dense_index, expression)
            {
                let data_sym = context
                    .resolved
                    .variant_owner(symbol)
                    .map_or(symbol, |(owner, _)| owner);
                if !check_data_symbol(context, data_sym, symbol_to_index, active_data, deps) {
                    return false;
                }
            }
            expressions
                .struct_fields(literal.fields)
                .iter()
                .all(|field| {
                    check_expression(
                        context,
                        field.value,
                        local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                        /*in_level=*/ false,
                    )
                })
        }
        ExpressionNode::Member(member_handle) => {
            let member = expressions.member(*member_handle);
            check_expression(
                context,
                member.receiver,
                local_params,
                symbol_to_index,
                active_data,
                deps,
                /*in_level=*/ false,
            )
        }
        ExpressionNode::SavedSubject(_) => true,
        ExpressionNode::Match(matched) => {
            for &capture_handle in expressions.match_captures(*matched) {
                let subject = expressions.match_subject(capture_handle).subject;
                if !check_expression(
                    context,
                    subject,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    /*in_level=*/ false,
                ) {
                    return false;
                }
            }
            for arm in expressions.match_arms(matched.arms) {
                if arm.guard.is_valid() {
                    return false;
                }
                for &pattern in expressions.match_patterns(arm.patterns) {
                    match pattern {
                        MatchPattern::Wildcard => {}
                        MatchPattern::Value(value) => {
                            if !check_expression(
                                context,
                                value,
                                local_params,
                                symbol_to_index,
                                active_data,
                                deps,
                                /*in_level=*/ false,
                            ) {
                                return false;
                            }
                        }
                        MatchPattern::Destructure(destructure) => {
                            if destructure.guard.is_valid() {
                                return false;
                            }
                            if destructure.head.is_valid()
                                && !check_expression(
                                    context,
                                    destructure.head,
                                    local_params,
                                    symbol_to_index,
                                    active_data,
                                    deps,
                                    /*in_level=*/ false,
                                )
                            {
                                return false;
                            }
                            for field in expressions.match_fields(destructure.fields) {
                                if let MatchFieldAction::Equal(value) = field.action
                                    && !check_expression(
                                        context,
                                        value,
                                        local_params,
                                        symbol_to_index,
                                        active_data,
                                        deps,
                                        /*in_level=*/ false,
                                    )
                                {
                                    return false;
                                }
                            }
                        }
                    }
                }
                if !check_expression(
                    context,
                    arm.value,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    /*in_level=*/ false,
                ) {
                    return false;
                }
            }
            true
        }
        ExpressionNode::Name {
            members,
            application,
        } => {
            let path = expressions.identifier_path_members(*members);
            if let Some(app) = application {
                if !app.lifetime_arguments.is_empty() || app.member.is_valid() {
                    return false;
                }
                for arg in app.arguments.iter() {
                    if !check_static_argument(
                        context,
                        arg,
                        local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                    ) {
                        return false;
                    }
                }
            }
            if foundation_wrapper(context, path).is_some() {
                return true;
            }
            if let Some(symbol) = context
                .resolved
                .expression_symbol(context.dense_index, expression)
            {
                if local_params.contains(&symbol) {
                    return true;
                }
                if let Some(dep_idx) = lookup_math_def(symbol_to_index, symbol) {
                    deps.definitions.push(dep_idx);
                    return true;
                }
                if let Some(intrinsic) = context.resolved.intrinsic(symbol.raw())
                    && is_kernel_intrinsic(intrinsic)
                {
                    return true;
                }
                if let Some((owner, _)) = context.resolved.variant_owner(symbol) {
                    return check_data_symbol(context, owner, symbol_to_index, active_data, deps);
                }
                if let Some(item_handle) = context.item_for_symbol(symbol.raw()) {
                    return match context.syntax.items.item(item_handle) {
                        Item::Data(_) => {
                            check_data_symbol(context, symbol, symbol_to_index, active_data, deps)
                        }
                        Item::Machine(_) => {
                            deps.machine = Some((expressions.source_span(expression), symbol));
                            false
                        }
                        Item::Const(_)
                        | Item::Domain(_)
                        | Item::TypeAlias(_)
                        | Item::Trait(_)
                        | Item::Conformance(_)
                        | Item::Measure(_)
                        | Item::Package(_)
                        | Item::Use(_) => false,
                    };
                }
                if context.resolved.intrinsic(symbol.raw()).is_some() {
                    return false;
                }
            }
            // Local parameter or pattern binder.
            true
        }
        ExpressionNode::Call(_) => {
            let call = expressions.call(expression);
            if quotients::recognize_quotient_op(context, call).is_some() {
                for arg in call.machine_arguments.iter() {
                    if !check_static_argument(
                        context,
                        arg,
                        local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                    ) {
                        return false;
                    }
                }
                if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } = expressions.expression(call.callee)
                {
                    for arg in app.arguments.iter() {
                        if !check_static_argument(
                            context,
                            arg,
                            local_params,
                            symbol_to_index,
                            active_data,
                            deps,
                        ) {
                            return false;
                        }
                    }
                }
                return expressions
                    .expression_handles(call.arguments)
                    .iter()
                    .all(|&arg| {
                        check_expression(
                            context,
                            arg,
                            local_params,
                            symbol_to_index,
                            active_data,
                            deps,
                            /*in_level=*/ false,
                        )
                    });
            }
            if !call.callee.is_valid()
                || call.receiver.is_valid()
                || call.is_runtime_invoke
                || !call.lifetime_arguments.is_empty()
                || !call.evidence_arguments.is_empty()
                || call
                    .operational_acknowledgement
                    .has_waiting_acknowledgement()
            {
                return false;
            }
            if crate::side_table_lowering::contracts::core_nat_binary_op(context, call).is_none()
                && !check_expression(
                    context,
                    call.callee,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    in_level,
                )
            {
                return false;
            }
            for arg in call.machine_arguments.iter() {
                if !check_static_argument(
                    context,
                    arg,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                ) {
                    return false;
                }
            }
            let callee_is_max_level = context
                .resolved
                .expression_symbol(context.dense_index, call.callee)
                .and_then(|sym| context.resolved.intrinsic(sym.raw()))
                == Some(IntrinsicDeclaration::ProofMaximumLevel);
            expressions
                .expression_handles(call.arguments)
                .iter()
                .all(|&arg| {
                    check_expression(
                        context,
                        arg,
                        local_params,
                        symbol_to_index,
                        active_data,
                        deps,
                        callee_is_max_level || in_level,
                    )
                })
        }
        ExpressionNode::Unary(unary) => {
            !in_level
                && unary.operator == syntax_trees::expression::UnaryOperator::LogicalNot
                && check_expression(
                    context,
                    unary.operand,
                    local_params,
                    symbol_to_index,
                    active_data,
                    deps,
                    false,
                )
        }
        ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Range(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::ZeroValue(_) => false,
    }
}

fn reject_unrepresentable_definition(
    context: &SideTableContext<'_>,
    entry: MachineId,
    definition: &syntax_trees::item::MathematicalDefinition,
    machine_ref: Option<(source_text::SourceSpan, SymbolId)>,
) -> terminal_check_tables::Refusal {
    let syntax = context.syntax;
    let name = definition.name.as_str(syntax);
    if let Some((span, symbol)) = machine_ref
        && let Some(item) = context.item_for_symbol(symbol.raw())
        && let Item::Machine(declaration) = syntax.items.item(item)
    {
        let machine = declaration.name.as_str(syntax);
        return crate::reject(
            entry,
            crate::SourceOrigin::of(span),
            format!(
                "mathematical definition `{name}` is not representable in the mathematical kernel: machine `{machine}` has no checked mathematical meaning"
            ),
        );
    }
    crate::reject(
        entry,
        crate::SourceOrigin::of(definition.name.source_span()),
        format!("mathematical definition `{name}` is not representable in the mathematical kernel"),
    )
}

fn collect_quotient_relation_symbols(context: &SideTableContext<'_>) -> Vec<SymbolId> {
    let mut relations: Vec<SymbolId> = context
        .resolved
        .quotient_relations
        .iter()
        .map(|&(_, relation)| relation)
        .collect();
    relations.sort_unstable_by_key(|symbol| symbol.raw());
    relations.dedup();
    relations
}

fn is_structural_quotient_relation(
    context: &SideTableContext<'_>,
    def_symbol: SymbolId,
    definition: &syntax_trees::item::MathematicalDefinition,
    quotient_relations: &[SymbolId],
) -> bool {
    if quotient_relations
        .binary_search_by_key(&def_symbol.raw(), |symbol| symbol.raw())
        .is_err()
        || !is_type_sort_result(context, definition)
    {
        return false;
    }
    let body = match definition.body {
        MathematicalDefinitionBody::Definition(body)
        | MathematicalDefinitionBody::DependentArrow { body, .. }
            if body.is_valid() =>
        {
            body
        }
        _ => return false,
    };
    let mut symbols = Vec::new();
    crate::side_table_lowering::declarations::collect_machine_refs_in_expr(
        context,
        body,
        &mut symbols,
    );
    symbols.into_iter().any(|raw| {
        context.resolved.intrinsic(raw).is_none()
            && context
                .item_for_symbol(raw)
                .is_some_and(|item| matches!(context.syntax.items.item(item), Item::Machine(_)))
    })
}

fn is_structural_or_contract_candidate(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::MathematicalDefinition,
) -> bool {
    if matches!(definition.body, MathematicalDefinitionBody::Assumption) {
        return false;
    }
    is_type_sort_result(context, definition) || is_proof_carrier_result(context, definition)
}

fn is_type_sort_result(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::MathematicalDefinition,
) -> bool {
    if !definition.result.is_valid() {
        return false;
    }
    let MathematicalTypeNode::Ordinary(result) =
        context.syntax.items.mathematical_type(definition.result)
    else {
        return false;
    };
    context
        .resolved
        .type_symbol(context.dense_index, *result)
        .and_then(|symbol| context.resolved.intrinsic(symbol.raw()))
        == Some(IntrinsicDeclaration::TypeWitness)
}

fn is_proof_carrier_result(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::MathematicalDefinition,
) -> bool {
    if !definition.result.is_valid() {
        return false;
    }
    let MathematicalTypeNode::Ordinary(result) =
        context.syntax.items.mathematical_type(definition.result)
    else {
        return false;
    };
    if context
        .resolved
        .type_symbol(context.dense_index, *result)
        .and_then(|symbol| context.resolved.intrinsic(symbol.raw()))
        .is_some()
    {
        return false;
    }
    let mut active = Vec::new();
    is_proof_carrier_type_ref(context, *result, &[], &mut active)
}

fn is_proof_carrier_type_ref(
    context: &SideTableContext<'_>,
    reference: TypeReferenceHandle,
    local_type_fields: &[SymbolId],
    active: &mut Vec<SymbolId>,
) -> bool {
    if !reference.is_valid() {
        return false;
    }
    if let TypeReferenceNode::Callable { signature } =
        context.syntax.type_references.type_reference(reference)
    {
        let sig = context.syntax.items.state_signature(*signature);
        return sig.service_reaches.is_empty()
            && sig.invokes.is_empty()
            && is_proof_carrier_type_ref(context, sig.return_type, local_type_fields, active);
    }
    if let Some(type_id) = context.type_reference_type(reference)
        && let Some(sig_handle) = context.callable_signature_for_type(type_id)
    {
        let sig = context.syntax.items.state_signature(sig_handle);
        return sig.service_reaches.is_empty()
            && sig.invokes.is_empty()
            && is_proof_carrier_type_ref(context, sig.return_type, local_type_fields, active);
    }
    let Some(symbol) = super::super::data_symbol(context, reference)
        .and_then(SymbolId::new)
        .or_else(|| context.resolved.type_symbol(context.dense_index, reference))
    else {
        return false;
    };
    if local_type_fields.contains(&symbol) {
        return true;
    }
    if let Some(intrinsic) = context.resolved.intrinsic(symbol.raw()) {
        return matches!(
            intrinsic,
            IntrinsicDeclaration::TypeWitness | IntrinsicDeclaration::Strict
        );
    }
    is_proof_carrier_data(context, symbol, active)
}

fn is_proof_carrier_data(
    context: &SideTableContext<'_>,
    symbol: SymbolId,
    active: &mut Vec<SymbolId>,
) -> bool {
    if active.contains(&symbol) {
        return false;
    }
    if super::super::is_recursive(context, symbol.raw())
        || super::super::record_carrier(context, symbol.raw()).is_some()
    {
        return true;
    }
    let Some(item_handle) = context.item_for_symbol(symbol.raw()) else {
        return false;
    };
    let syntax = context.syntax;
    match syntax.items.item(item_handle) {
        Item::TypeAlias(alias) => {
            active.push(symbol);
            let ok = is_proof_carrier_type_ref(context, alias.expansion, &[], active);
            active.pop();
            ok
        }
        Item::Data(data) => {
            if let Some(quotient) = &data.quotient {
                active.push(symbol);
                let ok = is_proof_carrier_type_ref(context, quotient.carrier, &[], active);
                active.pop();
                return ok;
            }
            let members = syntax.items.data_members(data.members);
            if members.is_empty() {
                return false;
            }
            let has_variants = members
                .iter()
                .any(|member| matches!(member, DataMember::Variant(_)));
            if has_variants {
                return false;
            }
            active.push(symbol);
            let mut local_type_fields = Vec::new();
            let mut saw_field = false;
            let mut ok = true;
            for member in members {
                let DataMember::Field(field) = member else {
                    ok = false;
                    break;
                };
                if field.relevance == language_core::BindingRelevance::Erased {
                    if let Some(field_sym) =
                        context.resolved.parameter_symbol(field.name.source_span())
                    {
                        local_type_fields.push(field_sym);
                    }
                    continue;
                }
                saw_field = true;
                let field_ok = if let Some(math_ty) = field.mathematical_type {
                    match syntax.items.mathematical_type(math_ty) {
                        MathematicalTypeNode::Ordinary(type_ref) => is_proof_carrier_type_ref(
                            context,
                            *type_ref,
                            &local_type_fields,
                            active,
                        ),
                        MathematicalTypeNode::Arrow { .. }
                        | MathematicalTypeNode::Application { .. } => false,
                    }
                } else {
                    is_proof_carrier_type_ref(
                        context,
                        field.type_reference,
                        &local_type_fields,
                        active,
                    )
                };
                if !field_ok {
                    ok = false;
                    break;
                }
                if let Some(field_sym) = context.resolved.parameter_symbol(field.name.source_span())
                {
                    local_type_fields.push(field_sym);
                }
            }
            active.pop();
            ok && saw_field
        }
        Item::Machine(_)
        | Item::Const(_)
        | Item::Domain(_)
        | Item::Trait(_)
        | Item::Conformance(_)
        | Item::Measure(_)
        | Item::Package(_)
        | Item::Use(_) => false,
    }
}

fn is_checked_structural_law_machine(
    context: &SideTableContext<'_>,
    machine: &syntax_trees::item::Machine,
) -> bool {
    if machine.boundary
        || machine.bodyless
        || !machine.service_reaches.is_empty()
        || !machine.invokes.is_empty()
        || machine.blocks
        || machine.suspends
        || !machine.terminates_guarantee
    {
        return false;
    }
    let syntax = context.syntax;
    let Some(state) = super::super::entry(syntax, machine) else {
        return false;
    };
    let has_operational_contract = syntax
        .items
        .capability_contracts(machine.contracts)
        .iter()
        .chain(syntax.items.capability_contracts(state.contracts).iter())
        .any(|contract| {
            matches!(
                contract.kind,
                syntax_trees::item::CapabilityContractKind::Crashes { .. }
                    | syntax_trees::item::CapabilityContractKind::CallbackDelegation { .. }
            )
        });
    if has_operational_contract {
        return false;
    }
    if syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .any(|&param_handle| syntax.items.state_parameter(param_handle).is_mutable)
    {
        return false;
    }
    if super::super::has_mathematical_obligation(context, machine) {
        return true;
    }
    let mut active = Vec::new();
    state.return_type.is_valid()
        && is_proof_carrier_type_ref(context, state.return_type, &[], &mut active)
}

fn check_structural_definition_body(
    context: &SideTableContext<'_>,
    definition: &syntax_trees::item::MathematicalDefinition,
    symbol_to_index: &[(SymbolId, usize)],
    deps: &mut References<'_>,
    first_machine: &mut Option<(source_text::SourceSpan, SymbolId)>,
) -> bool {
    let body = match definition.body {
        MathematicalDefinitionBody::Definition(body)
        | MathematicalDefinitionBody::DependentArrow { body, .. }
            if body.is_valid() =>
        {
            body
        }
        MathematicalDefinitionBody::Definition(_)
        | MathematicalDefinitionBody::DependentArrow { .. }
        | MathematicalDefinitionBody::Assumption => return false,
    };
    check_structural_body_expr(context, body, symbol_to_index, deps, first_machine)
}

fn check_structural_type_ref(
    context: &SideTableContext<'_>,
    reference: TypeReferenceHandle,
    symbol_to_index: &[(SymbolId, usize)],
    deps: &mut References<'_>,
    first_machine: &mut Option<(source_text::SourceSpan, SymbolId)>,
) -> bool {
    if !reference.is_valid() {
        return true;
    }
    let syntax = context.syntax;
    if let Some(symbol) = context.resolved.type_symbol(context.dense_index, reference)
        && let Some(dep_idx) = lookup_math_def(symbol_to_index, symbol)
    {
        deps.definitions.push(dep_idx);
    }
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::ConstExpression(expression) => {
            check_structural_body_expr(context, *expression, symbol_to_index, deps, first_machine)
        }
        TypeReferenceNode::Generic { arguments, .. } => syntax
            .type_references
            .type_reference_handles(*arguments)
            .iter()
            .all(|&arg| {
                check_structural_type_ref(context, arg, symbol_to_index, deps, first_machine)
            }),
        TypeReferenceNode::StaticSelection(selection) => {
            if let Some(application) = &selection.application {
                application.arguments.iter().all(|arg| {
                    check_structural_static_arg(context, arg, symbol_to_index, deps, first_machine)
                })
            } else {
                true
            }
        }
        TypeReferenceNode::Named(_)
        | TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => true,
    }
}

fn check_structural_static_arg(
    context: &SideTableContext<'_>,
    argument: &StaticMachineArgument,
    symbol_to_index: &[(SymbolId, usize)],
    deps: &mut References<'_>,
    first_machine: &mut Option<(source_text::SourceSpan, SymbolId)>,
) -> bool {
    if argument.type_reference.is_valid()
        && !check_structural_type_ref(
            context,
            argument.type_reference,
            symbol_to_index,
            deps,
            first_machine,
        )
    {
        return false;
    }
    if let Some(symbol) = context
        .resolved
        .static_argument_symbol(context.dense_index, argument)
        && let Some(dep_idx) = lookup_math_def(symbol_to_index, symbol)
    {
        deps.definitions.push(dep_idx);
    }
    if let Some(application) = &argument.application {
        return application.arguments.iter().all(|nested| {
            check_structural_static_arg(context, nested, symbol_to_index, deps, first_machine)
        });
    }
    true
}

fn check_structural_symbol(
    context: &SideTableContext<'_>,
    symbol: SymbolId,
    span: source_text::SourceSpan,
    symbol_to_index: &[(SymbolId, usize)],
    deps: &mut References<'_>,
    first_machine: &mut Option<(source_text::SourceSpan, SymbolId)>,
) -> bool {
    if let Some(dep_idx) = lookup_math_def(symbol_to_index, symbol) {
        deps.definitions.push(dep_idx);
        return true;
    }
    if context.resolved.intrinsic(symbol.raw()).is_some() {
        return true;
    }
    let Some(item_handle) = context.item_for_symbol(symbol.raw()) else {
        return true;
    };
    match context.syntax.items.item(item_handle) {
        Item::Machine(machine) => {
            if is_checked_structural_law_machine(context, machine) {
                if first_machine.is_none() {
                    *first_machine = Some((span, symbol));
                }
                true
            } else {
                deps.machine = Some((span, symbol));
                false
            }
        }
        Item::Data(_) | Item::TypeAlias(_) => true,
        Item::Const(_)
        | Item::Domain(_)
        | Item::Trait(_)
        | Item::Conformance(_)
        | Item::Measure(_)
        | Item::Package(_)
        | Item::Use(_) => false,
    }
}

fn check_structural_body_expr(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
    symbol_to_index: &[(SymbolId, usize)],
    deps: &mut References<'_>,
    first_machine: &mut Option<(source_text::SourceSpan, SymbolId)>,
) -> bool {
    if !expression.is_valid() {
        return false;
    }
    let expressions = &context.syntax.expressions;
    let span = expressions.source_span(expression);
    match expressions.expression(expression) {
        ExpressionNode::Boolean(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::SavedSubject(_) => true,
        ExpressionNode::Unary(unary) => {
            check_structural_body_expr(context, unary.operand, symbol_to_index, deps, first_machine)
        }
        ExpressionNode::Binary(binary) => {
            check_structural_body_expr(context, binary.left, symbol_to_index, deps, first_machine)
                && check_structural_body_expr(
                    context,
                    binary.right,
                    symbol_to_index,
                    deps,
                    first_machine,
                )
        }
        ExpressionNode::TypeExpression(type_ref) => {
            check_structural_type_ref(context, *type_ref, symbol_to_index, deps, first_machine)
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = expressions.cast(*cast_handle);
            check_structural_type_ref(
                context,
                cast.target_type,
                symbol_to_index,
                deps,
                first_machine,
            ) && check_structural_body_expr(
                context,
                cast.value,
                symbol_to_index,
                deps,
                first_machine,
            )
        }
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = expressions.struct_literal(*literal_handle);
            if literal.application_type.is_valid()
                && !check_structural_type_ref(
                    context,
                    literal.application_type,
                    symbol_to_index,
                    deps,
                    first_machine,
                )
            {
                return false;
            }
            expressions
                .struct_fields(literal.fields)
                .iter()
                .all(|field| {
                    check_structural_body_expr(
                        context,
                        field.value,
                        symbol_to_index,
                        deps,
                        first_machine,
                    )
                })
        }
        ExpressionNode::Member(member_handle) => {
            let member = expressions.member(*member_handle);
            check_structural_body_expr(
                context,
                member.receiver,
                symbol_to_index,
                deps,
                first_machine,
            )
        }
        ExpressionNode::Block(block) => {
            context
                .syntax
                .statements
                .block_statements(block.statements)
                .is_empty()
                && block.tail.is_valid()
                && check_structural_body_expr(
                    context,
                    block.tail,
                    symbol_to_index,
                    deps,
                    first_machine,
                )
        }
        ExpressionNode::Match(matched) => {
            for &capture_handle in expressions.match_captures(*matched) {
                let subject = expressions.match_subject(capture_handle).subject;
                if !check_structural_body_expr(
                    context,
                    subject,
                    symbol_to_index,
                    deps,
                    first_machine,
                ) {
                    return false;
                }
            }
            for arm in expressions.match_arms(matched.arms) {
                if arm.guard.is_valid() {
                    return false;
                }
                for &pattern in expressions.match_patterns(arm.patterns) {
                    match pattern {
                        MatchPattern::Wildcard => {}
                        MatchPattern::Value(value) => {
                            if !check_structural_body_expr(
                                context,
                                value,
                                symbol_to_index,
                                deps,
                                first_machine,
                            ) {
                                return false;
                            }
                        }
                        MatchPattern::Destructure(destructure) => {
                            if destructure.guard.is_valid() {
                                return false;
                            }
                            if destructure.head.is_valid()
                                && !check_structural_body_expr(
                                    context,
                                    destructure.head,
                                    symbol_to_index,
                                    deps,
                                    first_machine,
                                )
                            {
                                return false;
                            }
                            for field in expressions.match_fields(destructure.fields) {
                                if let MatchFieldAction::Equal(value) = field.action
                                    && !check_structural_body_expr(
                                        context,
                                        value,
                                        symbol_to_index,
                                        deps,
                                        first_machine,
                                    )
                                {
                                    return false;
                                }
                            }
                        }
                    }
                }
                if !check_structural_body_expr(
                    context,
                    arm.value,
                    symbol_to_index,
                    deps,
                    first_machine,
                ) {
                    return false;
                }
            }
            true
        }
        ExpressionNode::Name { application, .. } => {
            if let Some(app) = application {
                if !app.lifetime_arguments.is_empty() || app.member.is_valid() {
                    return false;
                }
                for arg in app.arguments.iter() {
                    if !check_structural_static_arg(
                        context,
                        arg,
                        symbol_to_index,
                        deps,
                        first_machine,
                    ) {
                        return false;
                    }
                }
            }
            if let Some(symbol) = context
                .resolved
                .expression_symbol(context.dense_index, expression)
            {
                return check_structural_symbol(
                    context,
                    symbol,
                    span,
                    symbol_to_index,
                    deps,
                    first_machine,
                );
            }
            true
        }
        ExpressionNode::Call(_) => {
            let call = expressions.call(expression);
            if call.is_runtime_invoke
                || !call.lifetime_arguments.is_empty()
                || !call.evidence_arguments.is_empty()
                || call
                    .operational_acknowledgement
                    .has_waiting_acknowledgement()
            {
                return false;
            }
            for arg in call.machine_arguments.iter() {
                if !check_structural_static_arg(context, arg, symbol_to_index, deps, first_machine)
                {
                    return false;
                }
            }
            if call.receiver.is_valid()
                && !check_structural_body_expr(
                    context,
                    call.receiver,
                    symbol_to_index,
                    deps,
                    first_machine,
                )
            {
                return false;
            }
            if quotients::recognize_quotient_op(context, call).is_none() {
                if call.callee.is_valid()
                    && !check_structural_body_expr(
                        context,
                        call.callee,
                        symbol_to_index,
                        deps,
                        first_machine,
                    )
                {
                    return false;
                }
                if let Some(symbol) = context
                    .resolved
                    .expression_symbol(context.dense_index, expression)
                    && !check_structural_symbol(
                        context,
                        symbol,
                        span,
                        symbol_to_index,
                        deps,
                        first_machine,
                    )
                {
                    return false;
                }
            }
            expressions
                .expression_handles(call.arguments)
                .iter()
                .all(|&arg| {
                    check_structural_body_expr(context, arg, symbol_to_index, deps, first_machine)
                })
        }
        ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Range(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::ZeroValue(_) => false,
    }
}
