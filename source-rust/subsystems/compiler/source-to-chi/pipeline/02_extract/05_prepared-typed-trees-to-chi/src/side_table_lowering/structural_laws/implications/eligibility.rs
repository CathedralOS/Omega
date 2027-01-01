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

pub(super) type EligibleDefinitionEntry = (
    SymbolId,
    arena::Handle<syntax_trees::item::MathematicalDefinition>,
    Option<(ExpressionHandle, ContractDefinitionKind)>,
);

pub(super) fn ordered_eligible_definition_groups(
    context: &SideTableContext<'_>,
    subject_sources: Option<&[bool]>,
    standalone_signature: bool,
    selected_exports: &[MathematicalExportSelection],
    entry: MachineId,
) -> Checked<Vec<Vec<EligibleDefinitionEntry>>> {
    let all_defs = &context.resolved.mathematical_definitions;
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

    let syntax = context.syntax;

    let mut symbol_to_index: Vec<(SymbolId, usize)> = all_defs
        .iter()
        .enumerate()
        .map(|(index, &(symbol, _))| (symbol, index))
        .collect();
    symbol_to_index.sort_unstable_by_key(|&(symbol, _)| symbol.raw());

    let mut required = context.required_mathematics.to_vec();
    if required.len() != count {
        return Err(
            Unserved::Declaration("missing mathematical definition roots").at_machine(entry),
        );
    }
    // A standalone signature owns the whole syntax tree. A compile-time
    // invocation without a source map owns only its reachable dependencies.
    if subject_sources.is_none() && context.sources.is_none() {
        if standalone_signature {
            required.fill(true);
        }
    } else {
        for (index, &(_, handle)) in all_defs.iter().enumerate() {
            let span = syntax
                .root_mathematical_definition(handle)
                .name
                .source_span();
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
        required[root_index] = true;
    }

    // Follow requirements towards dependencies. A failed representation check
    // cannot remove a root or any of its callers from the validation subject.
    let mut pending: Vec<_> = (0..count).rev().filter(|&index| required[index]).collect();
    if pending.is_empty() {
        return Ok(Vec::new());
    }
    let mut deps = vec![Vec::new(); count];
    let mut contract_kind: Vec<Option<(ExpressionHandle, ContractDefinitionKind)>> =
        vec![None; count];
    let mut active_data = Vec::new();
    while let Some(index) = pending.pop() {
        let definition = syntax.root_mathematical_definition(all_defs[index].1);
        let mut references = References {
            definitions: &mut deps[index],
            machine: None,
        };
        if !check_definition(
            context,
            definition,
            &symbol_to_index,
            &mut active_data,
            &mut references,
        ) {
            let name = definition.name.as_str(syntax);
            if let Some((span, symbol)) = references.machine
                && let Some(item) = context.item_for_symbol(symbol.raw())
                && let Item::Machine(declaration) = syntax.items.item(item)
            {
                let machine = declaration.name.as_str(syntax);
                return Err(crate::reject(
                    entry,
                    crate::SourceOrigin::of(span),
                    format!(
                        "mathematical definition `{name}` is not representable in the mathematical kernel: machine `{machine}` has no checked mathematical meaning"
                    ),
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
                        return Err(
                            Unserved::Expression("invalid predicate reference").at_machine(entry)
                        );
                    };
                    if let Some(dependency) = lookup_math_def(&symbol_to_index, symbol) {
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
                            crate::SourceOrigin::of(syntax.expressions.source_span(body)),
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
                    return Err(crate::reject(
                        entry,
                        crate::SourceOrigin::of(definition.name.source_span()),
                        format!(
                            "mathematical definition `{name}` is not representable in the mathematical kernel"
                        ),
                    ));
                }
            } else {
                return Err(crate::reject(
                    entry,
                    crate::SourceOrigin::of(definition.name.source_span()),
                    format!(
                        "mathematical definition `{name}` is not representable in the mathematical kernel"
                    ),
                ));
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

    // Any definition depending on a contract-level definition cannot enter the
    // mathematical kernel; promote eligible dependents to contract-level or
    // reject kernel-only declarations that depend on contract-only definitions.
    let mut changed = true;
    while changed {
        changed = false;
        for index in 0..count {
            if !required[index] || contract_kind[index].is_some() {
                continue;
            }
            if deps[index]
                .iter()
                .any(|&dependency| contract_kind[dependency].is_some())
            {
                let definition = syntax.root_mathematical_definition(all_defs[index].1);
                if let Some((body, kind)) = contract_definition(context, definition) {
                    contract_kind[index] = Some((body, kind));
                    changed = true;
                } else {
                    let name = definition.name.as_str(syntax);
                    return Err(crate::reject(
                        entry,
                        crate::SourceOrigin::of(definition.name.source_span()),
                        format!(
                            "mathematical definition `{name}` is not representable in the mathematical kernel"
                        ),
                    ));
                }
            }
        }
    }

    let file_ranks = compute_file_ranks(context);
    let rank_of = |index: usize| -> (usize, usize) {
        let source_id = syntax
            .root_mathematical_definition(all_defs[index].1)
            .name
            .source_span()
            .source_id;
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

    fn strongconnect(node: usize, deps: &[Vec<usize>], state: &mut TarjanState) {
        let idx = state.next_index;
        state.next_index += 1;
        state.indices[node] = Some(idx);
        state.lowlink[node] = idx;
        state.stack.push(node);
        state.on_stack[node] = true;

        for &dep in &deps[node] {
            if state.indices[dep].is_none() {
                strongconnect(dep, deps, state);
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
        if needed && tarjan.indices[node].is_none() {
            strongconnect(node, &deps, &mut tarjan);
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
        if parameter.bounds != DataProperties::default()
            || !matches!(
                parameter.kind,
                TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. }
            )
        {
            return None;
        }
    }
    for &param_handle in syntax.items.mathematical_parameters(definition.parameters) {
        let param = syntax.items.mathematical_parameter(param_handle);
        let MathematicalTypeNode::Ordinary(param_ref) = syntax.items.mathematical_type(param.ty)
        else {
            return None;
        };
        if has_non_shared_reference(syntax, *param_ref)
            || is_foundation_type_ref(context, *param_ref)
        {
            return None;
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
    argument.evidence_projection.is_none()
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
