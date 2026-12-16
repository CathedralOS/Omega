/*
    Symbol assignment for statement bodies, state signatures and lexical inputs.
    `routing` stamps each statement so it sees only its predecessors, and
    `assembly` scopes inline assembly temporaries to their enclosing prefix.
*/

mod assembly;
mod blocks;
mod routing;

use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;

use crate::names::expressions::{
    assign_expression_span_symbols, assign_statement_expression_symbols,
};
use crate::names::scopes::MachineScope;

pub(in crate::names) fn assign_statement_reference_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    selected_machines: &[symbols::SymbolHandle],
    declaration_scopes: Option<&crate::names::scopes::DeclarationScopeIndex>,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    assign_machine_references(
        program,
        symbols,
        Some(selected_machines),
        0,
        &mut [],
        declaration_scopes,
    )
}

/*
    Signature value expressions and ranking declarations are needed before any
    implementation is selected; no statement or local enters this traversal.
*/
pub(in crate::names) fn assign_machine_signature_reference_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    declaration_scopes: Option<&crate::names::scopes::DeclarationScopeIndex>,
    machines_start: usize,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    if machines_start >= program.roots.machines.len() {
        return Ok(());
    }
    assign_machine_references(
        program,
        symbols,
        None,
        machines_start,
        &mut [],
        declaration_scopes,
    )
}

fn assign_machine_references(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    selected_bodies: Option<&[symbols::SymbolHandle]>,
    machines_start: usize,
    lexical_inputs: &mut [crate::lowering::state::StateLexicalInputs],
    declaration_scopes: Option<&crate::names::scopes::DeclarationScopeIndex>,
) -> Result<(), Vec<diagnostics::Diagnostic>> {
    if selected_bodies.is_some_and(|selected| selected.is_empty()) {
        return Ok(());
    }
    let owned_scopes;
    let scopes = match declaration_scopes {
        Some(scopes) => scopes,
        None => {
            owned_scopes = crate::names::scopes::DeclarationScopeIndex::build(program, symbols)?;
            &owned_scopes
        }
    };
    let attached_machines = &scopes.attached_machines;
    let binder_roles = &scopes.binder_roles;
    let trait_scopes = &scopes.trait_lexical_scopes;
    let conformance_scopes = &scopes.declaration_type_scopes;
    let SymbolResolvedTrees {
        roots:
            crate::source_resolved::SymbolResolvedRoots {
                data_definitions,
                type_aliases,
                conformances,
                traits,
                machines,
                ..
            },
        tables,
        ..
    } = program;
    let data_members = &tables.declarations.data_members;
    let data_type_parameters = &tables.declarations.data_type_parameters;
    let machine_owned_data = &tables.declarations.machine_owned_data;
    let machine_state_handles = &tables.declarations.machine_state_handles;
    let ranking_views = &tables.declarations.ranking_views;
    let machine_states = &mut tables.declarations.machine_states;
    let state_parameters = &mut tables.declarations.state_parameters;
    let statement_path_members = &mut tables.declarations.statement_path_members;
    let expression_table = &mut tables.bodies.expressions;
    let state_statements = &mut tables.declarations.state_statements;
    let assembly_graphs = &tables.declarations.assembly_graphs;
    let assembly_blocks = &tables.declarations.assembly_blocks;
    let assembly_expressions = &tables.declarations.assembly_expressions;
    let child_type_references = &mut tables.declarations.child_type_references;
    let type_constraints = &tables.types.constraints;
    // A Product selects every body, so test membership by binary search
    // rather than scanning the selection once per machine.
    let symbol_key = |symbol: symbols::SymbolHandle| (symbol.arena_index(), symbol.generation());
    let selected_keys = selected_bodies.map(|selected| {
        let mut keys = selected.iter().copied().map(symbol_key).collect::<Vec<_>>();
        keys.sort_unstable();
        keys
    });
    let machine_count = machines.len();
    for machine_index in machines_start..machine_count {
        if selected_keys.as_ref().is_some_and(|keys| {
            keys.binary_search(&symbol_key(machines[machine_index].symbol))
                .is_err()
        }) {
            continue;
        }
        machines.mutate_at(machine_index, |machine| {
        let machine_symbol = machine.symbol;
        let machine_type_parameters = machine.type_parameters;
        let data_definition = data_definitions.by_symbol(machine.attached_data_symbol);
        let inherited_data_members = data_definition
            .map(|data_definition| data_members.span_or_empty(data_definition.members));
        let invocation_scope = scoped_type_parameters(
            data_type_parameters.span_or_empty(machine_type_parameters),
            conformance_scopes.parameters(machine_symbol),
        );
        let lexical_type_parameters = scoped_type_parameters(
            &invocation_scope,
            data_definition.map_or(&[], |owner| {
                data_type_parameters.span_or_empty(owner.type_parameters)
            }),
        );
        let crate::source_resolved::machine::MachineStorage {
            owned_data,
            satisfies: _,
            ranking_subjects,
            ranking_view_arguments,
            ranking_range,
            ranking_view,
            selected_ranking_view,
            contracts: _,
            states,
            ..
        } = &mut machine.storage;
        let machine_scope = MachineScope {
            attached_machines,
            binder_roles,
            symbol: machine_symbol,
            lexical_requirements: trait_scopes.machine_requirements(machine.symbol),
            type_parameters: &lexical_type_parameters,
            attached_data_symbol: machine.attached_data_symbol,
            inherited_data_members,
            owned_data: machine_owned_data.span_or_empty(*owned_data),
            prior_statements: &[],
            contract_result_data: symbols::SymbolHandle::invalid(),
            data_definitions,
            type_aliases,
            conformances,
            traits,
            operand_owners: &tables.types.operand_lifetime_owners,
            data_members,
            data_type_parameters,
            data_payload_fields: &tables.declarations.data_payload_fields,
            type_constraints,
        };
        *selected_ranking_view = resolve_ranking_view(
            symbols,
            machine_symbol,
            ranking_views.span_or_empty(*ranking_view),
        );
        if let Some(entry) = machine_state_handles.span_or_empty(*states).first() {
            let entry = machine_states.get(*entry);
            let parameters = state_parameters.span_or_empty(entry.parameters);
            for expressions in [*ranking_subjects, *ranking_view_arguments] {
                if !expressions.is_empty() {
                    assign_expression_span_symbols(
                        symbols,
                        &machine_scope,
                        parameters,
                        entry.symbol,
                        expression_table,
                        child_type_references,
                        expressions,
                    );
                }
            }
            assign_statement_expression_symbols(
                symbols,
                &machine_scope,
                parameters,
                entry.symbol,
                expression_table,
                child_type_references,
                *ranking_range,
            );
        }
        let has_openings = !child_type_references.package_openings.is_empty();
        for state_handle in machine_state_handles.span_or_empty(*states).iter().copied() {
            let state = machine_states.get_mut(state_handle);
            let state_symbol = state.symbol;
            let needs_parameter_update = {
                let raw_parameters = state_parameters.span_or_empty(state.parameters);
                !raw_parameters.is_empty()
                    && (has_openings
                        || raw_parameters.iter().any(|parameter| {
                            type_reference_needs_value_resolution(&parameter.type_reference)
                        }))
            };
            if needs_parameter_update {
                let parameter_frontier = state_parameters.span_or_empty(state.parameters).to_vec();
                let visible = crate::names::scopes::with_openings(
                    machine_scope.type_parameters,
                    child_type_references,
                    parameter_frontier
                        .iter()
                        .map(|parameter| &parameter.type_reference),
                );
                let update_scope = MachineScope {
                    type_parameters: &visible,
                    ..machine_scope
                };
                for (offset, parameter) in parameter_frontier.iter().enumerate() {
                    if !has_openings
                        && !type_reference_needs_value_resolution(&parameter.type_reference)
                    {
                        continue;
                    }
                    let mut type_reference = parameter.type_reference.clone();
                    if has_openings {
                        crate::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
                            symbols,
                            child_type_references,
                            type_constraints,
                            &visible,
                            &mut type_reference,
                        );
                    }
                    crate::names::type_references::assign_type_value_expression_symbols(
                        symbols,
                        &update_scope,
                        &parameter_frontier,
                        state_symbol,
                        expression_table,
                        child_type_references,
                        &mut type_reference,
                    );
                    let handle = state.parameters.handle_at(offset as u32);
                    state_parameters.get_mut(handle).type_reference = type_reference;
                }
            }
            let parameters = state_parameters.span_or_empty(state.parameters);
            let visible = crate::names::scopes::with_openings(
                machine_scope.type_parameters,
                child_type_references,
                parameters.iter().map(|parameter| &parameter.type_reference),
            );
            let machine_scope = MachineScope {
                type_parameters: &visible,
                ..machine_scope
            };
            if let Some(type_reference) = &mut state.return_type {
                if has_openings {
                    crate::names::type_references::assign_type_reference_symbol_with_locals_and_constraints(
                        symbols, child_type_references, type_constraints, &visible, type_reference,
                    );
                }
                crate::names::type_references::assign_type_value_expression_symbols(
                    symbols,
                    &machine_scope,
                    parameters,
                    state_symbol,
                    expression_table,
                    child_type_references,
                    type_reference,
                );
            }
            if let Some(inputs) = lexical_inputs
                .iter_mut()
                .find(|inputs| inputs.machine == machine_symbol && inputs.state == state_handle)
            {
                routing::assign_statement_slice_symbols(
                    &machine_scope,
                    &mut inputs.locals,
                    parameters,
                    state_symbol,
                    expression_table,
                    child_type_references,
                    type_constraints,
                    statement_path_members,
                    symbols,
                );
                for (preceding, reference) in &mut inputs.types {
                    let prior_statements = &inputs.locals[..*preceding];
                    let visible = crate::names::scopes::with_local_openings(
                        machine_scope.type_parameters, child_type_references, prior_statements,
                    );
                    let scope = MachineScope {
                        prior_statements,
                        type_parameters: &visible,
                        ..machine_scope
                    };
                    routing::assign_local_type_symbols(
                        &scope,
                        parameters,
                        state_symbol,
                        expression_table,
                        child_type_references,
                        type_constraints,
                        reference,
                        symbols,
                    );
                }
            }
            if selected_bodies.is_none() {
                continue;
            }
            let statements_span = state.construction_statement_span();
            if statements_span.is_empty() {
                continue;
            }
            let statements = state_statements.span_mut_or_empty(statements_span);
            routing::assign_statement_slice_symbols(
                &machine_scope,
                statements,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                type_constraints,
                statement_path_members,
                symbols,
            );
            assembly::AssemblyScopeRouting {
                graphs: assembly_graphs,
                blocks: assembly_blocks,
                contracts: assembly_expressions,
                statements: state_statements,
                expressions: expression_table,
                child_types: child_type_references,
                type_constraints,
                path_members: statement_path_members,
                symbols,
            }
            .assign(
                &machine_scope,
                parameters,
                state_symbol,
                statements_span,
            );
            blocks::BlockScopeRouting {
                statements: state_statements,
                expressions: expression_table,
                child_types: child_type_references,
                type_constraints,
                path_members: statement_path_members,
                symbols,
            }
            .assign(
                &machine_scope,
                parameters,
                state_symbol,
                statements_span,
            );
        }
        });
    }
    Ok(())
}

fn scoped_type_parameters<'scope>(
    local: &'scope [crate::source_resolved::data::TypeParameter],
    owner: &'scope [crate::source_resolved::data::TypeParameter],
) -> std::borrow::Cow<'scope, [crate::source_resolved::data::TypeParameter]> {
    if local.is_empty() {
        std::borrow::Cow::Borrowed(owner)
    } else if owner.is_empty() {
        std::borrow::Cow::Borrowed(local)
    } else {
        std::borrow::Cow::Owned(crate::names::scopes::declaration_type_scope(local, owner))
    }
}

fn type_reference_needs_value_resolution(
    type_reference: &crate::source_resolved::types::TypeReference,
) -> bool {
    use crate::source_resolved::types::TypeReference;
    match type_reference {
        TypeReference::Named {
            supplied_operand_owner,
            ..
        } => supplied_operand_owner.is_valid(),
        TypeReference::Callable { .. } | TypeReference::Unit => false,
        _ => true,
    }
}

/// Ranking names use ordinary declaration precedence. The closed slice-length
/// view is a builtin only when no authored declaration shadows that name.
fn resolve_ranking_view(
    symbols: &SymbolTable,
    machine: symbols::SymbolHandle,
    members: &[crate::source_resolved::name::DiagnosticName],
) -> source_declarations::RankingViewSelection {
    use crate::source_symbols::{JoinedPath, SymbolLookup};
    use semantic_vocabulary::RankingViewId;
    use source_declarations::RankingViewSelection;
    use symbols::SymbolKind;
    if members.is_empty() {
        return RankingViewSelection::Unresolved;
    }
    let path = members.joined_path();
    let kinds = &[SymbolKind::Machine, SymbolKind::Measure];
    let lexical = crate::names::lookup::lexical_declaration_lookup(symbols, machine, &path, kinds);
    let selected = match lexical {
        SymbolLookup::NotFound => symbols.lookup_signature_free_top_level_from_source_matching(
            &path,
            kinds,
            crate::names::lookup::diagnostic_path_source_span(members),
            |_| true,
        ),
        found => found,
    };
    match selected {
        SymbolLookup::Unique(declaration) => RankingViewSelection::Declaration(declaration),
        SymbolLookup::NotFound if path == "Slice::Length" => {
            RankingViewSelection::Builtin(RankingViewId::SLICE_LENGTH)
        }
        SymbolLookup::NotFound | SymbolLookup::Ambiguous { .. } => RankingViewSelection::Unresolved,
    }
}

#[cfg(test)]
mod scalar_pattern_selection_tests;
