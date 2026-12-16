//! Orchestrate symbol table construction and ordered declaration/body symbol
//! assignment across initial and seeded resolution frontiers.

use std::sync::Arc;

use super::bodies::{expressions, qualified_calls, repeated_locals, statements};
use super::clauses::{contracts, domain_facts, mathematical, measures};
use super::declarations::top_level;
use super::namespaces::file_imports::NamespaceDeclarations;
use super::namespaces::{requirement_namespaces, scopes};
use super::spelled_integers::{SpelledIntegers, spelled_integers};
use super::symbol_table::{self, build_symbol_table, insert_selected_machine_children};
use super::types::{runtime_callable_scopes, runtime_callable_types, type_references};
use crate::lowering::lowerer::Lowerer;
use crate::source_inputs::SourceMap;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::SymbolTable;
use contracts::assign_contract_reference_symbols;
use diagnostics::Diagnostic;
use domain_facts::assign_domain_fact_symbols;
use statements::{assign_machine_signature_reference_symbols, assign_statement_reference_symbols};
use top_level::assign_top_level_symbols;
use type_references::{assign_generic_application_origin_symbols, assign_type_reference_symbols};

/*
    The full symbol-assignment orchestration over a ready table: top-level
    identity first, then generic origins, then the typed reference,
    proposition, mathematical, measure, contract, domain-fact and signature
    passes in dependency order. Both the initial and extension drivers run
    the same sequence.
*/
fn assign_program_symbols(
    program: &mut SymbolResolvedTrees,
    generic_origin_frontier: usize,
    roots: crate::lowering::lowerer::RootWatermarks,
    storage: crate::lowering::lowerer::StorageWatermarks,
    runtime_callable_scopes: &mut runtime_callable_scopes::RuntimeCallableScopes,
    runtime_callable_contracts: &[crate::source_resolved::callable_values::RuntimeCallableContractHandle],
) -> (Option<scopes::DeclarationScopeIndex>, Vec<Diagnostic>) {
    let mut diagnostics = with_borrowed_symbols(program, |program, symbols| {
        assign_top_level_symbols(program, symbols, roots)
    });
    // Parameter symbols exist after declaration assignment. A witness is a child of its
    // exact binding, and becomes visible only to that binding's lexical successors.
    if program
        .tables
        .declarations
        .child_type_references
        .package_openings
        .len()
        > storage.package_openings
        && let Err(error) = symbol_table::bind_package_openings(
            program,
            storage.state_parameters,
            storage.state_statements,
            storage.package_openings,
        )
    {
        diagnostics.push(error);
        return (None, diagnostics);
    }
    if let Err(error) = runtime_callable_scopes.bind_program(program) {
        diagnostics.push(error);
        return (None, diagnostics);
    }
    let mut callable_openings = runtime_callable_types::CallableOpenings::default();
    with_borrowed_symbols(program, |program, symbols| {
        assign_generic_application_origin_symbols(program, symbols, generic_origin_frontier);
        assign_type_reference_symbols(program, symbols, &mut callable_openings, roots, storage);
    });
    // `DeclarationScopeIndex` reads resolved declaration type references
    // (`domain.target_type` for `DomainDefinition::index_binders`,
    // `conformance.trait_symbol`, and `row.declaring_trait`), so it must be
    // built after `assign_type_reference_symbols` settles those headers.
    let declaration_scopes = match scopes::DeclarationScopeIndex::build(program, &program.symbols) {
        Ok(scopes) => scopes,
        Err(errors) => {
            diagnostics.extend(errors);
            return (None, diagnostics);
        }
    };
    if let Err(errors) = callable_openings.include_machine_bindings(
        program,
        runtime_callable_contracts,
        None,
        Some(&declaration_scopes.declaration_type_scopes),
    ) {
        diagnostics.extend(errors);
        return (None, diagnostics);
    }
    let completed = with_borrowed_symbols(program, |program, symbols| {
        if let Err(errors) = runtime_callable_types::assign_signatures(
            program,
            symbols,
            runtime_callable_contracts,
            &callable_openings,
            Some(&declaration_scopes.declaration_type_scopes),
        ) {
            diagnostics.extend(errors);
            return false;
        }
        type_references::assign_declaration_type_value_expression_symbols(
            program,
            symbols,
            &declaration_scopes,
            roots,
        );
        mathematical::assign_mathematical_expression_symbols(program, symbols, roots);
        measures::assign_measure_expression_symbols(
            program,
            symbols,
            &declaration_scopes,
            roots.measures,
        );
        if let Err(errors) = assign_contract_reference_symbols(
            program,
            symbols,
            runtime_callable_contracts,
            &callable_openings,
            true,
            Some(&declaration_scopes),
            roots,
            storage,
        ) {
            diagnostics.extend(errors);
        }
        assign_domain_fact_symbols(program, symbols, roots, storage);
        if let Err(errors) = assign_machine_signature_reference_symbols(
            program,
            symbols,
            Some(&declaration_scopes),
            roots.machines,
        ) {
            diagnostics.extend(errors);
        }
        true
    });
    if !completed {
        return (None, diagnostics);
    }
    (Some(declaration_scopes), diagnostics)
}

fn assign_symbols(
    program: &mut SymbolResolvedTrees,
    sources: Option<Arc<SourceMap>>,
    source_scoped_top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    const_declarations: &[crate::lowering::lowerer::PendingConstDeclaration],
    namespace_declarations: &NamespaceDeclarations,
    generic_origin_frontier: usize,
    operand_bindings: &[(
        crate::source_resolved::types::OperandLifetimeOwnerHandle,
        crate::lowering::operand_owners::DeclarationInput,
    )],
    runtime_callable_scopes: &mut runtime_callable_scopes::RuntimeCallableScopes,
    integers: &SpelledIntegers,
) -> Result<Option<scopes::DeclarationScopeIndex>, Vec<Diagnostic>> {
    let mut evidence = Vec::new();
    let mut symbols = build_symbol_table(
        &mut evidence,
        program,
        sources.clone(),
        source_scoped_top_level_bindings,
        const_declarations,
    );
    integers.install(&mut symbols);
    namespace_declarations.register(&mut symbols)?;
    let has_sources = sources.is_some();
    let mut symbols =
        insert_selected_machine_children(&mut evidence, program, symbols, sources, 0, has_sources);
    requirement_namespaces::install_evidence(program, &mut symbols, evidence);
    scopes::record_declaration_owners(program, &mut symbols)?;
    program.symbols = symbols;
    let runtime_callable_contracts = symbol_table::append_runtime_callable_symbols(program, 0);
    crate::lowering::operand_owners::bind_program(program, operand_bindings)?;
    let (declaration_scopes, diagnostics) = assign_program_symbols(
        program,
        generic_origin_frontier,
        crate::lowering::lowerer::RootWatermarks::default(),
        crate::lowering::lowerer::StorageWatermarks::default(),
        runtime_callable_scopes,
        &runtime_callable_contracts,
    );
    if diagnostics.is_empty() {
        Ok(declaration_scopes)
    } else {
        Err(diagnostics)
    }
}

#[allow(clippy::too_many_arguments)]
fn assign_symbols_against_resolved_base(
    program: &mut SymbolResolvedTrees,
    sources: Arc<SourceMap>,
    source_scoped_top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    roots: crate::lowering::lowerer::RootWatermarks,
    storage: crate::lowering::lowerer::StorageWatermarks,
    const_declarations: &[crate::lowering::lowerer::PendingConstDeclaration],
    namespace_declarations: &NamespaceDeclarations,
    generic_origin_frontier: usize,
    operand_bindings: &[(
        crate::source_resolved::types::OperandLifetimeOwnerHandle,
        crate::lowering::operand_owners::DeclarationInput,
    )],
    runtime_callable_scopes: &mut runtime_callable_scopes::RuntimeCallableScopes,
    integers: &SpelledIntegers,
) -> Result<Option<scopes::DeclarationScopeIndex>, Vec<Diagnostic>> {
    let mut evidence = Vec::new();
    symbol_table::extend_symbol_table(
        &mut evidence,
        program,
        sources.clone(),
        source_scoped_top_level_bindings,
        roots,
        const_declarations,
    );
    integers.install(&mut program.symbols);
    namespace_declarations.register(&mut program.symbols)?;
    let table = std::mem::take(&mut program.symbols);
    let mut symbols = insert_selected_machine_children(
        &mut evidence,
        program,
        table,
        Some(sources),
        roots.machines,
        true,
    );
    requirement_namespaces::install_evidence(program, &mut symbols, evidence);
    scopes::record_declaration_owners(program, &mut symbols)?;
    program.symbols = symbols;
    let runtime_callable_contracts =
        symbol_table::append_runtime_callable_symbols(program, storage.runtime_callable_contracts);
    crate::lowering::operand_owners::bind_program(program, operand_bindings)?;
    let (declaration_scopes, diagnostics) = assign_program_symbols(
        program,
        generic_origin_frontier,
        roots,
        storage,
        runtime_callable_scopes,
        &runtime_callable_contracts,
    );
    if diagnostics.is_empty() {
        Ok(declaration_scopes)
    } else {
        Err(diagnostics)
    }
}

/*
    Constant initializers have declaration-source lookup but no caller locals or
    receiver. Reuse the ordinary expression resolver before copying a selected
    initializer into any body; use-site namespaces never resolve its constructors.
*/
pub(crate) fn assign_constant_expression_symbols(
    program: &mut SymbolResolvedTrees,
    initializers: impl IntoIterator<Item = crate::source_resolved::expression::ExpressionHandle>,
    declaration_scopes: Option<&scopes::DeclarationScopeIndex>,
) {
    let initializers = initializers.into_iter().collect::<Vec<_>>();
    if initializers.is_empty() {
        return;
    }
    let owned_attached;
    let owned_roles;
    let (attached_machines, binder_roles) = match declaration_scopes {
        Some(scopes) => (&scopes.attached_machines, &scopes.binder_roles),
        None => {
            owned_attached = scopes::attached_machines(program);
            owned_roles = scopes::BinderRoles::of(program, &program.symbols);
            (&owned_attached, &owned_roles)
        }
    };
    let owner_by_initializer = (initializers.len() > 1).then(|| {
        let mut by_expr: Vec<((u32, u32), symbols::SymbolHandle)> =
            Vec::with_capacity(program.roots.const_declarations.len() * 2);
        for declaration in program.roots.const_declarations.iter() {
            if declaration.initializer.is_valid() {
                by_expr.push((
                    (
                        declaration.initializer.arena_index(),
                        declaration.initializer.generation(),
                    ),
                    declaration.symbol,
                ));
            }
            if declaration.authored_initializer.is_valid() {
                by_expr.push((
                    (
                        declaration.authored_initializer.arena_index(),
                        declaration.authored_initializer.generation(),
                    ),
                    declaration.symbol,
                ));
            }
        }
        // Stable sort + dedup preserves the first declaration for each initializer handle.
        by_expr.sort_by_key(|(expr, _)| *expr);
        by_expr.dedup_by_key(|(expr, _)| *expr);
        by_expr
    });
    let declarations = &mut program.tables.declarations;
    let mut scope = scopes::MachineScope {
        attached_machines,
        binder_roles,
        symbol: symbols::SymbolHandle::invalid(),
        lexical_requirements: scopes::LexicalRequirements::none(),
        type_parameters: &[],
        attached_data_symbol: symbols::SymbolHandle::invalid(),
        inherited_data_members: None,
        owned_data: &[],
        prior_statements: &[],
        contract_result_data: symbols::SymbolHandle::invalid(),
        data_definitions: &program.roots.data_definitions,
        type_aliases: &program.roots.type_aliases,
        conformances: &program.roots.conformances,
        traits: &program.roots.traits,
        operand_owners: &program.tables.types.operand_lifetime_owners,
        data_members: &declarations.data_members,
        data_type_parameters: &declarations.data_type_parameters,
        data_payload_fields: &declarations.data_payload_fields,
        type_constraints: &program.tables.types.constraints,
    };
    for initializer in initializers {
        scope.symbol = match &owner_by_initializer {
            Some(by_expr) => {
                let key = (initializer.arena_index(), initializer.generation());
                by_expr
                    .binary_search_by_key(&key, |(expr, _)| *expr)
                    .ok()
                    .map(|index| by_expr[index].1)
                    .unwrap_or_else(symbols::SymbolHandle::invalid)
            }
            None => program
                .roots
                .const_declarations
                .iter()
                .find(|declaration| {
                    declaration.initializer == initializer
                        || declaration.authored_initializer == initializer
                })
                .map_or_else(symbols::SymbolHandle::invalid, |declaration| {
                    declaration.symbol
                }),
        };
        expressions::assign_expression_table_symbols(
            &program.symbols,
            &scope,
            &[],
            symbols::SymbolHandle::invalid(),
            &mut program.tables.bodies.expressions,
            &mut declarations.child_type_references,
            initializer,
        );
    }
}

/// Temporarily move `program.symbols` out so symbol-reading passes can mutate
/// declaration and body arenas without cloning the whole `SymbolTable`.
fn with_borrowed_symbols<T>(
    program: &mut SymbolResolvedTrees,
    run: impl FnOnce(&mut SymbolResolvedTrees, &SymbolTable) -> T,
) -> T {
    let symbols = std::mem::take(&mut program.symbols);
    let result = run(program, &symbols);
    program.symbols = symbols;
    result
}

/// Assign declaration identities before resolving a batch of body locals.
pub(crate) fn assign_declarations(
    lowerer: &mut Lowerer,
    syntax: &syntax_trees::SyntaxTrees,
) -> Result<(), Vec<Diagnostic>> {
    lowerer.declarations_extended = true;
    lowerer.declaration_scopes = None;
    let integers = spelled_integers(syntax);
    let operand_bindings = crate::lowering::operand_owners::bindings(lowerer)?;
    let seeded_roots = lowerer.seed.map(|seed| (seed.roots, seed.storage));
    let first_machine = seeded_roots.map_or(0, |(roots, _)| roots.machines);
    let declaration_scopes = match seeded_roots {
        None => assign_symbols(
            &mut lowerer.symbol_resolved_trees,
            lowerer.sources.take(),
            std::mem::take(&mut lowerer.source_scoped_top_level_bindings),
            &lowerer.pending_const_declarations,
            &lowerer.namespace_declarations,
            lowerer.bound_generic_application_origins,
            &operand_bindings,
            &mut lowerer.runtime_callable_scopes,
            &integers,
        )?,
        Some((roots, storage)) => {
            let sources = lowerer.sources.take().ok_or_else(|| {
                vec![
                    Diagnostic::error("seeded symbol resolution requires retained source custody")
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        ),
                ]
            })?;
            assign_symbols_against_resolved_base(
                &mut lowerer.symbol_resolved_trees,
                sources,
                std::mem::take(&mut lowerer.source_scoped_top_level_bindings),
                roots,
                storage,
                &lowerer.pending_const_declarations,
                &lowerer.namespace_declarations,
                lowerer.bound_generic_application_origins,
                &operand_bindings,
                &mut lowerer.runtime_callable_scopes,
                &integers,
            )?
        }
    };
    lowerer.bound_generic_application_origins = lowerer
        .symbol_resolved_trees
        .tables
        .types
        .generic_application_origins
        .len();
    contracts::finalize_outcome_specific_contract_symbols(
        &mut lowerer.symbol_resolved_trees,
        &lowerer.pending_outcome_specific_contracts,
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    qualified_calls::validate_from(
        &lowerer.symbol_resolved_trees,
        lowerer.validated_expressions,
        lowerer.validated_statements,
    )?;
    let new_machines = lowerer
        .symbol_resolved_trees
        .machines
        .iter()
        .skip(first_machine)
        .map(|machine| machine.symbol)
        .collect::<Vec<_>>();
    let header_overlaps = repeated_locals::check_bindings_for_machines(
        &lowerer.symbol_resolved_trees,
        &new_machines,
        declaration_scopes
            .as_ref()
            .map(|scopes| &scopes.declaration_type_scopes),
    )?;
    lowerer.declaration_scopes = declaration_scopes.map(Arc::new);
    lowerer
        .symbol_resolved_trees
        .generic_binding_overlaps
        .extend(header_overlaps);
    let current =
        crate::lowering::lowerer::StorageWatermarks::capture(&lowerer.symbol_resolved_trees);
    lowerer.validated_expressions = current.expressions;
    lowerer.validated_statements = current.state_statements;
    lowerer.bound_state_parameters = current.state_parameters;
    lowerer.bound_state_statements = current.state_statements;
    lowerer.bound_package_openings = current.package_openings;
    lowerer.bound_runtime_callable_contracts = current.runtime_callable_contracts;
    Ok(())
}

/*
    Complete selected bodies against their existing declaration symbols. New
    locals and synthetic state signatures append; retained bodies and headers
    never have their symbols reallocated.
*/
pub(crate) fn assign_body_symbols(
    lowerer: &mut Lowerer,
    selected_machines: &[symbols::SymbolHandle],
) -> Result<(), Vec<Diagnostic>> {
    let added_states =
        symbol_table::append_body_symbols(&mut lowerer.symbol_resolved_trees, selected_machines)?;
    if added_states {
        lowerer.added_body_states = true;
        lowerer.declaration_scopes = None;
    }
    symbol_table::bind_package_openings(
        &mut lowerer.symbol_resolved_trees,
        lowerer.bound_state_parameters,
        lowerer.bound_state_statements,
        lowerer.bound_package_openings,
    )
    .map_err(|error| vec![error])?;
    let runtime_callable_contracts = symbol_table::append_runtime_callable_symbols(
        &mut lowerer.symbol_resolved_trees,
        lowerer.bound_runtime_callable_contracts,
    );
    lowerer
        .runtime_callable_scopes
        .bind_program(&mut lowerer.symbol_resolved_trees)
        .map_err(|error| vec![error])?;
    let assign_all_declarations = added_states || !lowerer.is_pure_body_completion();
    let declaration_scopes = match &lowerer.declaration_scopes {
        Some(scopes) => Arc::clone(scopes),
        None => {
            let built = Arc::new(scopes::DeclarationScopeIndex::build(
                &lowerer.symbol_resolved_trees,
                &lowerer.symbol_resolved_trees.symbols,
            )?);
            lowerer.declaration_scopes = Some(Arc::clone(&built));
            built
        }
    };
    let callable_openings = runtime_callable_types::CallableOpenings::of(
        &lowerer.symbol_resolved_trees,
        &runtime_callable_contracts,
        Some(selected_machines),
        Some(&declaration_scopes.declaration_type_scopes),
    )?;
    let bound_generic_application_origins = lowerer.bound_generic_application_origins;
    with_borrowed_symbols(&mut lowerer.symbol_resolved_trees, |program, symbols| {
        runtime_callable_types::assign_signatures(
            program,
            symbols,
            &runtime_callable_contracts,
            &callable_openings,
            Some(&declaration_scopes.declaration_type_scopes),
        )?;
        assign_generic_application_origin_symbols(
            program,
            symbols,
            bound_generic_application_origins,
        );
        assign_statement_reference_symbols(
            program,
            symbols,
            selected_machines,
            Some(&declaration_scopes),
        )?;
        assign_contract_reference_symbols(
            program,
            symbols,
            &runtime_callable_contracts,
            &callable_openings,
            assign_all_declarations,
            Some(&declaration_scopes),
            crate::lowering::lowerer::RootWatermarks::default(),
            crate::lowering::lowerer::StorageWatermarks::default(),
        )
    })?;
    lowerer.bound_generic_application_origins = lowerer
        .symbol_resolved_trees
        .tables
        .types
        .generic_application_origins
        .len();
    contracts::finalize_outcome_specific_contract_symbols(
        &mut lowerer.symbol_resolved_trees,
        &lowerer.pending_outcome_specific_contracts,
    )
    .map_err(|diagnostic| vec![diagnostic])?;
    qualified_calls::validate_from(
        &lowerer.symbol_resolved_trees,
        lowerer.validated_expressions,
        lowerer.validated_statements,
    )?;
    let body_overlaps = repeated_locals::check_bindings_for_machines(
        &lowerer.symbol_resolved_trees,
        selected_machines,
        Some(&declaration_scopes.declaration_type_scopes),
    )?;
    let selected = crate::resolver::SelectedMachines::new(selected_machines);
    lowerer
        .symbol_resolved_trees
        .generic_binding_overlaps
        .retain(|overlap| !selected.contains(overlap.machine));
    lowerer
        .symbol_resolved_trees
        .generic_binding_overlaps
        .extend(body_overlaps);
    let current =
        crate::lowering::lowerer::StorageWatermarks::capture(&lowerer.symbol_resolved_trees);
    lowerer.validated_expressions = current.expressions;
    lowerer.validated_statements = current.state_statements;
    lowerer.bound_state_parameters = current.state_parameters;
    lowerer.bound_state_statements = current.state_statements;
    lowerer.bound_package_openings = current.package_openings;
    lowerer.bound_runtime_callable_contracts = current.runtime_callable_contracts;
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::source_resolved::types::TypeReference;

    #[test]
    fn deferred_machine_signatures_resolve_generic_carrier_domain_const_indices() {
        let source = "public data Unit [copy] { scale: i32; }
public data Units {}
public const Units::METER: Unit = Unit { scale: 1 };
public domain<T, const U: Unit> T::Quantity<U>;
public machine measure(left: i64 in Quantity<Units::METER>) -> i64 in Quantity<Units::METER> {
    left
}";
        let frontier = crate::resolve(crate::tests::source_request(source)).unwrap();
        let trees = frontier.trees();
        let meter = trees
            .const_declarations
            .iter()
            .find(|declaration| trees.symbols.name(declaration.symbol) == "Units::METER")
            .expect("Units::METER constant")
            .symbol;
        let machine = trees
            .machines
            .iter()
            .find(|machine| trees.symbols.name(machine.symbol) == "measure")
            .expect("measure machine");
        let entry =
            trees.machine_state(*trees.machine_state_handles(machine.states).first().unwrap());
        let param_type = &trees.state_parameters(entry.parameters)[0].type_reference;
        let return_type = entry.return_type.as_ref().expect("return type");
        for reference in [param_type, return_type] {
            let TypeReference::Constrained(constrained) = reference else {
                panic!("expected constrained type, got {reference:?}");
            };
            let [domain] = trees
                .tables
                .types
                .constraints
                .span_or_empty(constrained.constraints)
            else {
                panic!("expected one Quantity domain constraint");
            };
            let [TypeReference::Named { symbol, name, .. }] =
                trees.child_type_references(domain.arguments)
            else {
                panic!("expected one named domain index argument");
            };
            assert_eq!(name.as_str(), "Units::METER");
            assert_eq!(*symbol, meter);
        }
    }
}
