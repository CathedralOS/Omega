/*
    Symbol table construction from every declaration: `children` seeds the
    child symbols each declaration kind owns, and `names` derives the parameter,
    evidence and machine seeds those children are inserted from.
*/

mod children;
mod names;

use std::sync::Arc;

use crate::source_inputs::SourceMap;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_symbols::{
    SymbolTable, SymbolTableBuilder, builtin_function_symbols, builtin_type_symbols,
    fixed_core_declaration_symbols,
};
use symbols::{FixedCoreDeclaration, SymbolKind, SymbolNameRef};

use crate::names::symbol_table::children::{
    insert_builtin_type_symbol_children, insert_conformance_symbol_children,
    insert_data_symbol_children, insert_domain_symbol_children, insert_machine_symbol_children,
    insert_mathematical_symbol_children, insert_measure_symbol_children,
    insert_operator_symbol_children, insert_proposition_symbol_children,
    insert_trait_symbol_children, insert_type_alias_symbol_children,
};
use crate::names::symbol_table::names::{
    machine_symbol_seed, measure_symbol_name, measure_symbol_seed, operator_symbol_name,
    operator_symbol_seed, symbol_seed,
};

pub(super) fn extend_symbol_table(
    evidence: &mut super::requirement_namespaces::PendingEvidence,
    program: &mut SymbolResolvedTrees,
    sources: Arc<SourceMap>,
    source_scoped_top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    roots: crate::lowering::lowerer::RootWatermarks,
    const_declarations: &[crate::lowering::lowerer::PendingConstDeclaration],
) {
    let has_sources = true;
    // Homing can append signatures to a retained domain, outside the new-root
    // watermark. Its published children remain a prefix; only the added suffix
    // needs identities in this extension.
    let retained_operator_counts = program
        .domain_definitions
        .iter()
        .take(roots.domain_definitions)
        .map(|domain| {
            program
                .symbols
                .child_handles(domain.symbol)
                .into_iter()
                .flatten()
                .filter(|child| program.symbols.get(*child).kind == SymbolKind::Operator)
                .count()
        })
        .collect::<Vec<_>>();
    let mut extension = std::mem::take(&mut program.symbols)
        .begin_extension(Some(sources.clone()), source_scoped_top_level_bindings);

    macro_rules! extend_root_family {
        ($roster:ident, $kind:ident, $insert:path $(, $evidence:expr)*) => {
            for index in roots.$roster..program.$roster.len() {
                let definition = program.$roster[index].clone();
                let symbol = extension.insert_top_level([symbol_seed(
                    SymbolKind::$kind,
                    &definition.name,
                    has_sources,
                )])[0];
                $insert(&mut extension $(, $evidence)*, program, symbol, &definition, has_sources);
                program.$roster[index].symbol = symbol;
            }
        };
    }
    extend_root_family!(domain_definitions, Domain, insert_domain_symbol_children);
    for (domain_index, published_count) in retained_operator_counts.into_iter().enumerate() {
        let domain = &program.domain_definitions[domain_index];
        let operators = program.operator_definitions(domain.operators);
        let names = operators
            .iter()
            .skip(published_count)
            .map(|operator| operator_symbol_name(program, operator))
            .collect::<Vec<_>>();
        if names.is_empty() {
            continue;
        }
        let children = extension.append_children(
            domain.symbol,
            names
                .iter()
                .zip(operators.iter().skip(published_count))
                .map(|(name, operator)| operator_symbol_seed(program, operator, name, has_sources)),
        );
        for (symbol, operator) in
            SymbolTableBuilder::child_handles(children).zip(operators.iter().skip(published_count))
        {
            insert_operator_symbol_children(&mut extension, program, symbol, operator, has_sources);
        }
    }
    extend_root_family!(
        data_definitions,
        Data,
        insert_data_symbol_children,
        evidence
    );
    extend_root_family!(
        type_aliases,
        TypeAlias,
        insert_type_alias_symbol_children,
        evidence
    );
    for index in roots.conformances..program.conformances.len() {
        let conformance = program.conformances[index].clone();
        let Some(alias) = &conformance.alias else {
            continue;
        };
        let symbol =
            extension.insert_top_level([symbol_seed(SymbolKind::Conformance, alias, has_sources)])
                [0];
        insert_conformance_symbol_children(
            &mut extension,
            evidence,
            program,
            symbol,
            &conformance,
            has_sources,
        );
        program.conformances[index].symbol = symbol;
    }
    for index in roots.machines..program.machines.len() {
        let machine = program.machines[index].clone();
        if machine.lexical_parent.is_valid() {
            continue;
        }
        let symbol = extension.insert_top_level([machine_symbol_seed(&machine, has_sources)])[0];
        program.machines[index].symbol = symbol;
    }
    extend_root_family!(
        propositions,
        Proposition,
        insert_proposition_symbol_children
    );
    extend_root_family!(
        mathematical_definitions,
        MathematicalDefinition,
        insert_mathematical_symbol_children
    );
    for index in roots.operators..program.operators.len() {
        let operator = program.operators[index].clone();
        let name = operator_symbol_name(program, &operator);
        let symbol = extension.insert_top_level([operator_symbol_seed(
            program,
            &operator,
            &name,
            has_sources,
        )])[0];
        insert_operator_symbol_children(&mut extension, program, symbol, &operator, has_sources);
        program.operators[index].symbol = symbol;
    }
    for index in roots.measures..program.measures.len() {
        let measure = program.measures[index].clone();
        let name = measure_symbol_name(program, &measure);
        let symbol = extension.insert_top_level([measure_symbol_seed(
            program,
            &measure,
            &name,
            has_sources,
        )])[0];
        insert_measure_symbol_children(&mut extension, symbol, &measure, has_sources);
        program.measures[index].symbol = symbol;
    }
    extend_root_family!(traits, Trait, insert_trait_symbol_children, evidence);
    for index in roots.wire_schemas..program.wire_schemas.len() {
        let schema = program.wire_schemas[index].clone();
        let symbol = extension.insert_top_level([symbol_seed(
            SymbolKind::WireSchema,
            &schema.name,
            has_sources,
        )])[0];
        program.wire_schemas[index].symbol = symbol;
    }
    for declaration in const_declarations {
        let symbol = extension.insert_top_level([(
            SymbolKind::Const,
            SymbolNameRef::OwnedSource {
                value: declaration.semantic_name.as_str(),
                source_span: declaration.source_span,
            },
        )])[0];
        program
            .const_declarations
            .get_mut(declaration.declaration)
            .symbol = symbol;
    }

    program.symbols = extension.finish();
}

pub(super) fn build_symbol_table(
    evidence: &mut super::requirement_namespaces::PendingEvidence,
    program: &mut SymbolResolvedTrees,
    sources: Option<Arc<SourceMap>>,
    source_scoped_top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    const_declarations: &[crate::lowering::lowerer::PendingConstDeclaration],
) -> SymbolTable {
    let has_sources = sources.is_some();
    let root_operator_names = program
        .operators
        .iter()
        .map(|operator| operator_symbol_name(program, operator))
        .collect::<Vec<_>>();
    let measure_names = program
        .measures
        .iter()
        .map(|measure| measure_symbol_name(program, measure))
        .collect::<Vec<_>>();
    let mut builder = SymbolTableBuilder::with_sources_and_top_level_bindings(
        sources.clone(),
        source_scoped_top_level_bindings,
    );
    let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
    let root_children = builder.insert_children(
        root,
        builtin_type_symbols()
            .into_iter()
            .chain(builtin_function_symbols())
            .chain(fixed_core_declaration_symbols())
            .chain(
                program
                    .domain_definitions
                    .iter()
                    .map(|domain| symbol_seed(SymbolKind::Domain, &domain.name, has_sources)),
            )
            .chain(
                program
                    .data_definitions
                    .iter()
                    .map(|data| symbol_seed(SymbolKind::Data, &data.name, has_sources)),
            )
            .chain(
                program
                    .type_aliases
                    .iter()
                    .map(|alias| symbol_seed(SymbolKind::TypeAlias, &alias.name, has_sources)),
            )
            .chain(program.conformances.iter().filter_map(|conformance| {
                conformance
                    .alias
                    .as_ref()
                    .map(|alias| symbol_seed(SymbolKind::Conformance, alias, has_sources))
            }))
            .chain(
                program
                    .machines
                    .iter()
                    .filter(|machine| !machine.lexical_parent.is_valid())
                    .map(|machine| machine_symbol_seed(machine, has_sources)),
            )
            .chain(program.propositions.iter().map(|proposition| {
                symbol_seed(SymbolKind::Proposition, &proposition.name, has_sources)
            }))
            .chain(program.mathematical_definitions.iter().map(|definition| {
                symbol_seed(
                    SymbolKind::MathematicalDefinition,
                    &definition.name,
                    has_sources,
                )
            }))
            .chain(
                root_operator_names
                    .iter()
                    .zip(program.operators.iter())
                    .map(|(name, operator)| {
                        operator_symbol_seed(program, operator, name, has_sources)
                    }),
            )
            .chain(
                measure_names
                    .iter()
                    .zip(program.measures.iter())
                    .map(|(name, measure)| {
                        measure_symbol_seed(program, measure, name, has_sources)
                    }),
            )
            .chain(program.traits.iter().map(|trait_definition| {
                symbol_seed(SymbolKind::Trait, &trait_definition.name, has_sources)
            }))
            .chain(program.wire_schemas.iter().map(|wire_schema| {
                symbol_seed(SymbolKind::WireSchema, &wire_schema.name, has_sources)
            }))
            .chain(const_declarations.iter().map(|declaration| {
                (
                    SymbolKind::Const,
                    SymbolNameRef::OwnedSource {
                        value: declaration.semantic_name.as_str(),
                        source_span: declaration.source_span,
                    },
                )
            })),
    );
    let mut root_children = SymbolTableBuilder::child_handles(root_children);

    for builtin_type in builtin_type_symbols() {
        if let Some(builtin_symbol) = root_children.next() {
            insert_builtin_type_symbol_children(&mut builder, builtin_symbol, builtin_type);
        }
    }
    for _ in 0..builtin_function_symbols().len() {
        let _ = root_children.next();
    }
    for _ in 0..FixedCoreDeclaration::COUNT {
        let _ = root_children.next();
    }
    macro_rules! install_root_family {
        ($roster:ident, $insert:path $(, $evidence:expr)*) => {
            for ordinal in 0..program.$roster.len() {
                let item = &program.$roster[ordinal];
                if let Some(symbol) = root_children.next() {
                    $insert(&mut builder $(, $evidence)*, program, symbol, item, has_sources);
                    program.$roster[ordinal].symbol = symbol;
                }
            }
        };
    }
    install_root_family!(domain_definitions, insert_domain_symbol_children);
    install_root_family!(data_definitions, insert_data_symbol_children, evidence);
    install_root_family!(type_aliases, insert_type_alias_symbol_children, evidence);
    for ordinal in 0..program.conformances.len() {
        let conformance = &program.conformances[ordinal];
        if conformance.alias.is_some()
            && let Some(conformance_symbol) = root_children.next()
        {
            insert_conformance_symbol_children(
                &mut builder,
                evidence,
                program,
                conformance_symbol,
                conformance,
                has_sources,
            );
            program.conformances[ordinal].symbol = conformance_symbol;
        }
    }
    for index in 0..program.machines.len() {
        if !program.machines[index].lexical_parent.is_valid() {
            program.machines[index].symbol = root_children.next().unwrap_or_default();
        }
    }
    install_root_family!(propositions, insert_proposition_symbol_children);
    install_root_family!(
        mathematical_definitions,
        insert_mathematical_symbol_children
    );
    install_root_family!(operators, insert_operator_symbol_children);
    for ordinal in 0..program.measures.len() {
        let measure = &program.measures[ordinal];
        if let Some(measure_symbol) = root_children.next() {
            insert_measure_symbol_children(&mut builder, measure_symbol, measure, has_sources);
            program.measures[ordinal].symbol = measure_symbol;
        }
    }
    install_root_family!(traits, insert_trait_symbol_children, evidence);
    program.wire_schemas.for_each_mut(|schema| {
        schema.symbol = root_children.next().unwrap_or_default();
    });
    for declaration in const_declarations {
        program
            .const_declarations
            .get_mut(declaration.declaration)
            .symbol = root_children.next().unwrap_or_default();
    }

    builder.finish()
}

/*
    Add the selected declaration cohort's own children after root identities
    exist. Carrier qualification supplies neither field aliases nor storage.
*/
pub(super) fn insert_selected_machine_children(
    evidence: &mut super::requirement_namespaces::PendingEvidence,
    program: &mut SymbolResolvedTrees,
    table: SymbolTable,
    sources: Option<Arc<SourceMap>>,
    first_machine: usize,
    has_sources: bool,
) -> SymbolTable {
    let mut extension = table.begin_extension(sources.clone(), Vec::new());
    for index in first_machine..program.machines.len() {
        let machine = program.machines[index].clone();
        let symbol = if machine.lexical_parent.is_valid() {
            let parent = program.machines.get(machine.lexical_parent).symbol;
            let children =
                extension.append_children(parent, [machine_symbol_seed(&machine, has_sources)]);
            program.machines[index].symbol = children.start();
            children.start()
        } else {
            machine.symbol
        };
        insert_machine_symbol_children(
            &mut extension,
            evidence,
            program,
            symbol,
            &machine,
            has_sources,
        );
    }
    extension.finish()
}

pub(super) fn append_runtime_callable_symbols(
    program: &mut SymbolResolvedTrees,
    start: usize,
) -> Vec<crate::source_resolved::callable_values::RuntimeCallableContractHandle> {
    let pending = program
        .tables
        .declarations
        .runtime_callable_contracts
        .iter_from(start)
        .filter(|(_, contract)| !contract.signature.symbol.is_valid())
        .map(|(handle, contract)| (handle, contract.signature.clone()))
        .collect::<Vec<_>>();
    if pending.is_empty() {
        return Vec::new();
    }
    let root = program.symbols.root();
    let sources = program.symbols.source_map();
    let has_sources = sources.is_some();
    let mut extension = std::mem::take(&mut program.symbols).begin_extension(sources, Vec::new());
    let mut evidence = Vec::new();
    let mut appended = Vec::with_capacity(pending.len());
    for (handle, signature) in pending {
        let symbol = extension
            .append_children(
                root,
                [symbol_seed(
                    SymbolKind::CallableContract,
                    &signature.name,
                    has_sources,
                )],
            )
            .start();
        children::insert_callable_signature_children(
            &mut extension,
            &mut evidence,
            program,
            symbol,
            &signature,
            has_sources,
        );
        program
            .tables
            .declarations
            .runtime_callable_contracts
            .get_mut(handle)
            .signature
            .symbol = symbol;
        appended.push(handle);
    }
    let mut symbols = extension.finish();
    super::requirement_namespaces::install_evidence(program, &mut symbols, evidence);
    program.symbols = symbols;
    appended
}

/*
    Append implementation-owned children after the whole declaration cohort
    has identities. A later completion uses this same operation with a selected
    cohort: existing state/parameter/local handles are never assigned again.
    Returns whether any state received a fresh symbol.
*/
pub(super) fn append_body_symbols(
    program: &mut SymbolResolvedTrees,
    selected_machines: &[symbols::SymbolHandle],
) -> Result<bool, Vec<diagnostics::Diagnostic>> {
    if selected_machines.iter().any(|selected| {
        !selected.is_valid()
            || !program
                .machines
                .iter()
                .any(|machine| machine.symbol == *selected)
    }) {
        return Err(vec![
            diagnostics::Diagnostic::error(
                "body symbol completion requires an existing machine declaration",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
        ]);
    }
    let selected = crate::resolver::SelectedMachines::new(selected_machines);
    let has_sources = program.symbols.source_files().next().is_some();
    let mut new_states = Vec::new();
    let declarations = &mut program.tables.declarations;
    for machine in program.roots.machines.iter() {
        if !selected.contains(machine.symbol) {
            continue;
        }
        for state_handle in declarations
            .machine_state_handles
            .span_or_empty(machine.states)
        {
            let state = declarations.machine_states.get_mut(*state_handle);
            if !state.symbol.is_valid() {
                let inserted = program.symbols.append_children(
                    machine.symbol,
                    [symbol_seed(SymbolKind::State, &state.name, has_sources)],
                );
                state.symbol = inserted.start();
                new_states.push((machine.type_parameters, *state_handle));
            }
            let parameters = declarations
                .state_parameters
                .span_mut_or_empty(state.parameters);
            let inserted = program.symbols.append_children(
                state.symbol,
                parameters
                    .iter()
                    .filter(|parameter| !parameter.symbol.is_valid())
                    .map(|parameter| {
                        symbol_seed(SymbolKind::Parameter, &parameter.name, has_sources)
                    }),
            );
            for (parameter, symbol) in parameters
                .iter_mut()
                .filter(|parameter| !parameter.symbol.is_valid())
                .zip(SymbolTableBuilder::child_handles(inserted))
            {
                parameter.symbol = symbol;
            }
            let statements = declarations
                .state_statements
                .span_mut_or_empty(state.construction_statement_span());
            append_local_symbols(&mut program.symbols, state.symbol, statements);
            let graphs: Vec<_> = statements
                .iter()
                .filter_map(|statement| {
                    if let crate::source_resolved::statement::Statement::Assembly(handle) =
                        statement
                    {
                        Some(*handle)
                    } else {
                        None
                    }
                })
                .collect();
            for handle in graphs {
                let graph = declarations.assembly_graphs.get(handle);
                for block in declarations.assembly_blocks.span_or_empty(graph.blocks) {
                    append_local_symbols(
                        &mut program.symbols,
                        state.symbol,
                        declarations
                            .state_statements
                            .span_mut_or_empty(block.instructions),
                    );
                }
            }
            // A block value's locals are the state's locals too; scope
            // routing decides where each one is visible.
            let blocks = crate::source_resolved::block_values::nested_block_statement_spans(
                &program.tables.bodies.expressions,
                &declarations.state_statements,
                declarations
                    .state_statements
                    .span_or_empty(state.construction_statement_span()),
            );
            for block in blocks {
                append_local_symbols(
                    &mut program.symbols,
                    state.symbol,
                    declarations.state_statements.span_mut_or_empty(block),
                );
            }
        }
    }
    let added_states = !new_states.is_empty();
    for (type_parameters, state_handle) in new_states {
        let state = declarations.machine_states.get_mut(state_handle);
        let type_parameters = declarations
            .data_type_parameters
            .span_or_empty(type_parameters);
        for parameter in declarations
            .state_parameters
            .span_mut_or_empty(state.parameters)
        {
            super::type_references::assign_type_reference_symbol_with_locals_and_constraints(
                &program.symbols,
                &mut declarations.child_type_references,
                &program.tables.types.constraints,
                type_parameters,
                &mut parameter.type_reference,
            );
        }
        if let Some(return_type) = &mut state.return_type {
            super::type_references::assign_type_reference_symbol_with_locals_and_constraints(
                &program.symbols,
                &mut declarations.child_type_references,
                &program.tables.types.constraints,
                type_parameters,
                return_type,
            );
        }
    }
    Ok(added_states)
}

pub(super) fn bind_package_openings(
    program: &mut SymbolResolvedTrees,
    first_parameter: usize,
    first_statement: usize,
    first_opening: usize,
) -> Result<(), diagnostics::Diagnostic> {
    use crate::source_resolved::statement::Statement;
    use diagnostics::Diagnostic;
    let types = &mut program.tables.declarations.child_type_references;
    if types.package_openings.storage_slice().len() <= first_opening {
        return Ok(());
    }
    let has_sources = program.symbols.source_files().next().is_some();
    let bindings = program
        .tables
        .declarations
        .state_parameters
        .iter_from(first_parameter)
        .map(|(_, parameter)| (parameter.symbol, &parameter.type_reference))
        .chain(
            program
                .tables
                .declarations
                .state_statements
                .iter_from(first_statement)
                .filter_map(|(_, statement)| {
                    if let Statement::LocalData(local) = statement {
                        Some((local.symbol, &local.type_reference))
                    } else {
                        None
                    }
                }),
        );
    for (owner, reference) in bindings {
        if !owner.is_valid() {
            continue;
        }
        let span = types.annotation_opening_span(reference);
        let opened = types.package_openings.span_mut_or_empty(span);
        for i in 0..opened.len() {
            let (previous, remaining) = opened.split_at_mut(i);
            let opening = &mut remaining[0];
            if previous
                .iter()
                .any(|other| other.name.as_str() == opening.name.as_str())
            {
                return Err(Diagnostic::error("duplicate name for a package opening")
                    .with_source_span(opening.name.source_span())
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::PackageOpeningNameConflict,
                    ));
            }
            if opening.symbol.is_valid() {
                if program.symbols.get(opening.symbol).parent != owner {
                    return Err(Diagnostic::error(
                        "package witness belongs to a different binding",
                    )
                    .with_source_span(opening.name.source_span())
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidPackageOpening));
                }
                continue;
            }
            opening.symbol = program
                .symbols
                .find_child_by_name_and_kind(
                    owner,
                    opening.name.as_str(),
                    SymbolKind::TypeParameter,
                )
                .unwrap_or_else(|| {
                    program
                        .symbols
                        .append_children(
                            owner,
                            [symbol_seed(
                                SymbolKind::TypeParameter,
                                &opening.name,
                                has_sources,
                            )],
                        )
                        .start()
                });
        }
    }
    Ok(())
}

/*
    The same append-only declaration allocation serves ordinary bodies and
    one-shot lexical input preparation. Already indexed locals keep identity.
*/
pub(super) fn append_local_symbols(
    symbols: &mut SymbolTable,
    state: symbols::SymbolHandle,
    statements: &mut [crate::source_resolved::statement::Statement],
) {
    use crate::source_resolved::statement::Statement;
    let has_sources = symbols.source_files().next().is_some();
    let inserted = symbols.append_children(
        state,
        statements.iter().filter_map(|statement| match statement {
            Statement::LocalData(local) if !local.symbol.is_valid() => {
                Some(symbol_seed(SymbolKind::Local, &local.name, has_sources))
            }
            _ => None,
        }),
    );
    let locals = statements
        .iter_mut()
        .filter_map(|statement| match statement {
            Statement::LocalData(local) if !local.symbol.is_valid() => Some(local),
            _ => None,
        });
    for (local, symbol) in locals.zip(SymbolTableBuilder::child_handles(inserted)) {
        local.symbol = symbol;
    }
}
