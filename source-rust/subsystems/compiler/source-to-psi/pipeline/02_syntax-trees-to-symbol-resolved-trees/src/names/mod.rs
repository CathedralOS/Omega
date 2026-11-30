/*
    Symbol table construction and identity assignment.

    `assign_symbols` builds the table from every declaration, then assigns
    symbols to top-level references, type references, propositions, measures,
    contracts, domain facts, and statements. The seeded variant extends a
    retained base table with a later stratum in place. Static module calls
    normalize here once module namespaces exist.
*/

pub(crate) mod runtime_callable_scopes;

use std::sync::Arc;

use crate::source_inputs::SourceMap;
use crate::source_resolved::SymbolResolvedTrees;

mod runtime_callable_types;
mod symbol_table;

use symbol_table::build_symbol_table;
use type_references::assign_type_reference_symbols;

mod contracts;
pub(crate) mod domain_attachments;
mod domain_facts;
mod expression_paths;
mod expressions;
mod lookup;
mod mathematical;
mod measures;
pub(crate) mod member_namespaces;
pub(crate) mod public_interfaces;
mod repeated_locals;

mod propositions;
mod qualified_calls;
pub(crate) mod recursive_tail_calls;
pub(crate) mod requirement_namespaces;
pub(crate) mod scopes;
pub(crate) use scopes::{owned_conformance_namespace, owned_conformance_realization};
mod paths;
pub(crate) use paths::qualified_declaration_owners;
mod statements;
pub(crate) mod target_machine_families;
pub(crate) mod target_siblings;
mod targets;
pub(crate) use targets::machine_entry_symbol;
mod top_level;
pub(crate) mod type_predicates;
mod type_references;
pub(crate) use type_references::bind_service_application_arguments;

use contracts::assign_contract_reference_symbols;
use domain_facts::assign_domain_fact_symbols;
use statements::{assign_machine_signature_reference_symbols, assign_statement_reference_symbols};
use top_level::assign_top_level_symbols;

// The named entry takes precedence over the parser's implicit entry. Both the
// symbol table and the provisional conformance catalog use this selection rule.
pub(crate) fn select_machine_entry<T>(
    name: &str,
    mut state_named: impl FnMut(&str) -> Option<T>,
) -> Option<T> {
    // A static call can already carry its fully qualified declaration name
    // when a retained contract is resolved again. Its entry is a child of
    // the selected machine and uses only the final name component.
    let leaf = name.rsplit_once("::").map_or(name, |(_, leaf)| leaf);
    state_named(leaf).or_else(|| state_named("entry"))
}

#[derive(Default)]
pub(crate) struct NamespaceDeclarations {
    file_imports: Vec<FileImport>,
}

/// An authored `use path.omg as alias;`, kept for callers that admit sources
/// without the compiler's file loader.
struct FileImport {
    span: source_text::SourceSpan,
    has_code: bool,
    root: Option<String>,
    path: String,
    alias: String,
}

impl NamespaceDeclarations {
    pub(crate) fn record_import(
        &mut self,
        syntax: &syntax_trees::SyntaxTrees,
        import: &syntax_trees::item::UseItem,
    ) {
        use syntax_trees::item::FileQualifierRole;
        if !import
            .qualifiers
            .iter()
            .any(|usage| usage.role != FileQualifierRole::Product)
        {
            return;
        }
        let mut path = syntax
            .items
            .identifier_path_members(import.components)
            .iter()
            .map(|name| name.as_str(syntax))
            .collect::<Vec<_>>()
            .join("/");
        path.push_str(".omg");
        self.file_imports.push(FileImport {
            span: import.span,
            has_code: import
                .qualifiers
                .iter()
                .any(|usage| usage.role == FileQualifierRole::Code),
            root: import
                .root
                .as_ref()
                .map(|name| name.as_str(syntax).to_owned()),
            path,
            alias: import.alias.as_str(syntax).to_owned(),
        });
    }

    /// Register each selected file and its visible aliases before lowering headers.
    pub(crate) fn register(&self, symbols: &mut SymbolTable) -> Result<(), Vec<Diagnostic>> {
        if let Some(sources) = symbols.source_map() {
            for file in sources.selected_files() {
                let path = file
                    .directory_namespace()
                    .map_err(|reason| vec![Diagnostic::error(reason)])?;
                if path.is_empty() || symbols.source_module(file.source_id).is_valid() {
                    continue;
                }
                let anchor = file.source_span(source_text::Span::default());
                symbols
                    .register_source_module(
                        file.source_id,
                        path.into_iter().map(|name| (name, anchor)),
                    )
                    .map_err(|message| vec![Diagnostic::error(message)])?;
            }
        }
        for import in &self.file_imports {
            if !import.has_code
                && symbols.source_file(import.span).is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Build
                })
            {
                // Only an explicitly supplied host file can be used for ordinary reflection.
                // A similarly named Product file already in the forest is not a host binding.
                continue;
            }
            symbols.register_source_file_import(
                import.span.source_id,
                import.root.as_deref(),
                &import.path,
                &import.alias,
            );
        }
        Ok(())
    }
}

/*
    The full symbol-assignment orchestration over a ready table: top-level
    identity first, then generic origins, then the typed reference,
    proposition, mathematical, measure, contract, domain-fact and signature
    passes in dependency order. Both the initial and extension drivers run
    the same sequence.
*/
fn assign_program_symbols(
    program: &mut SymbolResolvedTrees,
    symbols: &SymbolTable,
    generic_origin_frontier: usize,
    storage: crate::resolution::lowering::lowerer::StorageWatermarks,
    runtime_callable_scopes: &mut crate::resolution::names::runtime_callable_scopes::RuntimeCallableScopes,
    runtime_callable_contracts: &[crate::source_resolved::callable_values::RuntimeCallableContractHandle],
) -> Vec<Diagnostic> {
    let mut diagnostics = assign_top_level_symbols(program, symbols);
    // Parameter symbols exist after declaration assignment. A witness is a child of its
    // exact binding, and becomes visible only to that binding's lexical successors.
    let symbols_with_openings = if program
        .tables
        .declarations
        .child_type_references
        .package_openings
        .storage_slice()
        .len()
        > storage.package_openings
    {
        if let Err(error) = symbol_table::bind_package_openings(
            program,
            storage.state_parameters,
            storage.state_statements,
            storage.package_openings,
        ) {
            diagnostics.push(error);
            return diagnostics;
        }
        Some(program.symbols.clone())
    } else {
        None
    };
    let symbols = symbols_with_openings.as_ref().unwrap_or(symbols);
    if let Err(error) = runtime_callable_scopes.bind_program(program) {
        diagnostics.push(error);
        return diagnostics;
    }
    let declaration_scopes = match scopes::DeclarationScopeIndex::build(program, symbols) {
        Ok(scopes) => scopes,
        Err(errors) => {
            diagnostics.extend(errors);
            return diagnostics;
        }
    };
    let mut callable_openings = match runtime_callable_types::CallableOpenings::of(
        program,
        runtime_callable_contracts,
        None,
        Some(&declaration_scopes.declaration_type_scopes),
    ) {
        Ok(openings) => openings,
        Err(errors) => {
            diagnostics.extend(errors);
            return diagnostics;
        }
    };
    assign_generic_application_origin_symbols(program, symbols, generic_origin_frontier);
    assign_type_reference_symbols(program, symbols, &mut callable_openings);
    if let Err(errors) = runtime_callable_types::assign_signatures(
        program,
        symbols,
        runtime_callable_contracts,
        &callable_openings,
        Some(&declaration_scopes.declaration_type_scopes),
    ) {
        diagnostics.extend(errors);
        return diagnostics;
    }
    type_references::assign_declaration_type_value_expression_symbols(program, symbols);
    propositions::assign_proposition_expression_symbols(program, symbols);
    mathematical::assign_mathematical_expression_symbols(program, symbols);
    measures::assign_measure_expression_symbols(program, symbols);
    if let Err(errors) = assign_contract_reference_symbols(
        program,
        symbols,
        runtime_callable_contracts,
        &callable_openings,
        true,
        Some(&declaration_scopes),
    ) {
        diagnostics.extend(errors);
    }
    assign_domain_fact_symbols(program, symbols);
    if let Err(errors) =
        assign_machine_signature_reference_symbols(program, symbols, Some(&declaration_scopes))
    {
        diagnostics.extend(errors);
    }
    diagnostics
}

/*
    The integer carriers this forest spells that have no fixed root slot:
    `u13` as a type, a path qualifier or a static selection, and `7u13` as
    a literal with that carrier.
    Names can only be bound to symbols that exist, so the table is given one
    builtin type per carrier before any reference is resolved. Whether a
    spelling is used as a type is not decided here: an unused symbol binds
    nothing, and a carrier this scan missed stays unresolved and is refused
    where it is used.

    An application `u<N>` or `i<N>` that the width pass left as written (its
    width is a const parameter or must be computed) names the family head,
    which is installed for the same reason.
*/
#[derive(Default)]
pub(crate) struct SpelledIntegers {
    carriers: Vec<numerics::integer_carrier::FixedInteger>,
    family_heads: bool,
}

impl SpelledIntegers {
    pub(crate) fn install(&self, symbols: &mut SymbolTable) {
        symbols.install_integer_types(self.carriers.iter().copied());
        if self.family_heads {
            symbols.install_integer_families();
        }
    }

    fn record_carrier(&mut self, carrier: numerics::integer_carrier::FixedInteger) {
        if symbols::BuiltinTypeAtom::Integer(carrier)
            .roster_ordinal()
            .is_none()
        {
            self.carriers.push(carrier);
        }
    }

    fn record_name(&mut self, name: &str) {
        if matches!(name, "u" | "i") {
            self.family_heads = true;
        } else if let Some(carrier) =
            numerics::integer_carrier::FixedInteger::from_decimal_spelling(name)
        {
            self.record_carrier(carrier);
        }
    }

    fn record_selection(
        &mut self,
        syntax: &syntax_trees::SyntaxTrees,
        argument: &syntax_trees::expression::StaticMachineArgument,
    ) {
        for name in &argument.path {
            self.record_name(name.as_str(syntax));
        }
        if let Some(application) = &argument.application {
            self.record_application(syntax, application);
        }
    }

    fn record_application(
        &mut self,
        syntax: &syntax_trees::SyntaxTrees,
        application: &syntax_trees::expression::StaticSymbolApplication,
    ) {
        for argument in &application.arguments {
            self.record_selection(syntax, argument);
        }
        if let Some(member) = syntax.expressions.static_member(application.member) {
            self.record_selection(syntax, member);
        }
    }
}

pub(crate) fn spelled_integers(syntax: &syntax_trees::SyntaxTrees) -> SpelledIntegers {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::types::TypeReferenceNode;
    let mut integers = SpelledIntegers::default();
    for (_, node) in syntax.type_references.iter_type_references() {
        match node {
            TypeReferenceNode::Named(name)
            | TypeReferenceNode::Generic {
                base_name: name, ..
            } => {
                integers.record_name(name.as_str(syntax));
            }
            TypeReferenceNode::StaticSelection(selection) => {
                integers.record_selection(syntax, selection)
            }
            _ => {}
        }
    }
    for (_, node) in syntax.expressions.iter_expressions() {
        match node {
            ExpressionNode::Integer(literal) => {
                if let Some(landing) = literal.landing() {
                    match landing.landed_type {
                        numeric_literals::LandedIntegerType::Fixed(carrier) => {
                            integers.record_carrier(carrier)
                        }
                        numeric_literals::LandedIntegerType::Unbounded(_) => {
                            integers.family_heads = true
                        }
                        numeric_literals::LandedIntegerType::Addr => {}
                    }
                }
            }
            ExpressionNode::Name {
                members,
                application,
            } => {
                let members = syntax.expressions.identifier_path_members(*members);
                // A standalone expression name is a value. Only its qualifiers can name types.
                for qualifier in members.split_last().map_or(&[][..], |(_, head)| head) {
                    integers.record_name(qualifier.as_str(syntax));
                }
                if let Some(application) = application {
                    integers.record_application(syntax, application);
                }
            }
            ExpressionNode::Call(call) => {
                for argument in &call.machine_arguments {
                    integers.record_selection(syntax, argument);
                }
            }
            _ => {}
        }
    }
    integers.carriers.sort_unstable();
    integers.carriers.dedup();
    integers
}

pub(crate) fn assign_symbols(
    program: &mut SymbolResolvedTrees,
    sources: Option<Arc<SourceMap>>,
    source_scoped_top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    const_declarations: &[crate::resolution::lowering::lowerer::PendingConstDeclaration],
    namespace_declarations: &NamespaceDeclarations,
    generic_origin_frontier: usize,
    operand_bindings: &[(
        crate::source_resolved::types::OperandLifetimeOwnerHandle,
        crate::resolution::lowering::operand_owners::DeclarationInput,
    )],
    runtime_callable_scopes: &mut crate::resolution::names::runtime_callable_scopes::RuntimeCallableScopes,
    integers: &SpelledIntegers,
) -> Result<(), Vec<Diagnostic>> {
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
    crate::resolution::lowering::operand_owners::bind_program(program, operand_bindings)?;
    let symbols = program.symbols.clone();
    let diagnostics = assign_program_symbols(
        program,
        &symbols,
        generic_origin_frontier,
        crate::resolution::lowering::lowerer::StorageWatermarks::default(),
        runtime_callable_scopes,
        &runtime_callable_contracts,
    );
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn assign_symbols_against_resolved_base(
    program: &mut SymbolResolvedTrees,
    sources: Arc<SourceMap>,
    source_scoped_top_level_bindings: Vec<crate::source_symbols::SourceScopedTopLevelBinding>,
    roots: crate::resolution::lowering::lowerer::RootWatermarks,
    storage: crate::resolution::lowering::lowerer::StorageWatermarks,
    const_declarations: &[crate::resolution::lowering::lowerer::PendingConstDeclaration],
    namespace_declarations: &NamespaceDeclarations,
    generic_origin_frontier: usize,
    operand_bindings: &[(
        crate::source_resolved::types::OperandLifetimeOwnerHandle,
        crate::resolution::lowering::operand_owners::DeclarationInput,
    )],
    runtime_callable_scopes: &mut crate::resolution::names::runtime_callable_scopes::RuntimeCallableScopes,
    integers: &SpelledIntegers,
) -> Result<(), Vec<Diagnostic>> {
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
    crate::resolution::lowering::operand_owners::bind_program(program, operand_bindings)?;
    let symbols = program.symbols.clone();
    let diagnostics = assign_program_symbols(
        program,
        &symbols,
        generic_origin_frontier,
        storage,
        runtime_callable_scopes,
        &runtime_callable_contracts,
    );
    if diagnostics.is_empty() {
        Ok(())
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
) {
    let initializers = initializers.into_iter().collect::<Vec<_>>();
    if initializers.is_empty() {
        return;
    }
    let attached_machines = scopes::attached_machines(program);
    let binder_roles = scopes::BinderRoles::of(program, &program.symbols);
    let declarations = &mut program.tables.declarations;
    let mut scope = scopes::MachineScope {
        attached_machines: &attached_machines,
        binder_roles: &binder_roles,
        resolution_indexes: &program.resolution_indexes,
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
        scope.symbol = program
            .roots
            .const_declarations
            .iter()
            .find(|declaration| {
                declaration.initializer == initializer
                    || declaration.authored_initializer == initializer
            })
            .map_or_else(symbols::SymbolHandle::invalid, |declaration| {
                declaration.symbol
            });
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

pub(crate) use lookup::{
    DomainMembership, MembershipSelection, builtin_type_atom_by_symbol_name, constructor_type,
    domain_name_reaches, membership_domain_lookup, membership_selection,
    qualified_payload_free_case_type,
};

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
    let operand_bindings = crate::resolution::lowering::operand_owners::bindings(lowerer)?;
    let seeded_roots = lowerer.seed.map(|seed| (seed.roots, seed.storage));
    let first_machine = seeded_roots.map_or(0, |(roots, _)| roots.machines);
    match seeded_roots {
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
                vec![Diagnostic::error(
                    "seeded symbol resolution requires retained source custody",
                )]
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
            )?;
        }
    }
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
        None,
    )?;
    lowerer
        .symbol_resolved_trees
        .generic_binding_overlaps
        .extend(header_overlaps);
    let current = crate::resolution::lowering::lowerer::StorageWatermarks::capture(
        &lowerer.symbol_resolved_trees,
    );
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
    let selected = crate::resolution::SelectedMachines::new(selected_machines);
    lowerer
        .symbol_resolved_trees
        .generic_binding_overlaps
        .retain(|overlap| !selected.contains(overlap.machine));
    lowerer
        .symbol_resolved_trees
        .generic_binding_overlaps
        .extend(body_overlaps);
    let current = crate::resolution::lowering::lowerer::StorageWatermarks::capture(
        &lowerer.symbol_resolved_trees,
    );
    lowerer.validated_expressions = current.expressions;
    lowerer.validated_statements = current.state_statements;
    lowerer.bound_state_parameters = current.state_parameters;
    lowerer.bound_state_statements = current.state_statements;
    lowerer.bound_package_openings = current.package_openings;
    lowerer.bound_runtime_callable_contracts = current.runtime_callable_contracts;
    Ok(())
}

use crate::resolution::lowering::lowerer::Lowerer;
use crate::source_symbols::SymbolTable;
use diagnostics::Diagnostic;
use symbol_table::insert_selected_machine_children;
use type_references::assign_generic_application_origin_symbols;
pub(crate) use type_references::assign_nominal_machine_requirement_arguments;
