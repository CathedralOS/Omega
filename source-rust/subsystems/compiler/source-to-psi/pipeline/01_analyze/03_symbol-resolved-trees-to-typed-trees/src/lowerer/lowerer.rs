/*
Typing entrance (`lower_symbol_resolved_trees`), cohort typing and settlement
(`type_resolved_cohort` and `close_typed_cohort`), terminating-record progress
normalization (`progress`), target-machine family telescopes, and append-only
seeded continuation (`seeded_continuation`).
*/

use crate::declarations::items::data::lower_data_definition;
use crate::declarations::items::domain::lower_domain_definition;
use crate::declarations::items::machine::{lower_machine, settle_satisfied_declarations_from};
use crate::declarations::items::mathematical::lower_mathematical_definition;
use crate::declarations::items::proposition::lower_proposition_definition;
use crate::declarations::items::trait_definition::lower_trait_definition;
use crate::declarations::items::type_aliases::lower_type_alias_definition;
use crate::expressions::exhaustiveness::validate_case_dispatch_exhaustiveness_in;
use crate::expressions::expression::lower_expression_handle;
use crate::lowerer::progress::normalize_machine_progress_premises;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_state::TypedTrees;
use crate::source_state::signature::AuthoredServiceReachTarget as ReachTarget;
use crate::tables::resolved_expressions;
use crate::types::type_reference::domain_constraints::normalize_domain_constraints;
use crate::types::type_reference::{lower_type_reference_into_table, validate_computed_arguments};
use diagnostics::{Diagnostic, TypingRefusalKind};
use symbols::SymbolHandle;

pub(crate) mod name;
pub(crate) mod progress;
pub(crate) mod seeded_continuation;

pub(crate) fn validate_resolved_semantics(
    symbol_resolved_trees: &SymbolResolvedTrees,
) -> Result<(), Diagnostic> {
    validate_resolved_semantics_in(symbol_resolved_trees, &TypingCohort::default())
}

pub(crate) fn validate_resolved_semantics_in(
    symbol_resolved_trees: &SymbolResolvedTrees,
    cohort: &TypingCohort<'_>,
) -> Result<(), Diagnostic> {
    crate::expressions::equality::validate_equality_operands_in(symbol_resolved_trees, cohort)?;

    validate_case_dispatch_exhaustiveness_in(symbol_resolved_trees, cohort)
}

pub fn lower_symbol_resolved_trees(
    symbol_resolved_trees: &SymbolResolvedTrees,
) -> Result<TypedTrees, Diagnostic> {
    validate_resolved_semantics(symbol_resolved_trees)?;
    lower_symbol_resolved_trees_with_tables(
        symbol_resolved_trees,
        symbol_resolved_trees.symbols.clone(),
        symbol_resolved_trees.service_reach_rows.clone(),
        symbol_resolved_trees.semantic_domains.clone(),
        symbol_resolved_trees.external_bindings.clone(),
        symbol_resolved_trees
            .authored_declaration_selections()
            .clone(),
    )
}

/// Lower owned `SymbolResolvedTrees` into `TypedTrees`, dropping the resolved
/// tree on return once typing completes.
///
/// Typing reads `service_reach_rows`, `semantic_domains`, `external_bindings`,
/// and `authored_declaration_selections` from both `source_trees` and
/// `typed_trees`, so those tables must stay populated on `symbol_resolved_trees`
/// until lowering finishes.
pub fn lower_symbol_resolved_trees_owned(
    symbol_resolved_trees: SymbolResolvedTrees,
) -> Result<TypedTrees, Diagnostic> {
    lower_symbol_resolved_trees(&symbol_resolved_trees)
}

fn lower_symbol_resolved_trees_with_tables(
    symbol_resolved_trees: &SymbolResolvedTrees,
    symbols: crate::source_symbols::SymbolTable,
    service_reach_rows: crate::source_tables::ServiceReachRowTable,
    semantic_domains: crate::source_tables::SemanticDomainTable,
    external_bindings: crate::source_tables::ExternalBindingTable,
    authored_declaration_selections: crate::source_selections::AuthoredDeclarationSelections,
) -> Result<TypedTrees, Diagnostic> {
    let mut typed_trees = TypedTrees {
        symbols,
        ..TypedTrees::default()
    };
    typed_trees
        .tables
        .reserve_for_counts(crate::source_state::TypedTreeTableCapacity {
            const_declarations: symbol_resolved_trees.const_declarations.len(),
            data_definitions: symbol_resolved_trees.data_definitions.len(),
            data_members: symbol_resolved_trees.tables.declarations.data_members.len(),
            data_payload_fields: symbol_resolved_trees
                .tables
                .declarations
                .data_payload_fields
                .len(),
            data_type_parameters: symbol_resolved_trees
                .tables
                .declarations
                .data_type_parameters
                .len(),
            domain_definitions: symbol_resolved_trees.domain_definitions.len(),
            proof_facts: symbol_resolved_trees.tables.declarations.proof_facts.len(),
            propositions: symbol_resolved_trees.propositions.len(),
            mathematical_definitions: symbol_resolved_trees.mathematical_definitions.len(),
            machines: symbol_resolved_trees.machines.len(),
            machine_states: symbol_resolved_trees
                .tables
                .declarations
                .machine_states
                .len(),
            state_parameters: symbol_resolved_trees
                .tables
                .declarations
                .state_parameters
                .len(),
            traits: symbol_resolved_trees.traits.len(),
            trait_requirements: symbol_resolved_trees
                .tables
                .declarations
                .trait_requirements
                .len(),
            trait_machine_signatures: symbol_resolved_trees
                .tables
                .declarations
                .trait_machine_signatures
                .len(),
            signature_contracts: symbol_resolved_trees
                .tables
                .declarations
                .signature_contracts
                .len(),
            signature_invokes: symbol_resolved_trees
                .tables
                .declarations
                .signature_invokes
                .len(),
            expressions: symbol_resolved_trees
                .tables
                .bodies
                .expressions
                .expression_count(),
            statements: symbol_resolved_trees
                .tables
                .bodies
                .statements
                .statement_count(),
            transition_targets: symbol_resolved_trees
                .tables
                .bodies
                .statements
                .transition_target_count(),
            type_references: symbol_resolved_trees
                .tables
                .types
                .references
                .type_reference_count(),
            type_constraints: symbol_resolved_trees.tables.types.constraints.len(),
        });
    let mut lowerer = Lowerer {
        // Type arguments are classified while expressions are lowered, so the
        // initial pass needs the resolved symbols from the start.
        typed_trees,
        source_trees: symbol_resolved_trees,
        generic_origins: crate::types::type_reference::generic_origins::GenericOriginIndex::build(
            symbol_resolved_trees,
        ),
        source_owner: SymbolHandle::invalid(),
        type_reference_exposure:
            Some(crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation),
        admits_contract_policy_operators: false,
        local_types: Default::default(),
        pending_blocks: Vec::new(),
        block_captures: Vec::new(),
        pending_case_pattern_fields: std::collections::VecDeque::new(),
    };
    lowerer.typed_trees.service_reach_rows = service_reach_rows;
    lowerer.typed_trees.authored_service_reach_rows = symbol_resolved_trees
        .authored_service_reach_rows
        .iter()
        .map(lower_authored_service_reach_row)
        .collect();
    lowerer.typed_trees.semantic_domains = semantic_domains;
    lowerer.typed_trees.external_bindings = external_bindings;
    lowerer
        .typed_trees
        .retain_authored_declaration_selections(authored_declaration_selections);
    let cohort = TypingCohort::default();
    type_resolved_cohort(&mut lowerer, &cohort)?;
    lowerer.finish(&cohort)
}

#[derive(Default)]
pub(crate) struct TypingCohort<'completed> {
    pub(crate) const_declarations: usize,
    pub(crate) data_definitions: usize,
    pub(crate) type_aliases: usize,
    pub(crate) domain_definitions: usize,
    pub(crate) propositions: usize,
    pub(crate) mathematical_definitions: usize,
    pub(crate) machines: usize,
    pub(crate) measures: usize,
    pub(crate) traits: usize,
    pub(crate) conformances: usize,
    pub(crate) wire_schemas: usize,
    pub(crate) generic_application_origins: usize,
    pub(crate) completed_machines: &'completed [SymbolHandle],
    completed_keys: Vec<(u32, u32)>,
    pub(crate) typed_machines: usize,
    pub(crate) typed_type_parameters: usize,
    pub(crate) typed_type_references: usize,
    pub(crate) typed_expressions: usize,
    pub(crate) typed_proof_facts: usize,
    pub(crate) typed_machine_token_bindings: usize,
    pub(crate) typed_service_reaches: usize,
    pub(crate) typed_product_operand_applications: usize,
    pub(crate) typed_static_machine_applications: usize,
    pub(crate) resolved_state_parameters: usize,
    pub(crate) resolved_machine_states: usize,
    pub(crate) resolved_state_statements: usize,
    pub(crate) resolved_data_members: usize,
    pub(crate) resolved_data_payload_fields: usize,
}

impl<'completed> TypingCohort<'completed> {
    pub(crate) fn continuing(resolved: &SymbolResolvedTrees, typed: &TypedTrees) -> Self {
        Self {
            const_declarations: resolved.const_declarations.len(),
            data_definitions: resolved.data_definitions.len(),
            type_aliases: resolved.type_aliases.len(),
            domain_definitions: resolved.domain_definitions.len(),
            propositions: resolved.propositions.len(),
            mathematical_definitions: resolved.mathematical_definitions.len(),
            machines: resolved.machines.len(),
            measures: resolved.measures.len(),
            traits: resolved.traits.len(),
            conformances: resolved.conformances.len(),
            wire_schemas: resolved.wire_schemas.len(),
            generic_application_origins: resolved.tables.types.generic_application_origins.len(),
            completed_machines: &[],
            completed_keys: Vec::new(),
            typed_machines: typed.machines().len(),
            typed_type_parameters: typed.data_type_parameters.len(),
            typed_type_references: typed.type_reference_table.type_reference_count(),
            typed_expressions: typed.expression_table.expression_count(),
            typed_proof_facts: typed.proof_facts.len(),
            typed_machine_token_bindings: typed.machine_token_bindings().len(),
            typed_service_reaches: typed.service_reaches.all_definitions().count(),
            typed_product_operand_applications: typed.product_operand_applications.len(),
            typed_static_machine_applications: typed
                .expression_table
                .static_machine_applications()
                .count(),
            resolved_state_parameters: resolved.tables.declarations.state_parameters.len(),
            resolved_machine_states: resolved.tables.declarations.machine_states.len(),
            resolved_state_statements: resolved.tables.declarations.state_statements.len(),
            resolved_data_members: resolved.tables.declarations.data_members.len(),
            resolved_data_payload_fields: resolved.tables.declarations.data_payload_fields.len(),
        }
    }

    pub(crate) fn with_type_references(frontier: usize) -> Self {
        Self {
            typed_type_references: frontier,
            ..Default::default()
        }
    }

    #[cfg(test)]
    pub(crate) fn for_expressions(frontier: usize) -> Self {
        Self {
            typed_expressions: frontier,
            ..Default::default()
        }
    }

    #[cfg(test)]
    pub(crate) fn for_expression_meanings(expressions: usize, type_references: usize) -> Self {
        Self {
            typed_expressions: expressions,
            typed_type_references: type_references,
            ..Default::default()
        }
    }

    #[cfg(test)]
    pub(crate) fn for_machines(frontier: usize, completed: &'completed [SymbolHandle]) -> Self {
        Self {
            typed_machines: frontier,
            ..Default::default()
        }
        .completing(completed)
    }

    pub(crate) fn is_fresh(&self) -> bool {
        self.const_declarations == 0
            && self.data_definitions == 0
            && self.type_aliases == 0
            && self.domain_definitions == 0
            && self.propositions == 0
            && self.mathematical_definitions == 0
            && self.machines == 0
            && self.measures == 0
            && self.traits == 0
            && self.conformances == 0
            && self.wire_schemas == 0
            && self.typed_machines == 0
            && self.typed_expressions == 0
            && self.typed_type_references == 0
            && self.completed_machines.is_empty()
    }

    pub(crate) fn owns_machine(&self, ordinal: usize, symbol: SymbolHandle) -> bool {
        ordinal >= self.typed_machines || self.completes(symbol)
    }

    pub(crate) fn declarations(
        &self,
        program: &TypedTrees,
    ) -> crate::source_state::references::DeclarationSelection {
        let capacity = program
            .type_aliases()
            .len()
            .saturating_sub(self.type_aliases)
            + program
                .data_definitions()
                .len()
                .saturating_sub(self.data_definitions)
            + program.traits().len().saturating_sub(self.traits)
            + program
                .conformances()
                .len()
                .saturating_sub(self.conformances)
            + program
                .propositions()
                .len()
                .saturating_sub(self.propositions)
            + program
                .mathematical_definitions()
                .len()
                .saturating_sub(self.mathematical_definitions)
            + program.measures().len().saturating_sub(self.measures)
            + program
                .const_declarations()
                .len()
                .saturating_sub(self.const_declarations)
            + program
                .machine_token_bindings()
                .len()
                .saturating_sub(self.typed_machine_token_bindings)
            + program
                .domain_definitions()
                .len()
                .saturating_sub(self.domain_definitions)
            + program
                .wire_schemas()
                .len()
                .saturating_sub(self.wire_schemas)
            + program.machines().len().saturating_sub(self.typed_machines)
            + self.completed_machines.len();
        let mut symbols = Vec::with_capacity(capacity);
        symbols.extend(
            program
                .type_aliases()
                .iter()
                .skip(self.type_aliases)
                .map(|item| item.symbol),
        );
        symbols.extend(
            program
                .data_definitions()
                .iter()
                .skip(self.data_definitions)
                .map(|item| item.symbol),
        );
        symbols.extend(
            program
                .traits()
                .iter()
                .skip(self.traits)
                .map(|item| item.symbol),
        );
        symbols.extend(
            program
                .conformances()
                .iter()
                .skip(self.conformances)
                .map(|item| item.symbol),
        );
        symbols.extend(
            program
                .propositions()
                .iter()
                .skip(self.propositions)
                .map(|item| item.symbol),
        );
        symbols.extend(
            program
                .mathematical_definitions()
                .iter()
                .skip(self.mathematical_definitions)
                .map(|item| item.symbol),
        );
        symbols.extend(
            program
                .measures()
                .iter()
                .skip(self.measures)
                .map(|item| item.symbol),
        );
        symbols.extend(
            program
                .const_declarations()
                .iter()
                .skip(self.const_declarations)
                .map(|item| item.symbol),
        );
        symbols.extend(
            program
                .machine_token_bindings()
                .iter()
                .skip(self.typed_machine_token_bindings)
                .map(|item| item.symbol),
        );
        symbols.extend(
            program
                .domain_definitions()
                .iter()
                .skip(self.domain_definitions)
                .flat_map(|domain| {
                    std::iter::once(domain.symbol).chain(
                        program
                            .domain_operators(domain)
                            .iter()
                            .map(|operator| operator.symbol),
                    )
                }),
        );
        symbols.extend(
            program
                .wire_schemas()
                .iter()
                .skip(self.wire_schemas)
                .map(|item| item.symbol),
        );
        symbols.extend(
            program
                .machines()
                .iter()
                .skip(self.typed_machines)
                .map(|item| item.symbol),
        );
        symbols.extend(self.completed_machines.iter().copied());
        crate::source_state::references::DeclarationSelection::from_symbols(symbols)
    }

    pub(crate) fn completing(mut self, machines: &'completed [SymbolHandle]) -> Self {
        self.completed_machines = machines;
        self.completed_keys = machines.iter().map(|symbol| symbol_key(*symbol)).collect();
        if self.completed_keys.len() > 1 && !self.completed_keys.is_sorted() {
            self.completed_keys.sort_unstable();
        }
        self
    }

    pub(crate) fn completes(&self, symbol: SymbolHandle) -> bool {
        !self.completed_keys.is_empty()
            && self
                .completed_keys
                .binary_search(&symbol_key(symbol))
                .is_ok()
    }
}

pub(crate) fn symbol_key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

pub(crate) fn type_resolved_cohort(
    lowerer: &mut Lowerer<'_>,
    cohort: &TypingCohort<'_>,
) -> Result<(), Diagnostic> {
    let source = lowerer.source_trees;
    crate::expressions::runtime_callables::lower_contracts(lowerer)?;
    for declaration in source
        .const_declarations
        .iter()
        .skip(cohort.const_declarations)
    {
        lowerer.typed_trees.begin_declaration_output();
        lowerer.lower_const_declaration(declaration)?;
    }
    for data_definition in source.data_definitions.iter().skip(cohort.data_definitions) {
        lowerer.typed_trees.begin_declaration_output();
        lowerer.lower_data_declaration(data_definition)?;
    }
    for alias in source.type_aliases.iter().skip(cohort.type_aliases) {
        lowerer.typed_trees.begin_declaration_output();
        lowerer.lower_type_alias_declaration(alias)?;
    }
    // A newly selected machine can publish for an already typed domain in a
    // sibling file. Its source dependency belongs to the original domain.
    for domain in source
        .domain_definitions
        .iter()
        .take(cohort.domain_definitions)
    {
        if !domain.content_projections.is_empty() {
            lowerer
                .typed_trees
                .extend_retained_domain_projections(domain.symbol, &domain.content_projections)
                .map_err(|reason| {
                    Diagnostic::error(reason)
                        .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
                })?;
        }
    }
    for domain_definition in source
        .domain_definitions
        .iter()
        .skip(cohort.domain_definitions)
    {
        lowerer.typed_trees.begin_declaration_output();
        let domain_definition = lowerer.with_type_reference_exposure(
            declaration_exposure(domain_definition.is_public),
            |lowerer| lower_domain_definition(lowerer, domain_definition),
        )?;
        lowerer
            .typed_trees
            .push_domain_definition(domain_definition);
    }
    crate::types::type_reference::domain_aliases::prepare_domain_applications(
        source,
        &mut lowerer.typed_trees,
        cohort.domain_definitions,
    )?;
    for proposition in source.propositions.iter().skip(cohort.propositions) {
        lowerer.typed_trees.begin_declaration_output();
        let proposition = lowerer.with_type_reference_exposure(
            declaration_exposure(proposition.is_public),
            |lowerer| lower_proposition_definition(lowerer, proposition),
        )?;
        lowerer.typed_trees.push_proposition(proposition);
    }
    for definition in source
        .mathematical_definitions
        .iter()
        .skip(cohort.mathematical_definitions)
    {
        lowerer.typed_trees.begin_declaration_output();
        let definition = lowerer.with_type_reference_exposure(
            declaration_exposure(definition.is_public),
            |lowerer| lower_mathematical_definition(lowerer, definition),
        )?;
        lowerer.typed_trees.push_mathematical_definition(definition);
    }
    // A dispatch subject can project through data with an implementation
    // parameter. Its field type is checked while lowering the machine body
    // and needs both the requirement and the selected conformance.
    for trait_definition in source.traits.iter().skip(cohort.traits) {
        lowerer.typed_trees.begin_declaration_output();
        lowerer.lower_trait_declaration(trait_definition)?;
    }
    for conformance in source.conformances.iter().skip(cohort.conformances) {
        lowerer.typed_trees.begin_declaration_output();
        crate::declarations::items::conformance::lower_conformance(lowerer, conformance)?;
    }
    if cohort.completed_machines.is_empty() || cohort.machines == 0 {
        for machine in source.machines.iter().skip(cohort.machines) {
            lowerer.typed_trees.begin_declaration_output();
            lowerer.lower_machine_declaration(machine)?;
        }
    } else {
        let completed_positions = source
            .machines
            .iter()
            .take(cohort.machines)
            .map(|machine| {
                cohort.completes(machine.symbol).then(|| {
                    lowerer
                        .typed_trees
                        .machine_position_by_symbol(machine.symbol)
                })
            })
            .collect::<Vec<_>>();
        for (ordinal, machine) in source.machines.iter().enumerate() {
            if ordinal < cohort.machines {
                if let Some(position) = completed_positions[ordinal] {
                    complete_retained_machine_body(lowerer, machine.symbol, position)?;
                }
                continue;
            }
            lowerer.typed_trees.begin_declaration_output();
            lowerer.lower_machine_declaration(machine)?;
        }
    }
    for measure in source.measures.iter().skip(cohort.measures) {
        lowerer.typed_trees.begin_declaration_output();
        let measure =
            crate::declarations::items::measure::lower_measure_definition(lowerer, measure)?;
        lowerer.typed_trees.push_measure(measure);
    }
    for wire_schema in source.wire_schemas.iter().skip(cohort.wire_schemas) {
        lowerer.typed_trees.begin_declaration_output();
        let wire_schema = lowerer.with_type_reference_exposure(
            declaration_exposure(wire_schema.is_public),
            |lowerer| crate::declarations::items::wire::lower_wire_schema(lowerer, wire_schema),
        )?;
        lowerer.typed_trees.push_wire_schema(wire_schema);
    }
    crate::expressions::runtime_callables::finish_requirement_types(&mut lowerer.typed_trees)?;
    lowerer.lower_const_initializer_evidence(cohort.const_declarations)?;
    crate::expressions::runtime_callables::finish_requirement_types(&mut lowerer.typed_trees)
}

fn complete_retained_machine_body(
    lowerer: &mut Lowerer<'_>,
    symbol: SymbolHandle,
    position: Option<usize>,
) -> Result<(), Diagnostic> {
    let lost_base = || {
        Diagnostic::error(
            "authored-body completion changed its retained declaration or implementation frontier",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch)
    };
    let ordinal = position.ok_or_else(lost_base)?;
    let mut declaration = lowerer
        .typed_trees
        .machines()
        .get(ordinal)
        .filter(|declaration| declaration.symbol == symbol)
        .ok_or_else(lost_base)?
        .clone();
    let implementation = lowerer.source_trees.machine(symbol).ok_or_else(lost_base)?;
    crate::declarations::items::machine::complete_machine_body(
        lowerer,
        implementation,
        &mut declaration,
    )?;
    lowerer.typed_trees.set_machine(ordinal, declaration);
    Ok(())
}

fn check_static_value_shadowing(
    source: &SymbolResolvedTrees,
    typed: &TypedTrees,
) -> Result<(), Diagnostic> {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::types::TypeReferenceNode;

    for overlap in &source.generic_binding_overlaps {
        let parameter = typed
            .data_type_parameter_by_symbol(overlap.parameter)
            .ok_or_else(|| {
                Diagnostic::error(
                    "a binding overlaps a generic parameter with no typed declaration",
                )
                .with_refusal_kind(TypingRefusalKind::StaticValueNameConflict)
                .with_source_span(overlap.binding)
            })?;
        let (TypeParameterKind::Const { type_reference }
        | TypeParameterKind::Value { type_reference }) = parameter.kind
        else {
            continue;
        };
        let bound = typed.type_reference_table.type_reference(type_reference);
        if matches!(bound, TypeReferenceNode::Generic { base_symbol, .. }
            if typed.symbols.universe_sort_for_symbol(*base_symbol).is_some())
        {
            continue;
        }
        let name = typed.symbols.name(overlap.parameter);
        return Err(Diagnostic::error(format!(
            "binding `{name}` conflicts with an existing name: a static value with this name is still visible"
        ))
        .with_refusal_kind(TypingRefusalKind::StaticValueNameConflict)
        .with_source_span(overlap.binding));
    }
    Ok(())
}

pub(crate) fn close_typed_cohort(
    lowerer: &mut Lowerer<'_>,
    cohort: &TypingCohort<'_>,
) -> Result<(), Diagnostic> {
    // Normalize trait progress premises inside cohort closure so both fresh
    // typing and seeded continuation publish them before machines inherit them.
    crate::lowerer::progress::normalize_trait_progress_premises(&mut lowerer.typed_trees)?;
    lower_service_applications(lowerer)?;
    check_static_value_shadowing(lowerer.source_trees, &lowerer.typed_trees)?;
    crate::types::type_reference::alias_uses::check_applications(
        &mut lowerer.typed_trees,
        cohort.typed_type_references,
    )?;
    crate::expressions::package_openings::open_cohort(
        lowerer.source_trees,
        &mut lowerer.typed_trees,
        cohort,
    )?;
    // Result and effect queries must see the signature of the evaluated callee,
    // including calls in declaration contracts and initializers.
    let mut callable_admission = crate::expressions::runtime_callables::bind_calls_in_cohort(
        &mut lowerer.typed_trees,
        cohort,
        cohort.typed_expressions,
        cohort.typed_type_references,
        true,
        None,
    )?;
    let bound_expressions = lowerer.typed_trees.expression_table.expression_count();
    let bound_types = lowerer
        .typed_trees
        .type_reference_table
        .type_reference_count();
    settle_satisfied_declarations_from(&mut lowerer.typed_trees, cohort.typed_machines)?;
    normalize_machine_progress_premises(&mut lowerer.typed_trees, cohort.typed_machines)?;
    let static_contexts_walked_program =
        crate::expressions::operand_owners::retain_cohort_static_argument_contexts(
            &mut lowerer.typed_trees,
            cohort,
        )
        .map_err(|reason| {
            Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::TypingStateDefect)
        })?;
    lowerer
        .typed_trees
        .instantiate_nominal_machine_parameter_contracts(cohort.typed_type_parameters)
        .map_err(|message| {
            Diagnostic::error(message.to_owned())
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
        })?;
    // Infer unannotated constants whose initializer type is already known
    // (calls, chained constants, typed operands, literals) before const
    // argument carriers, constructors and qualification casts read them.
    crate::declarations::constant_initializers::infer_unannotated_types_in_cohort(
        &mut lowerer.typed_trees,
        cohort,
        false,
        None,
    )?;
    // This pass builds its table at its first deferral, if it has one.
    crate::types::type_reference::normalize_const_argument_carriers_in_cohort(
        lowerer.source_trees,
        &mut lowerer.typed_trees,
        cohort,
        &mut None,
    )?;
    normalize_domain_constraints(
        lowerer.source_trees,
        &mut lowerer.typed_trees,
        cohort.typed_type_references,
    )?;
    // An applied header is indexed by its normalized arguments. Resolve the
    // domains on those arguments before retaining the header under that key.
    let applied_signatures_walk_program =
        crate::expressions::operand_owners::cohort_may_need_applied_callable_signatures(
            &lowerer.typed_trees,
            cohort,
        );
    if applied_signatures_walk_program {
        crate::declarations::applied_callable_signatures::prepare(&mut lowerer.typed_trees)
            .map_err(|message| {
                Diagnostic::error(message.to_owned())
                    .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
            })?;
    }
    crate::declarations::package_fields::validate_in_cohort(
        &lowerer.typed_trees,
        cohort.data_definitions,
    )?;
    crate::expressions::runtime_callables::validate_pending_token_shapes(
        lowerer.source_trees,
        &lowerer.typed_trees,
    )?;
    crate::declarations::constructor_applications::call_selection::reject_duplicate_result_overloads(
        &lowerer.typed_trees,
    )?;
    // One operand-owner table serves every pass below: built on the first
    // owner query and kept current by propagating newly attached expression,
    // type, statement, proof-fact and application edges through the shared
    // `TypedReferences` traversal.
    let mut owners = crate::expressions::operand_owners::CohortOperandOwners::deferred();
    crate::declarations::constructor_applications::prepare_in_cohort(
        lowerer.source_trees,
        &mut lowerer.typed_trees,
        cohort,
        &mut owners,
    )?;
    #[cfg(test)]
    owners.assert_covers_fresh(
        &lowerer.typed_trees,
        cohort,
        "after constructor_applications",
    );
    typed_trees::data_applications::prepare_from(
        &mut lowerer.typed_trees,
        cohort.typed_type_references,
    )
    .map_err(|reason| {
        Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::DataApplicationInvalid)
    })?;
    owners.sync_applications(&lowerer.typed_trees);
    #[cfg(test)]
    owners.assert_covers_fresh(&lowerer.typed_trees, cohort, "after data_applications");
    let cast_destinations = crate::expressions::construction_destinations::prepare_in_cohort(
        lowerer.source_trees,
        &mut lowerer.typed_trees,
        cohort,
        &mut owners,
        false,
    )?;
    #[cfg(test)]
    owners.assert_covers_fresh(
        &lowerer.typed_trees,
        cohort,
        "after construction_destinations (first)",
    );
    crate::expressions::qualification_casts::normalize_qualification_casts_in_cohort(
        lowerer.source_trees,
        &mut lowerer.typed_trees,
        cohort,
        &mut owners,
        &cast_destinations,
    )?;
    crate::types::type_reference::domain_constraints::refresh_indexed_domain_applications(
        &mut lowerer.typed_trees,
        cohort.typed_type_references,
    )?;
    #[cfg(test)]
    owners.assert_covers_fresh(&lowerer.typed_trees, cohort, "after qualification_casts");
    // Finish any remaining unannotated constants whose initializer type was
    // established by constructor or domain-cast preparation, and refuse any
    // constant whose initializer still has no determined type.
    crate::declarations::constant_initializers::infer_unannotated_types_in_cohort(
        &mut lowerer.typed_trees,
        cohort,
        true,
        Some(&mut owners),
    )?;
    #[cfg(test)]
    owners.assert_covers_fresh(&lowerer.typed_trees, cohort, "after constant_initializers");
    // A projected assignment can acquire its receiving type only after a
    // domain cast on its reference has settled. Keep the ordinary landing
    // pass here as well; already prepared constructors retain their identity.
    crate::expressions::construction_destinations::prepare_in_cohort(
        lowerer.source_trees,
        &mut lowerer.typed_trees,
        cohort,
        &mut owners,
        true,
    )?;
    #[cfg(test)]
    owners.assert_covers_fresh(
        &lowerer.typed_trees,
        cohort,
        "after construction_destinations (final)",
    );
    if !(cohort.generic_application_origins > 0
        && cohort.generic_application_origins
            == lowerer
                .source_trees
                .tables
                .types
                .generic_application_origins
                .len()
        && cohort.data_definitions == lowerer.source_trees.data_definitions.len())
    {
        validate_computed_arguments(lowerer.source_trees)?;
    }
    crate::expressions::equality_preparation::prepare_in_cohort(
        &mut lowerer.typed_trees,
        cohort,
        &mut owners,
    )?;
    #[cfg(test)]
    owners.assert_covers_fresh(&lowerer.typed_trees, cohort, "after equality_preparation");
    crate::declarations::items::provider_defaults::finalize_provider_default_calls_in_cohort(
        &mut lowerer.typed_trees,
        cohort,
    )?;
    // Bind calls and callable types the preparation passes created. A
    // program-wide pass above may have rewritten retained declarations, and
    // then binding walks the whole program as well.
    callable_admission.extend(crate::expressions::runtime_callables::bind_calls_in_cohort(
        &mut lowerer.typed_trees,
        cohort,
        bound_expressions,
        bound_types,
        !(static_contexts_walked_program || applied_signatures_walk_program),
        Some(&mut owners),
    )?);
    crate::expressions::runtime_callables::admit_types(&lowerer.typed_trees, &callable_admission)?;
    #[cfg(test)]
    owners.assert_covers_fresh(&lowerer.typed_trees, cohort, "after runtime_callables");
    crate::declarations::constructor_applications::retain_projection_types_in_cohort(
        &mut lowerer.typed_trees,
        cohort,
        &mut owners,
    )?;
    #[cfg(test)]
    owners.assert_covers_fresh(
        &lowerer.typed_trees,
        cohort,
        "after retain_projection_types",
    );
    crate::types::type_reference::direct::check_fixed_array_extent_carriers(
        &lowerer.typed_trees,
        cohort.typed_type_references,
    )?;
    // Constructor and cast preparation may finish a callee's retained type.
    // Bind those values before attributing any still-unserved call request.
    // A named implementation whose trait takes a static record argument has
    // its application identity only once the record arguments are typed.
    // Prepare its applied signatures before its calls are closed.
    lowerer
        .typed_trees
        .prepare_static_record_implementation_signatures(None)
        .map_err(|message| {
            Diagnostic::error(message.to_owned())
                .with_refusal_kind(TypingRefusalKind::TypingStateDefect)
        })?;
    crate::types::typing_queries::defer_unbound_calls_in_cohort(
        &mut lowerer.typed_trees,
        cohort,
        &mut owners,
    )?;
    crate::expressions::package_escapes::check_cohort(
        lowerer.source_trees,
        &lowerer.typed_trees,
        cohort,
    )?;
    crate::types::undeclared_type_names::defer_undeclared_type_names_in_cohort(
        lowerer.source_trees,
        &mut lowerer.typed_trees,
        cohort,
    );
    progress::settle_machine_ranking_defaults(&mut lowerer.typed_trees, cohort);
    Ok(())
}

/// Resolve the effect telescope after all its possible owner declarations
/// have been typed. Its numeric effect rows retain their source coordinates.
fn lower_service_applications(lowerer: &mut Lowerer<'_>) -> Result<(), Diagnostic> {
    use crate::source_state::trait_definition::TraitApplicationArguments;
    let source = lowerer.source_trees;
    let mut table = std::mem::take(&mut lowerer.typed_trees.service_reaches);
    source
        .service_reaches
        .try_extend_arguments(&mut table, |row, application| {
            let reference = &application.arguments;
            let arguments = if reference.arguments.is_empty() {
                Vec::new()
            } else {
                lowerer.with_source_owner(application.lexical_owner, |lowerer| {
                    source
                        .child_type_references(reference.arguments)
                        .iter()
                        .map(|argument| {
                            crate::types::type_reference::lower_type_reference_into_table(
                                lowerer, argument,
                            )
                        })
                        .collect::<Result<Vec<_>, Diagnostic>>()
                })?
            };
            let lifetimes = name::lower_names(&reference.lifetime_arguments);
            let typed = &lowerer.typed_trees;
            let declaration = typed
                .trait_definition_by_symbol(row.symbol)
                .filter(|declaration| declaration.is_boundary)
                .ok_or_else(|| {
                    Diagnostic::error("an applied effect lost its typed boundary declaration")
                        .with_refusal_kind(TypingRefusalKind::BoundaryServiceInvalid)
                })?;
            let environment = typed
                .checked_service_scope(
                    declaration,
                    TraitApplicationArguments {
                        lexical_owner: application.lexical_owner,
                        enclosing_data_applications: &[],
                        arguments: &arguments,
                        lifetimes: &lifetimes,
                    },
                )
                .map_err(|reason| {
                    Diagnostic::error(format!("boundary service `{}`: {reason}", row.name))
                        .with_refusal_kind(TypingRefusalKind::BoundaryServiceInvalid)
                        .with_source_span(reference.name.source_span())
                })?
                .environment();
            environment
                .retain(&mut lowerer.typed_trees)
                .map_err(|reason| {
                    Diagnostic::error(reason)
                        .with_refusal_kind(TypingRefusalKind::BoundaryServiceInvalid)
                })
        })?;
    lowerer.typed_trees.service_reaches = table;
    let typed = &mut lowerer.typed_trees;
    typed.settle_applied_service_lineage().map_err(|reason| {
        Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::BoundaryServiceInvalid)
    })?;
    typed.check_refined_service_ceilings().map_err(|reason| {
        Diagnostic::error(reason).with_refusal_kind(TypingRefusalKind::BoundaryServiceInvalid)
    })?;
    for declaration in typed.traits() {
        if !declaration.is_boundary {
            continue;
        }
        // Build compilation sees Product files imported by `build.omg` before
        // `build.omg` has run to register Product dependencies such as `{system}`.
        // Defer boundary traits whose parent is not yet resolved in Build scope;
        // Build uses are still refused in stage 05, and Product compilation
        // checks every boundary trait eagerly once its dependencies are loaded.
        let in_build_scope = typed
            .symbols
            .symbol_provenance_source_span(declaration.symbol)
            .and_then(|span| typed.symbols.source_file(span))
            .is_some_and(|file| file.dependency_scope == source_provenance::DependencyScope::Build);
        if in_build_scope
            && typed.trait_requirements(declaration).iter().any(|parent| {
                !parent.symbol.is_valid()
                    || typed.trait_definition_by_symbol(parent.symbol).is_none()
            })
        {
            continue;
        }
        if let Err(reason) = typed.check_boundary_trait_inherited_contracts(declaration) {
            let mut diagnostic = Diagnostic::error(reason)
                .with_refusal_kind(TypingRefusalKind::BoundaryServiceInvalid);
            if let Some(span) = typed
                .symbols
                .symbol_provenance_source_span(declaration.symbol)
            {
                diagnostic = diagnostic.with_source_span(span);
            }
            return Err(diagnostic);
        }
        if let Err(reason) = typed.check_boundary_retained_custody(declaration) {
            let mut diagnostic = Diagnostic::error(reason)
                .with_refusal_kind(TypingRefusalKind::BoundaryServiceInvalid);
            if let Some(span) = typed
                .symbols
                .symbol_provenance_source_span(declaration.symbol)
            {
                diagnostic = diagnostic.with_source_span(span);
            }
            return Err(diagnostic);
        }
    }
    Ok(())
}

fn lower_authored_service_reach_row(
    row: &crate::source_resolved::signature::AuthoredServiceReachRow,
) -> crate::source_state::signature::AuthoredServiceReachRow {
    crate::source_state::signature::AuthoredServiceReachRow {
        owner: row.owner,
        keyword_source_spans: row.keyword_source_spans.clone(),
        targets: row
            .targets
            .iter()
            .map(|target| ReachTarget {
                service: crate::source_state::signature::ReachSubject::Service(target.service),
                source_span: target.source_span,
            })
            .collect(),
        installation_bound: row.installation_bound,
    }
}

pub(crate) fn append_authored_service_reach_rows(
    target: &mut TypedTrees,
    source: &SymbolResolvedTrees,
    retained: &source_symbol_table::owner_rows::OwnerSortedRows<
        crate::source_resolved::signature::AuthoredServiceReachRow,
    >,
) {
    target.authored_service_reach_rows.extend(
        source
            .authored_service_reach_rows
            .iter()
            .filter(|row| retained.owned_by(row.owner).next().is_none())
            .map(lower_authored_service_reach_row),
    );
}

pub(crate) fn lower_evidence_forwarding(
    forwarding: &crate::source_resolved::statement::EvidenceForwarding,
    proof_output_calls: &[crate::source_state::ProofOutputCall],
) -> crate::source_state::EvidenceForwarding {
    let erased_before = proof_output_calls
        .iter()
        .filter(|package| {
            package.machine_symbol == forwarding.machine_symbol
                && package.state_symbol == forwarding.state_symbol
                && package.source_statement_index < forwarding.statement_index
        })
        .count();
    crate::source_state::EvidenceForwarding {
        machine_symbol: forwarding.machine_symbol,
        state_symbol: forwarding.state_symbol,
        statement_index: forwarding.statement_index.saturating_sub(erased_before),
        source_statement_index: forwarding.statement_index,
        target: crate::lowerer::name::lower_name(&forwarding.target),
        source: crate::lowerer::name::lower_name(&forwarding.source),
        source_conformance: forwarding.source_conformance,
    }
}

pub(crate) fn exact_top_level_data_symbol(
    source: &SymbolResolvedTrees,
    definition: &crate::source_resolved::data::DataDefinition,
) -> bool {
    definition.symbol.is_valid()
        && source.symbols.get(definition.symbol).kind == symbols::SymbolKind::Data
        && source.symbols.get(definition.symbol).parent == source.symbols.root()
        && source.symbols.name(definition.symbol) == definition.name.as_str()
}

pub(crate) fn exact_field_symbol(
    source: &SymbolResolvedTrees,
    owner: symbols::SymbolHandle,
    field: &crate::source_resolved::data::DataField,
) -> bool {
    field.symbol.is_valid()
        && source.symbols.get(field.symbol).kind == symbols::SymbolKind::Field
        && source.symbols.get(field.symbol).parent == owner
        && source.symbols.name(field.symbol) == field.name.as_str()
}

pub(crate) fn declaration_exposure(
    is_public: bool,
) -> crate::declaration_selection::AuthoredDeclarationSelectionExposure {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure;

    if is_public {
        AuthoredDeclarationSelectionExposure::PublicInterface
    } else {
        AuthoredDeclarationSelectionExposure::PrivateImplementation
    }
}

pub(crate) struct Lowerer<'source> {
    pub(crate) typed_trees: TypedTrees,
    pub(crate) source_trees: &'source SymbolResolvedTrees,
    pub(crate) generic_origins: crate::types::type_reference::generic_origins::GenericOriginIndex,
    pub(crate) source_owner: SymbolHandle,
    pub(crate) type_reference_exposure:
        Option<crate::declaration_selection::AuthoredDeclarationSelectionExposure>,
    /// Set while the contracts of a machine or one of its states are lowered.
    /// Preparation types a suffixed policy operator in those contracts against
    /// the machine's parameters; no other proof fact has that owner, so every
    /// other fact still rejects the suffix.
    pub(crate) admits_contract_policy_operators: bool,
    /// The enclosing state’s published parameter and local types.
    pub(crate) local_types: crate::expressions::statement::LocalTypes,
    /// Blocks an expression lowering produced whose statements the enclosing
    /// statement's lowering still owes (`statement::complete_blocks`).
    pub(crate) pending_blocks: Vec<PendingBlock>,
    /// The match captures visible to the block statements being lowered.
    pub(crate) block_captures: Vec<BlockCapture>,
    /// Payload field symbols selected by a case-headed `let` pattern marker,
    /// consumed in order by the binding locals immediately following it.
    pub(crate) pending_case_pattern_fields:
        std::collections::VecDeque<(SymbolHandle, crate::source_resolved::name::DiagnosticName)>,
}

/// A resolved match capture and the typed capture lowering gave it.
pub(crate) type BlockCapture = (
    arena::Handle<crate::source_resolved::expression::MatchSubjectCapture>,
    arena::Handle<crate::source_state::expression::CompletedValueCapture>,
);

/// A typed block value whose statements are typed after the statement that
/// holds it, in the enclosing body's local scope. Expression lowering has no
/// statement context, so it records the block here with the match captures
/// its statements read.
pub(crate) struct PendingBlock {
    pub(crate) block: crate::source_state::expression::ExpressionHandle,
    pub(crate) statements: arena::HandleSpan<crate::source_resolved::statement::StatementNode>,
    pub(crate) captures: Vec<BlockCapture>,
}

impl Lowerer<'_> {
    fn lower_const_declaration(
        &mut self,
        declaration: &crate::source_resolved::constant::ConstDeclaration,
    ) -> Result<(), Diagnostic> {
        let declared_type = match &declaration.declared_type {
            Some(declared_type) => self.with_type_reference_exposure(
                declaration_exposure(declaration.is_public),
                |lowerer| lower_type_reference_into_table(lowerer, declared_type),
            )?,
            None => crate::source_state::types::TypeReferenceHandle::invalid(),
        };
        self.typed_trees
            .push_const_declaration(crate::source_state::constant::ConstDeclaration {
                symbol: declaration.symbol,
                is_public: declaration.is_public,
                declared_type,
                initializer_source_span: declaration.initializer_source_span,
                pending_target_observation: declaration.pending_target_observation,
                evaluated_value: declaration.evaluated_value.clone(),
                authored_initializer: crate::source_state::expression::ExpressionHandle::invalid(),
                materialized_initializer:
                    crate::source_state::expression::ExpressionHandle::invalid(),
                evaluation_entry: Default::default(),
                evaluation_expression: Default::default(),
                evaluated_record_conformance: symbols::SymbolHandle::invalid(),
            });
        Ok(())
    }

    fn lower_data_declaration(
        &mut self,
        data_definition: &crate::source_resolved::data::DataDefinition,
    ) -> Result<(), Diagnostic> {
        let data_definition = self.with_type_reference_exposure(
            declaration_exposure(data_definition.is_public),
            |lowerer| lower_data_definition(lowerer, data_definition),
        )?;
        self.typed_trees.push_data_definition(data_definition);
        Ok(())
    }

    fn lower_type_alias_declaration(
        &mut self,
        alias: &crate::source_resolved::type_aliases::TypeAliasDefinition,
    ) -> Result<(), Diagnostic> {
        let alias = self.with_source_owner(alias.symbol, |lowerer| {
            lowerer.with_type_reference_exposure(declaration_exposure(alias.is_public), |lowerer| {
                lower_type_alias_definition(lowerer, alias)
            })
        })?;
        self.typed_trees.push_type_alias_definition(alias);
        Ok(())
    }

    fn lower_machine_declaration(
        &mut self,
        machine: &crate::source_resolved::machine::Machine,
    ) -> Result<(), Diagnostic> {
        self.with_type_reference_exposure(Some(machine.interface_exposure), |lowerer| {
            lower_machine(lowerer, machine)
        })
    }

    fn lower_trait_declaration(
        &mut self,
        trait_definition: &crate::source_resolved::trait_definition::TraitDefinition,
    ) -> Result<(), Diagnostic> {
        let trait_definition = self.with_type_reference_exposure(
            declaration_exposure(trait_definition.is_public),
            |lowerer| lower_trait_definition(lowerer, trait_definition),
        )?;
        self.typed_trees.push_trait_definition(trait_definition);
        Ok(())
    }

    fn lower_const_initializer_evidence(&mut self, frontier: usize) -> Result<(), Diagnostic> {
        let mut initializers = Vec::new();
        for ordinal in frontier..self.source_trees.const_declarations.len() {
            self.typed_trees.begin_declaration_output();
            let declaration = &self.source_trees.const_declarations[ordinal];
            let (symbol, original, materialized) = (
                declaration.symbol,
                declaration.authored_initializer,
                declaration.initializer,
            );
            let root_consts = self.typed_trees.roots.const_declarations;
            let handle = (ordinal < root_consts.len())
                .then(|| root_consts.handle_at(ordinal as u32))
                .filter(|handle| {
                    self.typed_trees
                        .tables
                        .const_declarations
                        .get(*handle)
                        .symbol
                        == symbol
                })
                .or_else(|| {
                    self.typed_trees.tables.const_declarations.iter().find_map(
                        |(handle, declaration)| (declaration.symbol == symbol).then_some(handle),
                    )
                })
                .ok_or_else(|| {
                    Diagnostic::error("constant fold lost its exact typed declaration")
                        .with_refusal_kind(TypingRefusalKind::ConstantInitializerInvalid)
                })?;
            if !resolved_expressions(self.source_trees).expression_is_valid(materialized) {
                return Err(
                    Diagnostic::error("constant lost its materialized initializer")
                        .with_refusal_kind(TypingRefusalKind::ConstantInitializerInvalid),
                );
            }
            let materialized_initializer = lower_expression_handle(self, materialized)?;
            self.typed_trees
                .tables
                .const_declarations
                .get_mut(handle)
                .materialized_initializer = materialized_initializer;
            if !original.is_valid() {
                continue;
            }
            let authored_initializer = lower_expression_handle(self, original)?;
            let mut declaration = self.typed_trees.tables.const_declarations.get_mut(handle);
            declaration.authored_initializer = authored_initializer;
            initializers.push(handle);
        }
        // A constant can name a record declared later in the same cohort.
        for handle in initializers {
            crate::declarations::constant_initializers::retain_entry(
                &mut self.typed_trees,
                handle,
            )?;
        }
        Ok(())
    }

    pub(crate) fn with_source_owner<T>(
        &mut self,
        owner: SymbolHandle,
        operation: impl FnOnce(&mut Self) -> Result<T, Diagnostic>,
    ) -> Result<T, Diagnostic> {
        let previous = std::mem::replace(&mut self.source_owner, owner);
        let result = operation(self);
        self.source_owner = previous;
        result
    }

    pub(crate) fn with_type_reference_exposure<T>(
        &mut self,
        exposure: impl Into<Option<crate::declaration_selection::AuthoredDeclarationSelectionExposure>>,
        operation: impl FnOnce(&mut Self) -> Result<T, Diagnostic>,
    ) -> Result<T, Diagnostic> {
        let previous = std::mem::replace(&mut self.type_reference_exposure, exposure.into());
        let result = operation(self);
        self.type_reference_exposure = previous;
        result
    }

    /// Proof expressions keep the same selected arithmetic policy as code.
    /// Totality is checked later, before their condition supplies any facts.
    pub(crate) fn admitting_contract_policy_operators<T>(
        &mut self,
        operation: impl FnOnce(&mut Self) -> Result<T, Diagnostic>,
    ) -> Result<T, Diagnostic> {
        let previous = std::mem::replace(&mut self.admits_contract_policy_operators, true);
        let result = operation(self);
        self.admits_contract_policy_operators = previous;
        result
    }

    pub(crate) fn finish(mut self, cohort: &TypingCohort<'_>) -> Result<TypedTrees, Diagnostic> {
        self.typed_trees =
            rebuild_fresh_typed_trees(std::mem::take(&mut self.typed_trees), self.source_trees);
        close_typed_cohort(&mut self, cohort)?;
        Ok(self.typed_trees)
    }
}

fn rebuild_fresh_typed_trees(typed: TypedTrees, source: &SymbolResolvedTrees) -> TypedTrees {
    let TypedTrees {
        package_openings,
        package_projections,
        identity: _,
        build_invocation_entry: _,
        excluded_authored_selection_occurrences,
        roots,
        tables,
        symbols,
        service_reaches,
        service_reach_rows,
        authored_service_reach_rows,
        semantic_domains,
        applied_domain_applications,
        applied_data_cleanup_selections: _,
        opaque_representation_selections: _,
        external_bindings,
        plan_laid_layouts: _,
        plan_laid_target_layouts: _,
        plan_laid_schema_fields: _,
        plan_laid_schema_cases: _,
        plan_laid_retired_identities: _,
        access_view_plans: _,
        access_lifecycle_plans: _,
        access_policy_invocations: _,
        access_borrow_factories,
        machine_specializations: _,
        captured_machine_applications: _,
        captured_machine_states: _,
        trait_implementation_applications: _,
        data_implementation_applications: _,
        deferred_refusals,
        evidence_forwardings: _,
        proof_output_calls,
        callable_identities: _,
        ranking_expression_custody,
        pending_const_range_endpoints: _,
        constant_recipes: _,
        constant_expression_contexts: _,
        constant_recipe_closure: _,
        type_identities,
    } = typed;
    let mut trees = TypedTrees::with_roots(roots, tables, symbols);
    trees.type_identities = type_identities;
    trees.package_openings = package_openings;
    trees.package_projections = package_projections;
    // A request recorded on a declaration stays recorded while the program
    // is extended: its declaration is still unserved, and recording again
    // adds nothing.
    trees.deferred_refusals = deferred_refusals;
    trees.access_borrow_factories = access_borrow_factories;
    trees.excluded_authored_selection_occurrences = excluded_authored_selection_occurrences;
    trees.service_reaches = service_reaches;
    trees.service_reach_rows = service_reach_rows;
    trees.authored_service_reach_rows = authored_service_reach_rows;
    trees.semantic_domains = semantic_domains;
    trees.applied_domain_applications = applied_domain_applications;
    trees.external_bindings = external_bindings;
    trees.evidence_forwardings = source
        .evidence_forwardings
        .iter()
        .map(|forwarding| lower_evidence_forwarding(forwarding, &proof_output_calls))
        .collect();
    trees.proof_output_calls = proof_output_calls;
    trees.ranking_expression_custody = ranking_expression_custody;
    trees
}

#[cfg(test)]
mod owned_lowering_tests {
    use super::*;

    #[test]
    fn owned_lowering_retains_authored_call_selections_and_matches_borrowed_lowering() {
        let source = "machine helper(value: i32) -> i32 { value }\n\
                      machine entry(value: i32) -> i32 { helper(value) }";
        let mut sources = crate::source_inputs::SourceMap::default();
        let id = sources.add("app.omg".into(), source.to_owned()).source_id;
        let tokens = crate::frontend_fixture::Lexer::new(source)
            .tokenize()
            .unwrap();
        let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
        let mut request = crate::resolution::ResolutionRequest::new(syntax);
        request.sources = Some(std::sync::Arc::new(sources));
        let resolved = crate::resolution::test_support::resolve_complete(request).unwrap();
        assert!(
            !resolved.authored_declaration_selections().is_empty(),
            "test fixture must exercise authored call selection custody"
        );
        let borrowed = lower_symbol_resolved_trees(&resolved).unwrap();
        let owned = lower_symbol_resolved_trees_owned(resolved).unwrap();
        assert_eq!(owned, borrowed);
    }
}
