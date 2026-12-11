//! Declaration, signature, contract, proof-fact, and proposition reference walks.

use super::*;

#[derive(Clone, Copy)]
pub(super) enum DeclarationUnit {
    TypeAlias(usize),
    Data(usize),
    Trait(usize),
    Conformance(usize),
    Proposition(usize),
    Mathematical(usize),
    Measure(usize),
    Const(usize),
    Operator(usize),
    MachineTokenBinding(usize),
    DomainOperator(usize, usize),
    Domain(usize),
    AppliedDomainApplication(usize),
    WireSchema(usize),
    Machine(usize),
}

pub(super) fn collect_computation_declaration_units(
    program: &TypedTrees,
) -> Vec<(SymbolHandle, DeclarationUnit)> {
    let domain_op_count: usize = program
        .domain_definitions()
        .iter()
        .map(|domain| program.domain_operators(domain).len())
        .sum();
    let capacity = program.type_aliases().len()
        + program.data_definitions().len()
        + program.traits().len()
        + program.conformances().len()
        + program.propositions().len()
        + program.mathematical_definitions().len()
        + program.measures().len()
        + program.const_declarations().len()
        + program.operators().len()
        + program.machine_token_bindings().len()
        + domain_op_count
        + program.domain_definitions().len()
        + program.applied_domain_applications.iter().len()
        + program.wire_schemas().len()
        + program.machines().len();
    let mut entries = Vec::with_capacity(capacity);
    for (i, alias) in program.type_aliases().iter().enumerate() {
        entries.push((alias.symbol, DeclarationUnit::TypeAlias(i)));
    }
    for (i, data) in program.data_definitions().iter().enumerate() {
        entries.push((data.symbol, DeclarationUnit::Data(i)));
    }
    for (i, definition) in program.traits().iter().enumerate() {
        entries.push((definition.symbol, DeclarationUnit::Trait(i)));
    }
    for (i, conformance) in program.conformances().iter().enumerate() {
        entries.push((conformance.symbol, DeclarationUnit::Conformance(i)));
    }
    for (i, proposition) in program.propositions().iter().enumerate() {
        entries.push((proposition.symbol, DeclarationUnit::Proposition(i)));
    }
    for (i, definition) in program.mathematical_definitions().iter().enumerate() {
        entries.push((definition.symbol, DeclarationUnit::Mathematical(i)));
    }
    for (i, measure) in program.measures().iter().enumerate() {
        entries.push((measure.symbol, DeclarationUnit::Measure(i)));
    }
    for (i, declaration) in program.const_declarations().iter().enumerate() {
        entries.push((declaration.symbol, DeclarationUnit::Const(i)));
    }
    for (i, operator) in program.operators().iter().enumerate() {
        entries.push((operator.symbol, DeclarationUnit::Operator(i)));
    }
    for (i, operator) in program.machine_token_bindings().iter().enumerate() {
        entries.push((operator.symbol, DeclarationUnit::MachineTokenBinding(i)));
    }
    for (domain_idx, domain) in program.domain_definitions().iter().enumerate() {
        for (op_idx, operator) in program.domain_operators(domain).iter().enumerate() {
            entries.push((
                operator.symbol,
                DeclarationUnit::DomainOperator(domain_idx, op_idx),
            ));
        }
        entries.push((domain.symbol, DeclarationUnit::Domain(domain_idx)));
    }
    for (i, application) in program.applied_domain_applications.iter().enumerate() {
        entries.push((
            application.declaration,
            DeclarationUnit::AppliedDomainApplication(i),
        ));
    }
    for (i, schema) in program.wire_schemas().iter().enumerate() {
        entries.push((schema.symbol, DeclarationUnit::WireSchema(i)));
    }
    for (i, machine) in program.machines().iter().enumerate() {
        entries.push((machine.symbol, DeclarationUnit::Machine(i)));
    }
    entries
}

pub(super) fn visit_declaration_unit(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    sidecars: &MachineSidecarIndex,
    unit: DeclarationUnit,
) {
    match unit {
        DeclarationUnit::TypeAlias(i) => {
            visit_alias(program, retained, &program.type_aliases()[i]);
        }
        DeclarationUnit::Data(i) => {
            visit_data(
                program,
                retained,
                &program.data_definitions()[i],
                Some(sidecars),
            );
        }
        DeclarationUnit::Trait(i) => {
            visit_trait(program, retained, &program.traits()[i], Some(sidecars));
        }
        DeclarationUnit::Conformance(i) => {
            let conformance = &program.conformances()[i];
            visit_declaration_dependencies(program, retained, conformance.symbol, Some(sidecars));
            visit_symbol(retained, conformance.symbol);
            visit_conformance_header(program, retained, conformance);
            for row in &conformance.rows {
                visit_symbol(retained, row.declaring_trait);
                visit_symbol(retained, row.requirement);
                visit_symbol(retained, row.realization_machine);
                visit_symbol(retained, row.realization_state);
            }
        }
        DeclarationUnit::Proposition(i) => {
            let proposition = &program.propositions()[i];
            visit_declaration_dependencies(program, retained, proposition.symbol, Some(sidecars));
            visit_symbol(retained, proposition.symbol);
            for binder in program.proposition_binders(proposition) {
                visit_symbol(retained, binder.symbol);
                if let crate::source_state::proposition::PropositionBinderKind::Const {
                    type_reference,
                } = binder.kind
                {
                    visit_type_reference(program, retained, type_reference);
                }
            }
            for parameter in program.proposition_parameters(proposition) {
                visit_type_reference(program, retained, parameter.type_reference);
            }
        }
        DeclarationUnit::Mathematical(i) => {
            let definition = &program.mathematical_definitions()[i];
            visit_declaration_dependencies(program, retained, definition.symbol, Some(sidecars));
            if let Some(application) = &definition.application {
                visit_symbol(retained, application.template);
                for &argument in &application.arguments {
                    visit_type_reference(program, retained, argument);
                }
            }
            visit_type_parameters(program, retained, definition.binders);
            for parameter in program.mathematical_parameters(definition.parameters) {
                visit_mathematical_type(program, retained, parameter.ty);
            }
            visit_mathematical_type(program, retained, definition.result);
            match definition.body {
                crate::source_state::mathematical::MathematicalBody::Definition(expression) => {
                    visit_expression(program, retained, expression);
                }
                crate::source_state::mathematical::MathematicalBody::DependentArrow {
                    binders,
                    body,
                } => {
                    for binder in program.mathematical_parameters(binders) {
                        visit_mathematical_type(program, retained, binder.ty);
                    }
                    visit_expression(program, retained, body);
                }
                crate::source_state::mathematical::MathematicalBody::Assumption => {}
            }
        }
        DeclarationUnit::Measure(i) => {
            let measure = &program.measures()[i];
            visit_declaration_dependencies(program, retained, measure.symbol, Some(sidecars));
            visit_symbol(retained, measure.symbol);
            if let Some(parameter) = &measure.parameter {
                visit_type_reference(program, retained, parameter.type_reference);
            }
            visit_type_reference(program, retained, measure.return_type);
            for expression in program.expression_table.expression_handles(measure.body) {
                visit_expression(program, retained, *expression);
            }
        }
        DeclarationUnit::Const(i) => {
            visit_const(
                program,
                retained,
                &program.const_declarations()[i],
                Some(sidecars),
            );
        }
        DeclarationUnit::Operator(i) => {
            visit_operator_declaration(program, retained, &program.operators()[i], sidecars);
        }
        DeclarationUnit::MachineTokenBinding(i) => {
            visit_operator_declaration(
                program,
                retained,
                &program.machine_token_bindings()[i],
                sidecars,
            );
        }
        DeclarationUnit::DomainOperator(domain_idx, op_idx) => {
            let domain = &program.domain_definitions()[domain_idx];
            visit_operator_declaration(
                program,
                retained,
                &program.domain_operators(domain)[op_idx],
                sidecars,
            );
        }
        DeclarationUnit::Domain(i) => {
            let domain = &program.domain_definitions()[i];
            visit_declaration_dependencies(program, retained, domain.symbol, Some(sidecars));
            visit_symbol(retained, domain.symbol);
            visit_type_parameters(program, retained, domain.type_parameters);
            if let Some(selection) = &domain.cleanup_selection {
                visit_cleanup_selection(program, retained, selection);
            }
            visit_type_reference(program, retained, domain.target_type);
            for argument in &domain.index_arguments {
                visit_type_reference(program, retained, *argument);
            }
            visit_proof_facts(program, retained, domain.facts);
            if let crate::source_state::domain::DomainIssuance::Only(routes) = domain.issuance() {
                visit_domain_establishment_routes(retained, routes);
            }
            retained.extend(domain.content_projections.iter().copied());
            if let Some(policy) = &domain.access_policy {
                visit_static_argument(program, retained, &policy.selection);
            }
        }
        DeclarationUnit::AppliedDomainApplication(i) => {
            if retained.inferred_type_references()
                && let Some(application) = program.applied_domain_applications.get(i)
            {
                visit_applied_domain_application(program, retained, application);
            }
        }
        DeclarationUnit::WireSchema(i) => {
            let schema = &program.wire_schemas()[i];
            visit_declaration_dependencies(program, retained, schema.symbol, Some(sidecars));
            visit_symbol(retained, schema.symbol);
            for member in program.tables.wire_members.span_or_empty(schema.members) {
                if let crate::source_state::wire::WireMember::Field(field) = member {
                    visit_type_reference(program, retained, field.type_reference);
                }
            }
        }
        DeclarationUnit::Machine(i) => {
            visit_machine_with_sidecars(program, retained, &program.machines()[i], Some(sidecars));
        }
    }
}

fn visit_operator_declaration(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    operator: &crate::source_state::operator::OperatorDefinition,
    sidecars: &MachineSidecarIndex,
) {
    visit_declaration_dependencies(program, retained, operator.symbol, Some(sidecars));
    visit_symbol(retained, operator.symbol);
    visit_type_parameters(program, retained, operator.type_parameters);
    for parameter in program
        .tables
        .state_parameters
        .span_or_empty(operator.parameters)
    {
        visit_type_reference(program, retained, parameter.type_reference);
    }
    visit_type_reference(program, retained, operator.return_type);
    for contract in program
        .tables
        .signature_contracts
        .span_or_empty(operator.contracts)
    {
        visit_contract(program, retained, contract);
    }
}

pub fn visit_declarations(program: &TypedTrees, retained: &mut impl TypedReferences) {
    visit_declarations_with_sidecars(program, retained, &MachineSidecarIndex::default());
}

pub(super) fn visit_declarations_with_sidecars(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    sidecars: &MachineSidecarIndex,
) {
    for alias in program.type_aliases() {
        if !retained.declaration(alias.symbol) {
            continue;
        }
        visit_alias(program, retained, alias);
    }

    for data in program.data_definitions() {
        if !retained.declaration(data.symbol) {
            continue;
        }
        visit_data(program, retained, data, Some(sidecars));
    }

    for definition in program.traits() {
        if !retained.declaration(definition.symbol) {
            continue;
        }
        visit_trait(program, retained, definition, Some(sidecars));
    }

    for conformance in program.conformances() {
        if !retained.declaration(conformance.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, conformance.symbol, Some(sidecars));
        visit_symbol(retained, conformance.symbol);
        visit_conformance_header(program, retained, conformance);
        for row in &conformance.rows {
            visit_symbol(retained, row.declaring_trait);
            visit_symbol(retained, row.requirement);
            visit_symbol(retained, row.realization_machine);
            visit_symbol(retained, row.realization_state);
        }
    }

    for proposition in program.propositions() {
        if !retained.declaration(proposition.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, proposition.symbol, Some(sidecars));
        visit_symbol(retained, proposition.symbol);
        for binder in program.proposition_binders(proposition) {
            visit_symbol(retained, binder.symbol);
            if let crate::source_state::proposition::PropositionBinderKind::Const {
                type_reference,
            } = binder.kind
            {
                visit_type_reference(program, retained, type_reference);
            }
        }
        for parameter in program.proposition_parameters(proposition) {
            visit_type_reference(program, retained, parameter.type_reference);
        }
    }

    for definition in program.mathematical_definitions() {
        if !retained.declaration(definition.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, definition.symbol, Some(sidecars));
        if let Some(application) = &definition.application {
            visit_symbol(retained, application.template);
            for &argument in &application.arguments {
                visit_type_reference(program, retained, argument);
            }
        }
        visit_type_parameters(program, retained, definition.binders);
        for parameter in program.mathematical_parameters(definition.parameters) {
            visit_mathematical_type(program, retained, parameter.ty);
        }
        visit_mathematical_type(program, retained, definition.result);
        match definition.body {
            crate::source_state::mathematical::MathematicalBody::Definition(expression) => {
                visit_expression(program, retained, expression);
            }
            crate::source_state::mathematical::MathematicalBody::DependentArrow {
                binders,
                body,
            } => {
                for binder in program.mathematical_parameters(binders) {
                    visit_mathematical_type(program, retained, binder.ty);
                }
                visit_expression(program, retained, body);
            }
            crate::source_state::mathematical::MathematicalBody::Assumption => {}
        }
    }

    for measure in program.measures() {
        if !retained.declaration(measure.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, measure.symbol, Some(sidecars));
        visit_symbol(retained, measure.symbol);
        if let Some(parameter) = &measure.parameter {
            visit_type_reference(program, retained, parameter.type_reference);
        }
        visit_type_reference(program, retained, measure.return_type);
        for expression in program.expression_table.expression_handles(measure.body) {
            visit_expression(program, retained, *expression);
        }
    }

    for declaration in program.const_declarations() {
        if !retained.declaration(declaration.symbol) {
            continue;
        }
        visit_const(program, retained, declaration, Some(sidecars));
    }

    for operator in program
        .operators()
        .iter()
        .chain(program.machine_token_bindings())
        .chain(
            program
                .domain_definitions()
                .iter()
                .flat_map(|domain| program.domain_operators(domain)),
        )
    {
        if !retained.declaration(operator.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, operator.symbol, Some(sidecars));
        visit_symbol(retained, operator.symbol);
        visit_type_parameters(program, retained, operator.type_parameters);
        for parameter in program
            .tables
            .state_parameters
            .span_or_empty(operator.parameters)
        {
            visit_type_reference(program, retained, parameter.type_reference);
        }
        visit_type_reference(program, retained, operator.return_type);
        for contract in program
            .tables
            .signature_contracts
            .span_or_empty(operator.contracts)
        {
            visit_contract(program, retained, contract);
        }
    }

    for domain in program.domain_definitions() {
        if !retained.declaration(domain.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, domain.symbol, Some(sidecars));
        visit_symbol(retained, domain.symbol);
        visit_type_parameters(program, retained, domain.type_parameters);
        if let Some(selection) = &domain.cleanup_selection {
            visit_cleanup_selection(program, retained, selection);
        }
        visit_type_reference(program, retained, domain.target_type);
        for argument in &domain.index_arguments {
            visit_type_reference(program, retained, *argument);
        }
        visit_proof_facts(program, retained, domain.facts);
        if let crate::source_state::domain::DomainIssuance::Only(routes) = domain.issuance() {
            visit_domain_establishment_routes(retained, routes);
        }
        retained.extend(domain.content_projections.iter().copied());
        // A reached domain reaches the policy that states its issuance, as
        // it reaches its routes.
        if let Some(policy) = &domain.access_policy {
            visit_static_argument(program, retained, &policy.selection);
        }
    }

    for application in program.applied_domain_applications.iter() {
        // These prepared rows can carry binders from any use of the domain.
        // Source selection visits the arguments on the actual type, cast or
        // membership in its lexical scope. Reachability also needs the
        // instantiated theory, including types introduced by preparation.
        if !retained.inferred_type_references() || !retained.declaration(application.declaration) {
            continue;
        }
        visit_applied_domain_application(program, retained, application);
    }

    for application in &program.applied_data_cleanup_selections {
        // Prepared cleanup rows are derived instantiations for a declaration
        // whose authored `dropped by` selection is already visited on the
        // declaration itself.
        if !retained.derived_declaration_references()
            || !retained.declaration(application.declaration)
        {
            continue;
        }
        visit_cleanup_selection(program, retained, &application.selection);
    }

    for schema in program.wire_schemas() {
        if !retained.declaration(schema.symbol) {
            continue;
        }
        visit_declaration_dependencies(program, retained, schema.symbol, Some(sidecars));
        visit_symbol(retained, schema.symbol);
        for member in program.tables.wire_members.span_or_empty(schema.members) {
            if let crate::source_state::wire::WireMember::Field(field) = member {
                visit_type_reference(program, retained, field.type_reference);
            }
        }
    }
}

pub(super) fn visit_applied_domain_application(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: &crate::source_state::domain::AppliedDomainApplication,
) {
    // Prepared application rows borrow argument handles from each use site's
    // lexical scope. Reachability still needs those referenced symbols, while
    // operand-owner tables (`collects_symbols() == false`) must keep the
    // arguments owned by their use site rather than `application.declaration`.
    if retained.collects_symbols() {
        for argument in &application.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }
    let Some(Ok(theory)) = &application.theory else {
        return;
    };
    visit_type_reference(program, retained, theory.target_type);
    visit_proof_facts(program, retained, theory.facts);
    if let crate::source_state::domain::DomainIssuance::Only(routes) = theory.issuance() {
        visit_domain_establishment_routes(retained, routes);
    }
    retained.extend(theory.content_projections.iter().copied());
    if let Some(selection) = &theory.cleanup_selection {
        visit_cleanup_selection(program, retained, selection);
    }
}

pub(super) fn visit_cleanup_selection(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    selection: &crate::source_state::domain::CleanupSelection,
) {
    let application = program.static_machine_application(selection.application);
    if let Some(occurrence) = selection.authorization {
        retained.authored_selection(occurrence);
    }
    visit_symbol(retained, application.registration_operation);
    // `data` declarations synthesize `selection.subject` from their header and
    // `domain` declarations already visit `target_type`, so only derived walks
    // read the synthesized subject handle here.
    if retained.derived_declaration_references() {
        visit_type_reference(program, retained, selection.subject);
    }
    for argument in program.static_machine_application_arguments(selection.application) {
        visit_static_argument(program, retained, argument);
    }
    visit_static_machine_bindings(program, retained, selection.application);
}

pub fn visit_proof_fact(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    fact: &ProofFact,
) {
    match fact {
        ProofFact::Expression(expression) => {
            visit_expression(program, retained, *expression);
        }
        ProofFact::Membership(membership) => {
            if let Some(occurrence) = membership.authored_domain_selection {
                visit_authored_selection(program, retained, occurrence);
            }
            visit_expression(program, retained, membership.value);
            visit_symbol(retained, membership.domain_symbol);
            for argument in program.type_reference_handles(membership.domain_arguments) {
                visit_type_reference(program, retained, *argument);
            }
        }
        ProofFact::Proposition(application) => {
            visit_proposition_application(program, retained, application);
        }
    }
}

pub(super) fn visit_proposition_application(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    application: &PropositionApplication,
) {
    visit_symbol(retained, application.proposition);
    for binder in application.binder_arguments.iter() {
        if binder.kind == PropositionBinderArgumentKind::Machine {
            visit_symbol(retained, binder.symbol);
        }
    }
    for argument in program
        .expression_table
        .expression_handles(application.arguments)
    {
        visit_expression(program, retained, *argument);
    }
}

pub(super) fn visit_alias(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    alias: &crate::source_state::type_aliases::TypeAliasDefinition,
) {
    visit_symbol(retained, alias.symbol);
    visit_type_parameters(program, retained, alias.type_parameters);
    for bound in &alias.conformance_bounds {
        visit_symbol(retained, bound.trait_symbol);
        for argument in &bound.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }
    visit_type_reference(program, retained, alias.expansion);
}

pub(super) fn visit_const(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    declaration: &crate::source_state::constant::ConstDeclaration,
    sidecars: Option<&MachineSidecarIndex>,
) {
    visit_declaration_dependencies(program, retained, declaration.symbol, sidecars);
    visit_symbol(retained, declaration.symbol);
    visit_type_reference(program, retained, declaration.declared_type);
    visit_expression(program, retained, declaration.authored_initializer);
    if retained.derived_declaration_references() {
        visit_expression(program, retained, declaration.materialized_initializer);
    }
    if retained.derived_declaration_references()
        && declaration.evaluated_value.is_none()
        && program
            .tables
            .machines
            .is_valid(declaration.evaluation_entry)
    {
        visit_expression(program, retained, declaration.evaluation_expression);
        visit_symbol(
            retained,
            program
                .tables
                .machines
                .get(declaration.evaluation_entry)
                .symbol,
        );
    }
}

pub(super) fn visit_data(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    data: &crate::source_state::data::DataDefinition,
    sidecars: Option<&MachineSidecarIndex>,
) {
    visit_declaration_dependencies(program, retained, data.symbol, sidecars);
    visit_symbol(retained, data.symbol);
    if retained.published_data_layouts() && !program.plan_laid_layouts.is_empty() {
        for plan in program
            .plan_laid_layouts
            .iter()
            .filter(|plan| plan.data_symbol == data.symbol)
        {
            if crate::source_state::domain::index_argument_is_closed(program, plan.application) {
                visit_type_reference(program, retained, plan.application);
            }
            visit_type_reference(program, retained, plan.semantic_type);
            visit_symbol(retained, plan.schema_symbol);
            visit_symbol(retained, plan.policy_symbol);
            visit_symbol(retained, plan.policy_plan_machine_symbol);
            for alternative in plan.target_layouts(program) {
                retained.layout_realization_dependency(alternative.machine);
            }
            for geometry in plan.geometries(program) {
                for demand in &geometry.private_callback_demands {
                    visit_closed_conformance(
                        program,
                        retained,
                        &demand.slot_application.application,
                    );
                }
            }
        }
    }
    if retained.derived_declaration_references() && !program.access_view_plans.is_empty() {
        for plan in program
            .access_view_plans
            .iter()
            .filter(|plan| plan.data_symbol == data.symbol)
        {
            visit_symbol(retained, plan.schema_symbol);
            visit_symbol(retained, plan.policy_symbol);
            visit_symbol(retained, plan.policy_plan_machine_symbol);
            for field in &plan.fields {
                visit_type_reference(program, retained, field.accessor_type);
                visit_type_reference(program, retained, field.value_type);
                if let Some(resident) = &field.atomic_resident {
                    visit_type_reference(program, retained, resident.resident_type);
                }
            }
        }
    }
    visit_type_parameters(program, retained, data.type_parameters);
    visit_type_parameters(program, retained, data.package_parameters);
    for bound in &data.conformance_bounds {
        visit_symbol(retained, bound.trait_symbol);
        for argument in &bound.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }
    if data.predicate_subject_symbol.is_valid() {
        visit_symbol(retained, data.predicate_subject_symbol);
        visit_type_reference(program, retained, data.predicate_subject_type);
    }
    if let Some(instance) = data.generic_instance {
        visit_type_reference(program, retained, instance);
    }
    if let Some(quotient) = &data.quotient {
        visit_type_reference(program, retained, quotient.carrier);
        visit_symbol(retained, quotient.relation_symbol);
    }
    if let Some(selection) = &data.cleanup_selection {
        visit_cleanup_selection(program, retained, selection);
    }
    visit_proof_facts(program, retained, data.requires_facts);
    for member in program.data_members(data) {
        match member {
            crate::source_state::data::DataMember::Field(field) => {
                visit_type_reference(program, retained, field.type_reference);
                if let Some(math_type) = field.mathematical_type {
                    visit_mathematical_type(program, retained, math_type);
                }
            }
            crate::source_state::data::DataMember::Variant(variant) => {
                for field in program.data_payload_fields(variant) {
                    visit_type_reference(program, retained, field.type_reference);
                    if let Some(math_type) = field.mathematical_type {
                        visit_mathematical_type(program, retained, math_type);
                    }
                }
                visit_proof_facts(program, retained, variant.requires_facts);
            }
        }
    }
}

pub(super) fn visit_trait(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    definition: &crate::source_state::trait_definition::TraitDefinition,
    sidecars: Option<&MachineSidecarIndex>,
) {
    visit_declaration_dependencies(program, retained, definition.symbol, sidecars);
    visit_symbol(retained, definition.symbol);
    visit_type_parameters(program, retained, definition.type_parameters);

    for requirement in program
        .trait_requirements(definition)
        .iter()
        .chain(definition.refines.iter())
    {
        visit_symbol(retained, requirement.symbol);
        for argument in program.type_reference_handles(requirement.arguments) {
            visit_type_reference(program, retained, *argument);
        }
    }
    for refinement in &definition.refinement_clauses {
        visit_signature(program, retained, &refinement.signature);
    }
    for bound in &definition.conformance_bounds {
        for argument in &bound.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }
    let include_derived = retained.derived_declaration_references();
    for signature in program.trait_machine_signatures(definition) {
        visit_signature(program, retained, signature);
    }
    for field in program.trait_fields(definition) {
        visit_symbol(retained, field.symbol);
        visit_type_reference(program, retained, field.type_reference);
        if let Some(math_type) = field.mathematical_type {
            visit_mathematical_type(program, retained, math_type);
        }
    }
    visit_proof_facts(program, retained, definition.requires_facts);
    if include_derived {
        for contract in program.applied_trait_contracts(definition.symbol) {
            if let Some(scope) = contract.trait_scope {
                scope.visit_references(program, retained);
            }
            visit_signature(program, retained, contract.signature);
        }
    }
}

pub fn visit_signature(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    signature: &crate::source_state::signature::StateSignature,
) {
    if !retained.callable_signature_contents(signature) {
        return;
    }
    retained.callable_signature(signature);
    retained.enter_lexical_scope(signature.symbol);
    visit_constant_evaluation_entries(program, retained, signature.symbol);
    visit_type_parameters(program, retained, signature.type_parameters);
    for bound in &signature.conformance_bounds {
        visit_symbol(retained, bound.binder);
        visit_symbol(retained, bound.trait_symbol);
        for argument in &bound.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }
    for parameter in program
        .tables
        .state_parameters
        .span_or_empty(signature.parameters)
    {
        visit_type_reference(program, retained, parameter.type_reference);
    }
    visit_type_reference(program, retained, signature.return_type);
    for invocation in program
        .tables
        .signature_invokes
        .span_or_empty(signature.invokes)
    {
        match invocation.target {
            AuthoredInvocationTarget::Service(symbol) => visit_symbol(retained, symbol),
            AuthoredInvocationTarget::AppliedService(id) => {
                visit_service_reach(program, retained, id)
            }
            _ => {}
        }
    }
    for contract in program
        .tables
        .signature_contracts
        .span_or_empty(signature.contracts)
    {
        visit_contract(program, retained, contract);
    }
    if let source_declarations::TerminationGuarantee::Terminates { premises } =
        &signature.termination_guarantee
    {
        for premise in premises {
            for profile in program
                .domain_definitions()
                .iter()
                .filter(|definition| definition.semantic_id == premise.profile)
            {
                visit_symbol(retained, profile.symbol);
            }
            visit_symbol(retained, premise.subject.root);
            for projection in &premise.subject.projections {
                visit_symbol(retained, *projection);
            }
        }
    }
    retained.leave_lexical_scope();
}

pub(super) fn visit_contract(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    contract: &SignatureContract,
) {
    if let crate::source_state::signature::SignatureContractKind::EnsuresForResultCase {
        result_data,
        result_case,
    } = &contract.kind
    {
        visit_symbol(retained, *result_data);
        visit_symbol(retained, *result_case);
    }
    visit_proof_facts(program, retained, contract.facts);
}

pub(super) fn visit_type_name(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    reference: TypeReferenceHandle,
    symbol: SymbolHandle,
) {
    match program.type_reference_table.operand_origin(reference) {
        crate::source_state::types::TypeOperandOrigin::ProductInput(input) => {
            retained.product_type_input(*input, symbol)
        }
        _ => visit_symbol(retained, symbol),
    }
}
