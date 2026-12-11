//! Machine, type-parameter, constant-evaluation, and mathematical-type reference walks.

use super::*;

pub(super) fn visit_type_parameters(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    parameters: arena::HandleSpan<crate::source_state::data::TypeParameter>,
) {
    use crate::source_state::data::TypeParameterKind;
    for parameter in program.data_type_parameters.span_or_empty(parameters) {
        match &parameter.kind {
            TypeParameterKind::Const { type_reference } => {
                retained.static_parameter_type(program, *type_reference);
                visit_type_reference(program, retained, *type_reference)
            }
            TypeParameterKind::Value { type_reference } => {
                visit_type_reference(program, retained, *type_reference)
            }
            TypeParameterKind::Proof { contract } => visit_signature(program, retained, contract),
            TypeParameterKind::Machine { contract } => match contract {
                crate::source_state::data::MachineParameterContract::Structural(signature) => {
                    visit_signature(program, retained, signature);
                }
                crate::source_state::data::MachineParameterContract::Nominal {
                    receiving_trait,
                    requirement,
                    receiving_arguments,
                    trait_definition,
                    trait_arguments,
                    instantiated,
                    ..
                } => {
                    visit_symbol(retained, *receiving_trait);
                    visit_symbol(retained, *trait_definition);
                    visit_symbol(retained, *requirement);
                    for argument in receiving_arguments.iter().chain(trait_arguments) {
                        visit_type_reference(program, retained, *argument);
                    }
                    if retained.expands_nominal_callback_binders()
                        && let Some(signature) = instantiated
                    {
                        visit_signature(program, retained, signature);
                    }
                }
                crate::source_state::data::MachineParameterContract::RequirementIdentity => {}
            },
            TypeParameterKind::Proposition { contract } => {
                for parameter in program
                    .tables
                    .state_parameters
                    .span_or_empty(contract.parameters)
                {
                    visit_type_reference(program, retained, parameter.type_reference);
                }
            }
            TypeParameterKind::Type => {}
            TypeParameterKind::Implementation => visit_symbol(retained, parameter.symbol),
        }
    }
}

pub fn visit_machine(program: &TypedTrees, retained: &mut impl TypedReferences, machine: &Machine) {
    visit_machine_with_sidecars(program, retained, machine, None);
}

pub(super) fn visit_machine_with_sidecars(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    machine: &Machine,
    sidecars: Option<&MachineSidecarIndex>,
) {
    retained.enter_lexical_scope(machine.symbol);
    let body = retained.machine_body(machine);
    if retained.derived_declaration_references() {
        if let Some(declaration) = program.const_declaration_for_evaluation_entry(machine.symbol) {
            visit_symbol(retained, declaration.symbol);
        }
        if let Some(entry) = program.constant_evaluation_entry(machine.symbol) {
            retained.declaration_description_dependency(entry.owner);
        }
        visit_declaration_dependencies(program, retained, machine.symbol, sidecars);
        if let Some(sidecars) = sidecars {
            for signature in sidecars.requirement_invocation_signatures(program, machine.symbol) {
                visit_signature(program, retained, signature);
            }
        } else {
            for signature in program.requirement_invocation_signatures(machine.symbol) {
                visit_signature(program, retained, signature);
            }
        }
        if let Some(origin) = machine.lexical_region_origin {
            retained.declaration_description_dependency(origin.machine);
            retained.declaration_description_dependency(origin.state);
        }
        if !program.captured_machine_applications.is_empty() {
            for (capture, declaration) in program
                .captured_declarations()
                .filter(|(_, declaration)| declaration.instance == machine.symbol)
            {
                visit_symbol(retained, declaration.template);
                if program
                    .owned_conformance_realization(declaration.template)
                    .is_none()
                {
                    let parent = program.symbols.get(declaration.instance).parent;
                    if let Some(enclosing) = program.machine_by_own_or_state_symbol(parent) {
                        visit_symbol(retained, enclosing.symbol);
                    }
                }
                if !program.data_implementation_applications.is_empty() {
                    for (_, selected) in
                        program
                            .data_implementation_applications
                            .iter()
                            .filter(|(_, selected)| {
                                selected.supplying_application == capture.supplying_application
                                    && selected.application == capture.conformance_application
                            })
                    {
                        visit_type_reference(program, retained, selected.source_application);
                    }
                }
                visit_symbol(retained, capture.conformance_application.declaration);
                visit_static_machine_bindings(program, retained, capture.binding_application());
                visit_static_machine_bindings(program, retained, capture.supplying_application);
                visit_closed_conformance(program, retained, &capture.conformance_application);
            }
        }
        let mut visit_specialization =
            |specialization: &crate::source_state::MachineSpecialization| {
                retained.specialization_origin(specialization.template);
                visit_type_parameters(program, retained, specialization.template_parameters);
                visit_specialization_bindings(
                    program,
                    retained,
                    specialization.binding_application,
                );
                for application in &specialization.conformance_applications {
                    visit_closed_conformance(program, retained, application);
                }
            };
        for specialization in program.machine_specializations.for_instance(machine.symbol) {
            visit_specialization(specialization);
        }
        if body {
            for custody in program.ranking_expression_custody.owned_by(machine.symbol) {
                for subject in &custody.subjects {
                    visit_expression(program, retained, *subject);
                }
                for argument in &custody.view_arguments {
                    visit_expression(program, retained, *argument);
                }
                if let Some(rank_range) = custody.rank_range {
                    visit_expression(program, retained, rank_range);
                }
            }
        }
        if body && !program.proof_output_calls.is_empty() {
            for output in program
                .proof_output_calls
                .iter()
                .filter(|row| row.machine_symbol == machine.symbol)
            {
                visit_expression(program, retained, output.call);
            }
        }
    }
    let from = machine.symbol;
    visit_type_parameters(program, retained, machine.type_parameters);
    for equation in program
        .declared_type_equations
        .span_or_empty(machine.declared_type_equations)
    {
        visit_type_reference(program, retained, equation.parameter);
        visit_type_reference(program, retained, equation.definition);
    }
    if machine.attached_domain_symbol.is_valid() {
        visit_symbol(retained, machine.attached_domain_symbol);
    }
    visit_type_reference(program, retained, machine.attached_data_application);
    // A free bodyless machine stores its authored clauses directly on the
    // machine. Use the same signature-view decision as a trait requirement:
    // a closed call reads operators in the substituted clauses of that exact
    // invocation. Visitors of the whole declaration still read the source.
    if !machine.contracts.is_empty() {
        let header = program
            .bodyless_machine_signature(machine.symbol)
            .ok()
            .flatten();
        if header
            .as_ref()
            .is_none_or(|(_, signature)| retained.callable_signature_contents(signature))
        {
            for contract in program.signature_contracts.span_or_empty(machine.contracts) {
                visit_contract(program, retained, contract);
            }
        }
    }

    for invocation in program.machine_invokes(machine) {
        match invocation.target {
            AuthoredInvocationTarget::Service(symbol) => visit_symbol(retained, symbol),
            AuthoredInvocationTarget::AppliedService(id) => {
                visit_service_reach(program, retained, id)
            }
            _ => {}
        }
    }

    if retained.derived_declaration_references() {
        for row in program.authored_service_reach_rows_for(from) {
            for target in &row.targets {
                match target.service {
                    crate::source_state::signature::ReachSubject::Static(symbol) => {
                        visit_symbol(retained, symbol)
                    }
                    crate::source_state::signature::ReachSubject::Service(id) => {
                        visit_service_reach(program, retained, id)
                    }
                }
            }
        }
    }
    for conformance in program.machine_trait_conformances(machine) {
        visit_conformance(program, retained, conformance);
    }

    for owned in program.machine_owned_data(machine) {
        visit_type_reference(program, retained, owned.type_reference);
        if body {
            visit_expression(program, retained, owned.initial_value);
        }
    }

    for bound in &machine.conformance_bounds {
        for argument in &bound.arguments {
            visit_type_reference(program, retained, *argument);
        }
    }

    for state in program.machine_states(machine) {
        visit_constant_evaluation_entries(program, retained, state.symbol);
        for parameter in program.state_parameters(state) {
            visit_type_reference(program, retained, parameter.type_reference);
        }
        visit_type_reference(program, retained, state.return_type);
        for contract in program.state_contracts(state) {
            visit_proof_facts(program, retained, contract.facts);
        }
        if body {
            for (handle, statement) in program
                .statement_table
                .iter_statements(state.statement_nodes)
            {
                retained.statement_handle(handle);
                visit_statement(program, retained, statement);
            }
        }
    }
    retained.leave_lexical_scope();
}

pub(super) fn visit_constant_evaluation_entries(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    owner: SymbolHandle,
) {
    if program.constant_recipes.is_empty() || program.constant_expression_contexts.is_empty() {
        return;
    }
    for (_, recipe) in program.constant_recipes.iter() {
        for context in program
            .constant_expression_contexts
            .span_or_empty(recipe.contexts)
        {
            if context.owner == owner && context.evaluation_entry.is_valid() {
                visit_symbol(retained, context.evaluation_entry);
            }
        }
    }
}

pub(super) fn visit_mathematical_type(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    handle: MathematicalTypeHandle,
) {
    use crate::source_state::mathematical::MathematicalType;
    if !handle.is_valid() || !retained.mathematical_type(handle) {
        return;
    }
    match program.mathematical_type(handle) {
        MathematicalType::Ordinary(reference) => {
            visit_type_reference(program, retained, *reference)
        }
        MathematicalType::Arrow {
            binder,
            domain,
            codomain,
        } => {
            visit_mathematical_type(program, retained, *domain);
            if let Some(symbol) = binder {
                visit_symbol(retained, *symbol);
            }
            visit_mathematical_type(program, retained, *codomain);
        }
        MathematicalType::Application { callee, arguments } => {
            visit_mathematical_type(program, retained, *callee);
            for argument in program.expression_table.expression_handles(*arguments) {
                visit_expression(program, retained, *argument);
            }
        }
    }
}
