use crate::expressions::operand_owners::CohortOperandOwners;
use crate::source_state::TypedTrees;
use crate::source_state::deferred_refusals::DeferredRequest;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};
use crate::source_state::mathematical::{MathematicalDefinition, MathematicalType};
use crate::source_state::operator::unconstrained_type_reference;
use crate::source_state::statement::{StatementHandle, StatementNode, TransitionTargetNode};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::tables::{expression_table, expression_table_mut};
use crate::types::typing_queries::selected_construction_field_type;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

struct ConstructionCall {
    target: SymbolHandle,
    /// The static record binder the call goes through (`Decode::try_from`)
    /// and the binder's declaring owner. Its formals are the bound's.
    receiver: Option<(SymbolHandle, SymbolHandle)>,
    runtime_contract: Option<crate::source_state::callable_values::RuntimeCallableContractHandle>,
    site: ConstructionCallSite,
}

// The call rows and their argument spans stay live through local type inference.
#[derive(Clone, Copy)]
enum ConstructionCallSite {
    Expression(ExpressionHandle),
    Statement(StatementHandle),
    Transition(arena::HandleSpan<ExpressionHandle>),
}

impl ConstructionCallSite {
    fn arguments(self, program: &TypedTrees) -> (&[StaticMachineArgument], &[ExpressionHandle]) {
        let expressions = &program.expression_table;
        let statements = &program.statement_table;
        let (application, written, arguments) = match self {
            Self::Expression(handle) => {
                let ExpressionNode::Call(call) = expressions.expression(handle) else {
                    unreachable!("queued call expression")
                };
                (
                    call.authored_machine_application,
                    &*call.machine_arguments,
                    expressions.expression_handles(call.arguments),
                )
            }
            Self::Statement(handle) => {
                let StatementNode::Call(call) = statements.statement(handle) else {
                    unreachable!("queued call statement")
                };
                (
                    call.authored_machine_application,
                    &*call.machine_arguments,
                    statements.expression_handles(call.arguments),
                )
            }
            Self::Transition(span) => return (&[], statements.expression_handles(span)),
        };
        if application.is_valid() {
            let retained = expressions.static_machine_application_arguments(application);
            if retained.len() >= written.len() {
                return (retained, arguments);
            }
        }
        (written, arguments)
    }
}

#[cfg(test)]
pub(crate) fn prepare(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    expression_frontier: usize,
    machine_frontier: usize,
    completed_machines: &[SymbolHandle],
) -> Result<CastDestinations, Diagnostic> {
    let mut cohort =
        crate::lowerer::TypingCohort::for_machines(machine_frontier, completed_machines);
    cohort.typed_expressions = expression_frontier;
    let mut owners = CohortOperandOwners::full(program);
    prepare_in_cohort(source, program, &cohort, &mut owners, true)
}

pub(crate) fn prepare_in_cohort(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    owners: &mut CohortOperandOwners,
    final_pass: bool,
) -> Result<CastDestinations, Diagnostic> {
    let mut destinations = Vec::<(ExpressionHandle, TypeReferenceHandle, SymbolHandle)>::new();
    let mut mathematical_destinations = Vec::new();
    let mut mathematical_bindings = MathematicalBindings::default();
    let mut calls = Vec::new();
    let mut constructors = Vec::new();
    let mut result_calls = Vec::new();
    let mut domain_casts = Vec::new();
    let mut inner_domain_casts = Vec::new();
    let mut inferred_locals = Vec::new();
    let mut unlanded = Vec::new();
    let mut pending_destinations = Vec::new();
    // Expressions this pass cannot land, paired with the deferred refusal (`defer_to_holders`).
    let mut deferred = Vec::<(ExpressionHandle, DeferredRequest)>::new();

    for (handle, expression) in program
        .expression_table
        .iter_expressions_from(cohort.typed_expressions + 1)
    {
        match expression {
            ExpressionNode::StructLiteral(_) => constructors.push(handle),
            ExpressionNode::Cast(cast) => {
                if let Some(entry) = cast.form.entry() {
                    domain_casts.push(handle);
                    if !entry.first {
                        inner_domain_casts.push(cast.value);
                    }
                } else if cast.form == language_core::cast_form::CastForm::Value
                    && cast.target_type.is_valid()
                    && program
                        .expression_table
                        .cast_node(cast.value)
                        .is_some_and(|inner| inner.form.entry().is_some())
                {
                    destinations.push((cast.value, cast.target_type, SymbolHandle::default()));
                }
            }
            ExpressionNode::Call(call) => {
                result_calls.push(handle);
                if call.target_symbol.is_valid()
                    && program.symbols.get(call.target_symbol).kind
                        == symbols::SymbolKind::MathematicalDefinition
                    && let Some(definition) =
                        program.mathematical_definition_by_symbol(call.target_symbol)
                {
                    let arguments = program.expression_table.expression_handles(call.arguments);
                    let formals = program.mathematical_parameters(definition.parameters);
                    // An empty span records a checked call with no usable substitutions.
                    let mut call_bindings = None;
                    for (position, &argument) in arguments.iter().enumerate() {
                        if !needs_destination(program, argument) {
                            continue;
                        }
                        if let Some(formal) = formals.get(position)
                            && program.mathematical_types.is_valid(formal.ty)
                            && let MathematicalType::Ordinary(formal_type) =
                                program.mathematical_type(formal.ty)
                            && program.contains_type_reference(*formal_type)
                        {
                            if definition.binders.is_empty() && call.machine_arguments.is_empty() {
                                destinations.push((argument, *formal_type, definition.symbol));
                                continue;
                            }
                            let bindings = *call_bindings.get_or_insert_with(|| {
                                mathematical_bindings.collect_call(
                                    program,
                                    definition,
                                    &call.machine_arguments,
                                )
                            });
                            if !bindings.is_empty()
                                && program.type_reference_mentions_any(
                                    *formal_type,
                                    &mathematical_bindings.symbols,
                                )
                            {
                                mathematical_destinations.push((
                                    argument,
                                    *formal_type,
                                    definition.symbol,
                                    bindings,
                                ));
                                continue;
                            }
                        }
                        // Stage 05 can check a mathematical call with a known result at the formal.
                        if !matches!(program.expression_table.expression(argument),
                            ExpressionNode::Call(actual)
                            if program.symbols.fixed_core_declaration_for_symbol(actual.target_symbol)
                                == Some(symbols::FixedCoreDeclaration::Identity)
                                || (program.symbols.symbols().nodes().is_valid(actual.target_symbol)
                                    && matches!(program.symbols.get(actual.target_symbol).kind,
                                        symbols::SymbolKind::MathematicalDefinition | symbols::SymbolKind::Proposition | symbols::SymbolKind::PropositionParameter)))
                        {
                            deferred.push((argument, DeferredRequest::MathematicalCallDestination));
                        }
                    }
                    continue;
                }

                collect_call_destinations(
                    program,
                    call.target_symbol,
                    call.receiver,
                    call.runtime_call.map(|binding| binding.contract),
                    ConstructionCallSite::Expression(handle),
                    &mut calls,
                );
            }
            _ => {}
        }
    }

    for (argument, formal, owner, bindings) in mathematical_destinations {
        let substitutions = mathematical_bindings.substitutions.span_or_empty(bindings);
        let destination = program
            .substitute_type_parameters(formal, owner, substitutions)
            .map_err(Diagnostic::error)?;
        destinations.push((argument, destination, owner));
    }
    drop(mathematical_bindings);

    for (ordinal, machine) in program.machines().iter().enumerate() {
        if !cohort.owns_machine(ordinal, machine.symbol) {
            continue;
        }
        for owned in program.machine_owned_data(machine) {
            if owned.initial_value.is_valid() && owned.type_reference.is_valid() {
                destinations.push((owned.initial_value, owned.type_reference, machine.symbol));
            }
        }
        for state in program.machine_states(machine) {
            let state_result = state.statement_nodes.handles().next_back();
            for statement in program.body_statement_handles(state.statement_nodes) {
                match program.statement_table.statement(statement) {
                    StatementNode::Assembly(_) => {}
                    StatementNode::LocalData(local)
                        if local.initial_value.is_valid() && local.type_reference.is_valid() =>
                    {
                        destinations.push((
                            local.initial_value,
                            local.type_reference,
                            machine.symbol,
                        ));
                    }
                    StatementNode::LocalData(local)
                        if local.type_is_inferred
                            && local.initial_value.is_valid()
                            && local.role.has_ordinary_initializer() =>
                    {
                        inferred_locals.push((
                            statement,
                            machine.symbol,
                            state.symbol,
                            local.initial_value,
                        ));
                    }
                    StatementNode::Assignment(assignment) => {
                        if needs_destination(program, assignment.value) {
                            // Query the declared place type; bounds and access check later.
                            match assigned_place_type(program, state, assignment.target) {
                                Some(receiving) => {
                                    destinations.push((assignment.value, receiving, machine.symbol))
                                }
                                None => {
                                    pending_destinations.push(assignment.value);
                                    // Casts can resolve generated local types between passes;
                                    // refuse only on the final pass.
                                    if final_pass {
                                        unlanded.push((
                                            machine.symbol,
                                            program.expression_table.source_span(assignment.value),
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    StatementNode::Call(call) => {
                        collect_call_destinations(
                            program,
                            call.target_symbol,
                            ExpressionHandle::invalid(),
                            call.runtime_call.map(|binding| binding.contract),
                            ConstructionCallSite::Statement(statement),
                            &mut calls,
                        );
                    }
                    StatementNode::Expression(value)
                        if state.return_type.is_valid() && Some(statement) == state_result =>
                    {
                        destinations.push((*value, state.return_type, machine.symbol));
                    }
                    StatementNode::Transition(transition) => {
                        for target in transition.targets() {
                            match program.statement_table.transition_target(target) {
                                TransitionTargetNode::Value(value)
                                    if state.return_type.is_valid() =>
                                {
                                    destinations.push((*value, state.return_type, machine.symbol));
                                }
                                TransitionTargetNode::Named {
                                    path, arguments, ..
                                } => {
                                    collect_call_destinations(
                                        program,
                                        path.symbol,
                                        Default::default(),
                                        None,
                                        ConstructionCallSite::Transition(*arguments),
                                        &mut calls,
                                    );
                                }
                                TransitionTargetNode::Value(_) | TransitionTargetNode::Terminal => {
                                }
                            }
                        }
                    }
                    StatementNode::AssemblyFact(_)
                    | StatementNode::Expression(_)
                    | StatementNode::Evaluate { .. }
                    | StatementNode::LocalData(_) => {}
                }
            }
        }
    }

    // Publish inferred local types in statement order after operator selection so
    // later locals see them.
    for (handle, machine, owner, initializer) in inferred_locals {
        if let Some(reference) =
            crate::types::typing_queries::declared_expression_type(program, owner, initializer)
        {
            let updated = {
                let mut stmt = program.statement_table.statement_mut(handle);
                if let StatementNode::LocalData(local) = &mut *stmt {
                    local.type_reference = reference;
                    true
                } else {
                    false
                }
            };
            if updated {
                owners.propagate_type_under(program, machine, reference);
            }
        }
    }

    for (machine, source_span) in unlanded {
        program.record_deferred_refusal(
            machine,
            crate::source_state::deferred_refusals::DeferredRequest::AssignmentLiteralDestination,
            source_span,
        );
    }
    collect_cohort_const_destinations(program, cohort, &mut destinations)?;

    // Only the current call needs owned operands across type materialization.
    let mut static_bindings = Vec::new();
    let mut substitutions = Vec::new();
    let mut required = Vec::new();
    for call in calls {
        let (static_arguments, arguments) = call.site.arguments(program);
        if !call.target.is_valid() && call.runtime_contract.is_none() {
            pending_destinations.extend_from_slice(arguments);
            continue;
        }
        let binders = if let Some(contract) = call.runtime_contract {
            program.state_signature_type_parameters(
                &program.runtime_callable_contracts.get(contract).signature,
            )
        } else {
            program.declaration_type_parameters(call.target)
        };
        if binders.len() != static_arguments.len() {
            continue;
        }
        substitutions.clear();
        let arguments = if static_arguments.is_empty() {
            arguments
        } else {
            static_bindings.extend(
                binders
                    .iter()
                    .map(binder_destination)
                    .zip(static_arguments.iter().cloned()),
            );
            for ((symbol, receiving_type), argument) in static_bindings.drain(..) {
                let actual =
                    program
                        .static_operand_type_reference(&argument)
                        .map_err(|reason| {
                            Diagnostic::error(reason).with_refusal_kind(
                                diagnostics::TypingRefusalKind::TypingStateDefect,
                            )
                        })?;
                land_const_binder_argument(
                    program,
                    call.target,
                    receiving_type,
                    actual,
                    &substitutions,
                    &mut destinations,
                )?;
                substitutions.push((symbol, actual));
            }
            let (_, arguments) = call.site.arguments(program);
            arguments
        };
        let mut requested = arguments
            .iter()
            .copied()
            .enumerate()
            .filter(|&(_, argument)| needs_destination(program, argument))
            .peekable();
        let Some(&(_, first_argument)) = requested.peek() else {
            continue;
        };
        let bound = match call.receiver {
            Some((binder, owner)) => program
                .static_record_bound_requirement(owner, binder, call.target)
                .ok()
                .flatten(),
            None => None,
        };
        let parameters = if let Some(bound) = &bound {
            Some(program.state_signature_parameters(bound.signature))
        } else if let Some(contract) = call.runtime_contract {
            Some(
                program.state_signature_parameters(
                    &program
                        .declared_callable_contract(contract)
                        .map_err(|reason| {
                            Diagnostic::error(reason).with_refusal_kind(
                                diagnostics::TypingRefusalKind::TypingStateDefect,
                            )
                        })?
                        .signature,
                ),
            )
        } else {
            crate::types::typing_queries::call_target_parameters(program, call.target)?
        };
        let Some(parameters) = parameters else {
            deferred.push((first_argument, DeferredRequest::CallParameterSelection));
            continue;
        };
        required.extend(requested.filter_map(|(position, argument)| {
            parameters
                .get(position)
                .map(|parameter| (argument, parameter.type_reference))
        }));
        let through_bound = bound.is_some();
        for (argument, reference) in required.drain(..) {
            // The bound's formals already name the binder owner's lifetimes.
            if let (true, Some((_, owner))) = (through_bound, call.receiver) {
                destinations.push((argument, reference, owner));
                continue;
            }
            let reference = if !substitutions.is_empty() {
                program
                    .apply_callable_type(reference, &substitutions, &[], call.target)
                    .map_err(|reason| {
                        Diagnostic::error(reason)
                            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                    })?
            } else if callee_owns_nominal_lifetimes(program, reference, call.target) {
                let occurrence = program.type_reference_table.fresh_occurrence(reference);
                program
                    .type_reference_table
                    .retain_operand_lifetime_owner(occurrence, call.target)
                    .map_err(|reason| {
                        Diagnostic::error(reason)
                            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                    })?;
                occurrence
            } else {
                reference
            };
            destinations.push((argument, reference, call.target));
        }
    }
    let (cast_destinations, unselected, mutated_expressions) =
        if !destinations.is_empty() || !constructors.is_empty() || !result_calls.is_empty() {
            owners.ensure(program, cohort);
            let mut receiving = DestinationPreparation::new(source, owners);
            receiving.mark_pending(program, &pending_destinations);
            for (value, destination, lifetime_owner) in destinations {
                receiving.land_one(program, value, destination, lifetime_owner)?;
            }
            // Land explicit destinations first so nested constructors inherit their field type.
            for value in constructors {
                if receiving
                    .contexts
                    .get(value)
                    .is_some_and(|contexts| !contexts.known.is_empty())
                {
                    continue;
                }
                let ExpressionNode::StructLiteral(literal) =
                    program.expression_table.expression(value)
                else {
                    continue;
                };
                let type_symbol = literal.type_symbol;
                let application_type = literal.application_type;
                let fields_span = literal.fields;
                let known_application = [
                    program
                        .expression_table
                        .construction_required_type_reference(value),
                    program
                        .expression_table
                        .constructed_value_type_reference(value),
                    application_type,
                ]
                .into_iter()
                .any(|reference| reference.is_valid());
                let monomorphic = program
                    .unique_data_definition_by_symbol(type_symbol)
                    .is_some_and(|data| {
                        data.type_parameters.is_empty() && data.generic_instance.is_none()
                    });
                if !known_application && !monomorphic {
                    // Leave unresolved generic constructors intact; Stage 05 refuses if demanded.
                    continue;
                }
                let field_count = fields_span.count() as usize;
                for index in 0..field_count {
                    let (field_symbol, field_value) = {
                        let field = &program.expression_table.struct_fields(fields_span)[index];
                        (field.field_symbol, field.value)
                    };
                    let field_type = match program.expression_table.expression(value) {
                        ExpressionNode::StructLiteral(literal) => {
                            selected_field_type(program, value, literal, field_symbol)
                        }
                        _ => None,
                    };
                    let Some(field_type) = field_type else {
                        receiving.unselected.push(value);
                        break;
                    };
                    receiving.land_one(program, field_value, field_type, type_symbol)?;
                }
            }
            inner_domain_casts.sort_unstable_by_key(|h| h.arena_index());
            receiving.land_unreceived_domain_casts(program, &domain_casts, &inner_domain_casts)?;
            receiving.complete_unreceived_calls(program, &result_calls)?;
            (
                receiving.cast_destinations,
                receiving.unselected,
                receiving.mutated_expressions,
            )
        } else {
            (CastDestinations::default(), Vec::new(), Vec::new())
        };
    owners.propagate_expressions(program, mutated_expressions);
    owners.sync_applications(program);
    deferred.extend(
        unselected
            .into_iter()
            .map(|constructor| (constructor, DeferredRequest::ConstructorFieldSelection)),
    );
    if final_pass {
        defer_to_holders(program, cohort, owners, deferred)?;
    }
    Ok(cast_destinations)
}

/// Returns a constructor field's type, or `None` if typing has not specialized it yet.
fn selected_field_type(
    program: &TypedTrees,
    constructor: ExpressionHandle,
    literal: &crate::source_state::expression::TableStructLiteral,
    field: SymbolHandle,
) -> Option<TypeReferenceHandle> {
    selected_construction_field_type(program, constructor, literal, field).ok()
}

/// Attaches unlanded-value refusals to their owning declarations so unused library code
/// does not fail the build; refuses immediately if no declaration owns the expression.
fn defer_to_holders(
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    owners: &mut CohortOperandOwners,
    deferred: Vec<(ExpressionHandle, DeferredRequest)>,
) -> Result<(), Diagnostic> {
    if deferred.is_empty() {
        return Ok(());
    }
    owners.ensure(program, cohort);
    let mut rows = Vec::new();
    for (value, request) in deferred {
        let source_span = program.expression_table.source_span(value);
        let before = rows.len();
        rows.extend(
            owners
                .expression_owners(value)
                .filter(|owner| owner.is_valid())
                .map(|owner| (owner, request, source_span)),
        );
        if rows.len() == before {
            return Err(Diagnostic::error(format!(
                "no product route yet: a value outside every declaration, {}",
                request.construct()
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::NoProductRoute)
            .with_source_span(source_span));
        }
    }
    for (owner, request, source_span) in rows {
        program.record_deferred_refusal(owner, request, source_span);
    }
    Ok(())
}

fn assigned_place_type(
    program: &TypedTrees,
    state: &crate::source_state::state::State,
    target: ExpressionHandle,
) -> Option<TypeReferenceHandle> {
    let declared =
        crate::types::typing_queries::declared_place_type(program, state, target).ok()?;
    let is_single_segment_binding = matches!(program.expression_table.expression(target),
        ExpressionNode::Name(path)
            if program.expression_table.name_path_members(path.members).len() == 1);
    classify_assigned_place_receiving_type(program, declared, is_single_segment_binding)
}

// A field receives its stored value. A whole binding writes through one
// reference unless it holds a slice descriptor. Keep the receiving type's
// constraints so later passes can check the domains at the write.
fn classify_assigned_place_receiving_type(
    program: &TypedTrees,
    declared: TypeReferenceHandle,
    is_single_segment_binding: bool,
) -> Option<TypeReferenceHandle> {
    let carrier = unconstrained_type_reference(program, declared)?;
    if is_single_segment_binding
        && let TypeReferenceNode::Reference { referee, .. } =
            program.type_reference_table.type_reference(carrier)
    {
        let referent = unconstrained_type_reference(program, *referee)?;
        if !matches!(
            program.type_reference_table.type_reference(referent),
            TypeReferenceNode::Slice { .. }
        ) {
            return Some(*referee);
        }
    }
    Some(declared)
}

fn type_argument_needs_destination(program: &TypedTrees, argument: TypeReferenceHandle) -> bool {
    argument.is_valid()
        && program
            .type_reference_table
            .contains_type_reference(argument)
        && matches!(
            program.type_reference_table.type_reference(argument),
            TypeReferenceNode::ConstExpression(expr) if needs_destination(program, *expr)
        )
}

fn binder_destination(
    binder: &crate::source_state::data::TypeParameter,
) -> (SymbolHandle, TypeReferenceHandle) {
    use crate::source_state::data::TypeParameterKind;
    let receiving_type = match binder.kind {
        TypeParameterKind::Const { type_reference }
        | TypeParameterKind::Value { type_reference } => type_reference,
        _ => TypeReferenceHandle::invalid(),
    };
    (binder.symbol, receiving_type)
}

fn land_const_binder_argument(
    program: &mut TypedTrees,
    owner: SymbolHandle,
    type_reference: TypeReferenceHandle,
    actual: TypeReferenceHandle,
    substitutions: &[(SymbolHandle, TypeReferenceHandle)],
    destinations: &mut Vec<(ExpressionHandle, TypeReferenceHandle, SymbolHandle)>,
) -> Result<(), Diagnostic> {
    if !type_reference.is_valid() || !program.contains_type_reference(actual) {
        return Ok(());
    }
    let TypeReferenceNode::ConstExpression(expr) =
        *program.type_reference_table.type_reference(actual)
    else {
        return Ok(());
    };
    if !needs_destination(program, expr) {
        return Ok(());
    }
    let receiving = if !substitutions.is_empty() {
        program
            .apply_callable_type(type_reference, substitutions, &[], owner)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            })?
    } else {
        type_reference
    };
    destinations.push((expr, receiving, owner));
    Ok(())
}

fn collect_cohort_const_destinations(
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    destinations: &mut Vec<(ExpressionHandle, TypeReferenceHandle, SymbolHandle)>,
) -> Result<(), Diagnostic> {
    let mut const_applications = Vec::<(SymbolHandle, Vec<TypeReferenceHandle>)>::new();
    let mut domain_const_applications =
        Vec::<(SymbolHandle, TypeReferenceHandle, Vec<TypeReferenceHandle>)>::new();
    let mut push_if_needed = |owner: SymbolHandle, args: &[TypeReferenceHandle]| {
        if args
            .iter()
            .any(|arg| type_argument_needs_destination(program, *arg))
        {
            const_applications.push((owner, args.to_vec()));
        }
    };

    for (_, constant) in program
        .const_declarations
        .iter()
        .skip(cohort.const_declarations)
    {
        if constant.declared_type.is_valid()
            && needs_destination(program, constant.authored_initializer)
        {
            destinations.push((
                constant.authored_initializer,
                constant.declared_type,
                constant.symbol,
            ));
        }
        // Land the materialized initializer too so payloadless generic cases get their type.
        if constant.declared_type.is_valid()
            && constant.materialized_initializer != constant.authored_initializer
            && needs_destination(program, constant.materialized_initializer)
        {
            destinations.push((
                constant.materialized_initializer,
                constant.declared_type,
                constant.symbol,
            ));
        }
    }
    for (_, node) in program
        .type_reference_table
        .type_reference_rows_from(cohort.typed_type_references)
    {
        match node {
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                ..
            } => {
                push_if_needed(
                    *base_symbol,
                    program
                        .type_reference_table
                        .type_reference_handles(*arguments),
                );
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                for constraint in program.type_reference_table.constraints(*constraints) {
                    if let crate::source_state::types::TypeConstraintNode::Domain(domain) =
                        constraint
                        && domain.symbol.is_valid()
                        && domain
                            .arguments
                            .iter()
                            .any(|arg| type_argument_needs_destination(program, *arg))
                    {
                        domain_const_applications.push((
                            domain.symbol,
                            *base_type,
                            domain.arguments.clone(),
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    for declaration in program.conformances().iter().skip(cohort.conformances) {
        push_if_needed(
            declaration.trait_symbol,
            program
                .type_reference_table
                .type_reference_handles(declaration.arguments),
        );
    }
    for machine in program.machines().iter().skip(cohort.typed_machines) {
        for edge in program.machine_trait_conformances(machine) {
            push_if_needed(
                edge.symbol,
                program
                    .type_reference_table
                    .type_reference_handles(edge.arguments),
            );
        }
    }
    for declaration in program.traits().iter().skip(cohort.traits) {
        for parent in program.trait_requirements(declaration) {
            push_if_needed(
                parent.symbol,
                program
                    .type_reference_table
                    .type_reference_handles(parent.arguments),
            );
        }
        if let Some(base) = &declaration.refines {
            push_if_needed(
                base.symbol,
                program
                    .type_reference_table
                    .type_reference_handles(base.arguments),
            );
        }
    }
    let bounds = program
        .machines()
        .iter()
        .skip(cohort.typed_machines)
        .flat_map(|item| &item.conformance_bounds)
        .chain(
            program
                .traits()
                .iter()
                .skip(cohort.traits)
                .flat_map(|item| &item.conformance_bounds),
        )
        .chain(
            program
                .data_definitions()
                .iter()
                .skip(cohort.data_definitions)
                .flat_map(|item| &item.conformance_bounds),
        )
        .chain(
            program
                .type_aliases()
                .iter()
                .skip(cohort.type_aliases)
                .flat_map(|item| &item.conformance_bounds),
        );
    for bound in bounds {
        push_if_needed(bound.trait_symbol, &bound.arguments);
    }

    for (owner, carrier, domain_args) in domain_const_applications {
        let mut arguments = Vec::new();
        if let Some(domain) = program
            .domain_definitions()
            .iter()
            .find(|definition| definition.symbol == owner)
            .cloned()
            && let Some(implicit) =
                crate::source_state::domain::extract_carrier_argument(program, &domain, carrier)?
        {
            arguments.push(implicit);
        }
        arguments.extend(domain_args);
        const_applications.push((owner, arguments));
    }
    let mut receiving_types = Vec::new();
    let mut substitutions = Vec::new();
    for (owner, arguments) in const_applications {
        if arguments.is_empty() {
            continue;
        }
        let binders = program.declaration_type_parameters(owner);
        if binders.len() != arguments.len() {
            continue;
        }
        receiving_types.extend(binders.iter().map(binder_destination));
        substitutions.clear();
        for ((symbol, receiving_type), argument) in receiving_types.drain(..).zip(arguments) {
            land_const_binder_argument(
                program,
                owner,
                receiving_type,
                argument,
                &substitutions,
                destinations,
            )?;
            substitutions.push((symbol, argument));
        }
    }
    Ok(())
}

fn collect_call_destinations(
    program: &TypedTrees,
    target_symbol: SymbolHandle,
    receiver_expression: ExpressionHandle,
    runtime_contract: Option<crate::source_state::callable_values::RuntimeCallableContractHandle>,
    site: ConstructionCallSite,
    calls: &mut Vec<ConstructionCall>,
) {
    // Built-in operations use custom operand rules (e.g. `embed(old(value))`), not formals.
    if program
        .symbols
        .builtin_function_for_symbol(target_symbol)
        .is_some()
    {
        return;
    }
    let (static_arguments, arguments) = site.arguments(program);
    let has_runtime_target = arguments
        .iter()
        .any(|argument| needs_destination(program, *argument));
    let has_static_const_target = static_arguments
        .iter()
        .any(|argument| type_argument_needs_destination(program, argument.type_reference));
    if !has_runtime_target && !has_static_const_target {
        return;
    }
    // `Decode::try_from(...)` names its requirement through a static record
    // binder of the enclosing machine.
    let receiver = match program
        .expression_table
        .expression_is_valid(receiver_expression)
        .then(|| program.expression_table.expression(receiver_expression))
    {
        Some(ExpressionNode::Name(path))
            if path.symbol.is_valid()
                && program.symbols.get(path.symbol).kind == symbols::SymbolKind::TypeParameter =>
        {
            Some((path.symbol, program.symbols.get(path.symbol).parent))
        }
        _ => None,
    };
    calls.push(ConstructionCall {
        target: target_symbol,
        receiver,
        runtime_contract,
        site,
    });
}

type MathematicalSubstitution = (SymbolHandle, TypeReferenceHandle);

/// Each call's formals share a span until the expression scan releases the
/// program for substitution. Only the current call needs the symbol list.
#[derive(Default)]
struct MathematicalBindings {
    substitutions: arena::Arena<MathematicalSubstitution>,
    symbols: Vec<SymbolHandle>,
}

impl MathematicalBindings {
    fn collect_call(
        &mut self,
        program: &TypedTrees,
        definition: &MathematicalDefinition,
        written: &[StaticMachineArgument],
    ) -> arena::HandleSpan<MathematicalSubstitution> {
        self.symbols.clear();
        let binders = program
            .data_type_parameters
            .span_or_empty(definition.binders);
        let Some(elided) = binders.len().checked_sub(written.len()) else {
            return arena::HandleSpan::empty();
        };
        let mut supplied = binders.iter();
        if written.is_empty()
            || !supplied
                .by_ref()
                .take(elided)
                .all(|binder| is_universe_level(program, &binder.kind))
        {
            return arena::HandleSpan::empty();
        }
        self.symbols.reserve(written.len());
        self.substitutions.reserve(written.len());
        self.substitutions
            .insert_many(supplied.zip(written).filter_map(|(binder, argument)| {
                if !program.contains_type_reference(argument.type_reference) {
                    return None;
                }
                self.symbols.push(binder.symbol);
                Some((binder.symbol, argument.type_reference))
            }))
    }
}

// Match Stage 05 definition_binders. Only the installed Level declaration
// identifies an inferable binder, even when a local type has the same name.
fn is_universe_level(
    program: &TypedTrees,
    kind: &crate::source_state::data::TypeParameterKind,
) -> bool {
    use crate::source_state::data::TypeParameterKind;
    let (TypeParameterKind::Value { type_reference } | TypeParameterKind::Const { type_reference }) =
        kind
    else {
        return false;
    };
    program.contains_type_reference(*type_reference)
        && matches!(program.type_reference_table.type_reference(*type_reference),
            TypeReferenceNode::Named { symbol, .. }
                if program.symbols.symbols().nodes().is_valid(*symbol)
                    && program.symbols.fixed_core_declaration_for_symbol(*symbol)
                        == Some(symbols::FixedCoreDeclaration::Level))
}

fn needs_destination(program: &TypedTrees, mut value: ExpressionHandle) -> bool {
    let expressions = &program.expression_table;
    // Each block delivers its tail. A longer chain would revisit a block.
    for _ in 0..expressions.expression_count() {
        if !expressions.expression_is_valid(value) {
            return false;
        }
        match expressions.expression(value) {
            ExpressionNode::Block(block) => value = block.tail,
            ExpressionNode::Name(_) => {
                return crate::expressions::runtime_callables::named_value_needs_destination(
                    program, value,
                );
            }
            ExpressionNode::MachineValue(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::String(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Match(_) => return true,
            ExpressionNode::Cast(cast) => return cast.form.entry().is_some(),
            _ => return false,
        }
    }
    false
}

/// Resolves an array literal's receiving array/slice type and element type.
pub(crate) fn array_literal_destination(
    program: &TypedTrees,
    value: ExpressionHandle,
    destination: TypeReferenceHandle,
) -> Option<(TypeReferenceHandle, TypeReferenceHandle)> {
    if !program.expression_table.expression_is_valid(value)
        || !matches!(
            program.expression_table.expression(value),
            ExpressionNode::ArrayLiteral(_)
        )
    {
        return None;
    }
    let carrier = unconstrained_type_reference(program, destination)?;
    match program.type_reference_table.type_reference(carrier) {
        TypeReferenceNode::FixedArray { element_type, .. }
        | TypeReferenceNode::Slice { element_type } => program
            .contains_type_reference(*element_type)
            .then_some((carrier, *element_type)),
        _ => None,
    }
}

const SPARSE_LINEAR_SCAN_LIMIT: usize = 16;

/// Sparse map keyed by `ExpressionHandle::arena_index()` whose memory scales
/// with the expressions touched by a single cohort rather than the program's
/// highest arena slot index.
#[derive(Debug)]
struct SparseExpressionTable<V> {
    entries: Vec<(u32, V)>,
    /// Power-of-two open-addressed index storing `entry_index + 1`, or `0` for empty.
    buckets: Vec<u32>,
}

impl<V> Default for SparseExpressionTable<V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<V> SparseExpressionTable<V> {
    #[cfg(test)]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    fn hash_key(key: u32) -> usize {
        key.wrapping_mul(0x9e37_79b1) as usize
    }

    fn find_slot(&self, key: u32) -> Option<usize> {
        if self.buckets.is_empty() {
            return self.entries.iter().position(|(k, _)| *k == key);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_key(key) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                return None;
            }
            let index = (entry - 1) as usize;
            if self.entries[index].0 == key {
                return Some(index);
            }
            slot = (slot + 1) & mask;
        }
    }

    fn rehash(&mut self, min_buckets: usize) {
        let len = min_buckets.next_power_of_two().max(32);
        self.buckets.clear();
        self.buckets.resize(len, 0);
        let mask = len - 1;
        for (index, (key, _)) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_key(*key) & mask;
            while self.buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = (index + 1) as u32;
        }
    }

    fn insert_bucket(&mut self, key: u32, index: usize) {
        if self.buckets.is_empty() {
            if self.entries.len() > SPARSE_LINEAR_SCAN_LIMIT {
                self.rehash(self.entries.len() * 2);
            }
            return;
        }
        if self.entries.len() * 4 > self.buckets.len() * 3 {
            self.rehash(self.buckets.len() * 2);
            return;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_key(key) & mask;
        while self.buckets[slot] != 0 {
            slot = (slot + 1) & mask;
        }
        self.buckets[slot] = (index + 1) as u32;
    }

    fn get(&self, expression: ExpressionHandle) -> Option<&V> {
        let index = self.find_slot(expression.arena_index())?;
        Some(&self.entries[index].1)
    }

    fn insert(&mut self, expression: ExpressionHandle, value: V) {
        let key = expression.arena_index();
        if let Some(index) = self.find_slot(key) {
            self.entries[index].1 = value;
            return;
        }
        let index = self.entries.len();
        self.entries.push((key, value));
        self.insert_bucket(key, index);
    }

    fn entry_or_default(&mut self, expression: ExpressionHandle) -> &mut V
    where
        V: Default,
    {
        let key = expression.arena_index();
        if let Some(index) = self.find_slot(key) {
            return &mut self.entries[index].1;
        }
        let index = self.entries.len();
        self.entries.push((key, V::default()));
        self.insert_bucket(key, index);
        &mut self.entries[index].1
    }
}

#[derive(Debug, Default)]
pub(crate) struct CastDestinations(SparseExpressionTable<TypeReferenceHandle>);

impl CastDestinations {
    pub(crate) fn get(&self, expression: ExpressionHandle) -> Option<TypeReferenceHandle> {
        self.0
            .get(expression)
            .copied()
            .filter(|destination| destination.is_valid())
    }

    pub(crate) fn insert(
        &mut self,
        expression: ExpressionHandle,
        destination: TypeReferenceHandle,
    ) {
        self.0.insert(expression, destination);
    }
}

#[derive(Default)]
struct ReceivingContexts {
    pending: bool,
    known: Vec<(TypeReferenceHandle, SymbolHandle)>,
}

struct DestinationPreparation<'a> {
    calls: crate::declarations::constructor_applications::CallResultSelections<'a>,
    cast_destinations: CastDestinations,
    contexts: SparseExpressionTable<ReceivingContexts>,
    unselected: Vec<ExpressionHandle>,
    mutated_expressions: Vec<ExpressionHandle>,
}

impl<'a> DestinationPreparation<'a> {
    fn new(
        source: &'a crate::source_resolved::SymbolResolvedTrees,
        owners: &'a crate::expressions::operand_owners::CohortOperandOwners,
    ) -> Self {
        Self {
            calls: crate::declarations::constructor_applications::CallResultSelections::new(
                source, owners,
            ),
            cast_destinations: CastDestinations::default(),
            contexts: SparseExpressionTable::default(),
            unselected: Vec::new(),
            mutated_expressions: Vec::new(),
        }
    }
    fn mark_pending(&mut self, program: &TypedTrees, roots: &[ExpressionHandle]) {
        use crate::source_state::references::{TypedReferences, visit_expression};
        struct Pending<'a> {
            program: &'a TypedTrees,
            contexts: &'a mut SparseExpressionTable<ReceivingContexts>,
            seen: arena::HandleSet<ExpressionNode>,
        }
        impl Extend<SymbolHandle> for Pending<'_> {
            fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
        }
        impl TypedReferences for Pending<'_> {
            fn derived_declaration_references(&self) -> bool {
                false
            }
            fn expression(&mut self, value: ExpressionHandle) -> bool {
                if !self.seen.insert(value) {
                    return false;
                }
                if self.program.expression_table.call_node(value).is_some() {
                    self.contexts.entry_or_default(value).pending = true;
                }
                true
            }
        }
        let mut pending = Pending {
            program,
            contexts: &mut self.contexts,
            seen: arena::HandleSet::new(),
        };
        for root in roots {
            visit_expression(program, &mut pending, *root);
        }
    }

    /// Lands domain-only casts (`call() as =Keep -Remove +Add`) with no outer receiving type.
    fn land_unreceived_domain_casts(
        &mut self,
        program: &mut TypedTrees,
        domain_casts: &[ExpressionHandle],
        inner_domain_casts: &[ExpressionHandle],
    ) -> Result<(), Diagnostic> {
        for &outermost in domain_casts {
            if inner_domain_casts
                .binary_search_by_key(&outermost.arena_index(), |h| h.arena_index())
                .is_ok()
            {
                continue;
            }
            if self.cast_destinations.get(outermost).is_some() {
                continue;
            }
            let Some(operand) =
                crate::types::domain_cast_accounting::domain_cast_operand(program, outermost)
            else {
                continue;
            };
            if program.expression_table.call_node(operand).is_none() {
                continue;
            }
            if self
                .contexts
                .get(operand)
                .is_some_and(|contexts| contexts.pending || !contexts.known.is_empty())
            {
                continue;
            }
            let Some((owner, carrier_source)) =
                self.calls.unreceived_call_carrier(program, operand)
            else {
                continue;
            };
            let (operand, before) = crate::types::domain_cast_accounting::call_operand_destination(
                self.calls.source(),
                program,
                outermost,
                carrier_source,
            )?;
            self.land_one(program, operand, before, owner)?;
        }
        Ok(())
    }

    fn complete_unreceived_calls(
        &mut self,
        program: &mut TypedTrees,
        calls: &[ExpressionHandle],
    ) -> Result<(), Diagnostic> {
        // Skip pending or landed calls; only truly unreceived calls default to empty domains.
        for value in calls {
            if !self
                .contexts
                .get(*value)
                .is_some_and(|contexts| contexts.pending || !contexts.known.is_empty())
            {
                self.calls
                    .select(program, *value, None, &mut self.mutated_expressions)?;
            }
        }
        Ok(())
    }

    fn land_one(
        &mut self,
        program: &mut TypedTrees,
        value: ExpressionHandle,
        destination: TypeReferenceHandle,
        lifetime_owner: SymbolHandle,
    ) -> Result<bool, Diagnostic> {
        if !value.is_valid() || !destination.is_valid() {
            return Ok(false);
        }
        if !program.expression_table.expression_is_valid(value) {
            return Err(Diagnostic::error(
                "constructor destination refers to a missing expression occurrence",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect));
        }
        if !program
            .type_reference_table
            .contains_type_reference(destination)
        {
            return Err(Diagnostic::error(
                "constructor destination refers to a missing receiving type occurrence",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect));
        }
        // Deduplicate by `(destination, lifetime_owner)` so each context walks descendants once.
        if self
            .contexts
            .get(value)
            .is_some_and(|contexts| contexts.known.contains(&(destination, lifetime_owner)))
        {
            return Ok(true);
        }
        let landed = self.land_destination(program, value, destination, lifetime_owner)?;
        if landed {
            self.contexts
                .entry_or_default(value)
                .known
                .push((destination, lifetime_owner));
        }
        Ok(landed)
    }

    fn land_destination(
        &mut self,
        program: &mut TypedTrees,
        value: ExpressionHandle,
        destination: TypeReferenceHandle,
        mut lifetime_owner: SymbolHandle,
    ) -> Result<bool, Diagnostic> {
        if crate::expressions::runtime_callables::prepare_named_value(
            program,
            value,
            destination,
            lifetime_owner,
        )? {
            self.mutated_expressions.push(value);
            return Ok(true);
        }
        if program.expression_table.call_node(value).is_some() {
            self.calls.select(
                program,
                value,
                Some(destination),
                &mut self.mutated_expressions,
            )?;
            let operand_destinations =
                self.calls
                    .operand_destinations(program, value, Some(destination))?;
            let mut landed_operand = false;
            for (argument, expected, owner) in operand_destinations {
                landed_operand |= self.land_one(program, argument, expected, owner)?;
            }
            if landed_operand {
                self.calls.select(
                    program,
                    value,
                    Some(destination),
                    &mut self.mutated_expressions,
                )?;
            }
            return Ok(true);
        }
        if let Some(dispatch) = program.expression_table.match_node(value) {
            let arms_span = dispatch.arms;
            let arm_count = arms_span.count() as usize;
            let mut landed = true;
            for index in 0..arm_count {
                let arm_value = program.expression_table.match_arms(arms_span)[index].value;
                landed &= self.land_one(program, arm_value, destination, lifetime_owner)?;
            }
            return Ok(landed);
        }
        // Record the destination on the cast itself so domain accounting checks all deltas.
        if program
            .expression_table
            .cast_node(value)
            .is_some_and(|cast| cast.form.entry().is_some())
        {
            self.cast_destinations.insert(value, destination);
            let (operand, before) = crate::types::domain_cast_accounting::call_operand_destination(
                self.calls.source(),
                program,
                value,
                destination,
            )?;
            return self.land_one(program, operand, before, lifetime_owner);
        }
        let mut carrier = destination;
        loop {
            let supplied = program.type_reference_table.operand_lifetime_owner(carrier);
            if supplied.is_valid() {
                lifetime_owner = supplied;
            }
            match program.type_reference_table.type_reference(carrier) {
                TypeReferenceNode::Constrained { base_type, .. } => carrier = *base_type,
                _ => break,
            }
        }
        if let ExpressionNode::StructLiteral(literal) = program.expression_table.expression(value) {
            let type_symbol = literal.type_symbol;
            let application_type = literal.application_type;
            let fields_span = literal.fields;
            // Value indices land like `const` arguments; construction still checks `requires`.
            let layout = program.layout_storage_arguments(carrier);
            let semantic = layout.map_or(carrier, |storage| storage.semantic_type);
            let exact_template = matches!(
                program.type_reference_table.type_reference(semantic),
                TypeReferenceNode::Generic { base_symbol, .. } if *base_symbol == type_symbol
            );
            if !exact_template
                && program
                    .closed_data_constructor_definition(destination, type_symbol)
                    .is_none()
            {
                return Ok(false);
            }
            let prior = expression_table(program).construction_required_type_reference(value);
            let carrier = if (!prior.is_valid() || !application_type.is_valid())
                && lifetime_owner.is_valid()
                && !program
                    .type_reference_table
                    .operand_lifetime_owner(carrier)
                    .is_valid()
            {
                let occurrence = program.type_reference_table.fresh_occurrence(carrier);
                program
                    .type_reference_table
                    .retain_operand_lifetime_owner(occurrence, lifetime_owner)
                    .map_err(|reason| {
                        Diagnostic::error(reason)
                            .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                    })?;
                occurrence
            } else {
                carrier
            };
            // Reuse normalized metadata; only prepare rows for fresh receiving occurrences.
            if program.data_application_definition(carrier).is_none() {
                typed_trees::data_applications::prepare(program, carrier).map_err(|reason| {
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::TypingRefusalKind::DataApplicationInvalid)
                })?;
            }
            let mut mutated = false;
            if !prior.is_valid() {
                expression_table_mut(program)
                    .set_construction_required_type_reference(value, carrier);
                mutated = true;
            }
            // Let fresh literals of an inferred semantic record construct the destination layout.
            let forms_layout = layout.is_some() && {
                let identity = |reference| {
                    let supplied = program
                        .type_reference_table
                        .operand_lifetime_owner(reference);
                    let owner = if supplied.is_valid() {
                        supplied
                    } else {
                        lifetime_owner
                    };
                    crate::source_state::SourceTypeScope::default()
                        .type_identity_in_region_scope(program, reference, owner)
                };
                !application_type.is_valid()
                    || identity(semantic)
                        .is_some_and(|expected| identity(application_type) == Some(expected))
            };
            if (!application_type.is_valid() || forms_layout)
                && let ExpressionNode::StructLiteral(retained) =
                    expression_table_mut(program).expression_mut(value)
            {
                retained.application_type = carrier;
                if forms_layout {
                    expression_table_mut(program)
                        .set_constructed_value_type_reference(value, carrier);
                }
                mutated = true;
            }
            if mutated {
                self.mutated_expressions.push(value);
            }
            let field_count = fields_span.count() as usize;
            let mut landed = true;
            for index in 0..field_count {
                let (field_symbol, field_value) = {
                    let field = &expression_table(program).struct_fields(fields_span)[index];
                    (field.field_symbol, field.value)
                };
                let field_type = match program.expression_table.expression(value) {
                    ExpressionNode::StructLiteral(literal) => {
                        selected_field_type(program, value, literal, field_symbol)
                    }
                    _ => None,
                };
                let Some(field_type) = field_type else {
                    self.unselected.push(value);
                    return Ok(false);
                };
                landed &= self.land_one(program, field_value, field_type, type_symbol)?;
            }
            return Ok(landed);
        }
        if let Some((_, element_type)) = array_literal_destination(program, value, carrier) {
            let ExpressionNode::ArrayLiteral(elements_span) =
                *program.expression_table.expression(value)
            else {
                unreachable!("array destination belongs to its literal")
            };
            let mut landed = true;
            for index in 0..elements_span.count() {
                let element =
                    expression_table(program).expression_handle_at_offset(elements_span, index);
                landed &= self.land_one(program, element, element_type, lifetime_owner)?;
            }
            return Ok(landed);
        }
        let was_string = matches!(
            program.expression_table.expression(value),
            ExpressionNode::String(_)
        );
        crate::types::typing_queries::land_owned_fixed_byte_literal(program, value, destination)?;
        if was_string
            && !matches!(
                program.expression_table.expression(value),
                ExpressionNode::String(_)
            )
        {
            self.mutated_expressions.push(value);
        }
        Ok(true)
    }
}

fn callee_owns_nominal_lifetimes(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    callee: SymbolHandle,
) -> bool {
    if program
        .type_reference_table
        .operand_lifetime_owner(reference)
        .is_valid()
    {
        return false;
    }
    let TypeReferenceNode::Generic {
        lifetime_arguments, ..
    } = program.type_reference_table.type_reference(reference)
    else {
        return false;
    };
    !lifetime_arguments.is_empty()
        && lifetime_arguments.iter().all(|lifetime| {
            crate::source_state::type_identity::lifetime_parameter_identity(
                program,
                callee,
                lifetime.as_str(),
            )
            .is_some()
        })
}

#[cfg(test)]
mod tests;
