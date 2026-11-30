use crate::expressions::operand_owners::CohortOperandOwners;
use crate::source_state::TypedTrees;
use crate::source_state::deferred_refusals::DeferredRequest;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};
use crate::source_state::statement::{StatementNode, TransitionTargetNode};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::tables::{expression_table, expression_table_mut};
use crate::types::typing_queries::selected_construction_field_type;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

struct ConstructionCall {
    target: SymbolHandle,
    runtime_contract: Option<crate::source_state::callable_values::RuntimeCallableContractHandle>,
    static_arguments: Vec<StaticMachineArgument>,
    arguments: Vec<ExpressionHandle>,
}

#[cfg(test)]
pub(crate) fn prepare(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    expression_frontier: usize,
    machine_frontier: usize,
    completed_machines: &[SymbolHandle],
) -> Result<Vec<TypeReferenceHandle>, Diagnostic> {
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
) -> Result<Vec<TypeReferenceHandle>, Diagnostic> {
    let mut completed = cohort
        .completed_machines
        .iter()
        .map(|symbol| crate::lowerer::symbol_key(*symbol))
        .collect::<Vec<_>>();
    completed.sort_unstable();
    prepare_inner(
        source,
        program,
        cohort,
        cohort.typed_expressions,
        cohort.typed_machines,
        &completed,
        owners,
        final_pass,
    )
}

#[allow(clippy::too_many_arguments)]
fn prepare_inner(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    expression_frontier: usize,
    machine_frontier: usize,
    completed: &[(u32, u32)],
    owners: &mut CohortOperandOwners,
    final_pass: bool,
) -> Result<Vec<TypeReferenceHandle>, Diagnostic> {
    let mut destinations = Vec::<(ExpressionHandle, TypeReferenceHandle, SymbolHandle)>::new();
    let mut calls = Vec::new();
    let mut constructors = Vec::new();
    let mut result_calls = Vec::new();
    let mut inferred_locals = Vec::new();
    let mut unlanded = Vec::new();
    let mut pending_destinations = Vec::new();
    // Values this pass cannot land, each with the request its holder
    // carries instead (`defer_to_holders`).
    let mut deferred = Vec::<(ExpressionHandle, DeferredRequest)>::new();

    for (handle, expression) in program
        .expression_table
        .iter_expressions_from(expression_frontier + 1)
    {
        match expression {
            ExpressionNode::StructLiteral(_) => constructors.push(handle),
            ExpressionNode::Call(call) => {
                result_calls.push(handle);
                let arguments = program.expression_table.expression_handles(call.arguments);
                if let Some(definition) = program
                    .mathematical_definitions()
                    .iter()
                    .find(|definition| definition.symbol == call.target_symbol)
                {
                    let formals = program.mathematical_parameters(definition.parameters);
                    for (at, &argument) in arguments.iter().enumerate() {
                        if !needs_destination(program, argument) {
                            continue;
                        }
                        if definition.binders.is_empty()
                            && let Some(formal) = formals.get(at)
                            && program.mathematical_types.is_valid(formal.ty)
                            && let crate::source_state::mathematical::MathematicalType::Ordinary(ty) =
                                program.mathematical_type(formal.ty)
                            && program.contains_type_reference(*ty)
                        {
                            destinations.push((argument, *ty, definition.symbol));
                            continue;
                        }
                        // A mathematical call with a known result can be
                        // checked at the dependent formal by stage 05.
                        if !matches!(program.expression_table.expression(argument),
                            ExpressionNode::Call(actual)
                            if program.symbols.fixed_core_declaration_for_symbol(actual.target_symbol)
                                == Some(symbols::FixedCoreDeclaration::Identity)
                                || (program.symbols.symbols().nodes().is_valid(actual.target_symbol)
                                    && matches!(program.symbols.get(actual.target_symbol).kind,
                                        symbols::SymbolKind::MathematicalDefinition | symbols::SymbolKind::Proposition)))
                        {
                            deferred.push((argument, DeferredRequest::MathematicalCallDestination));
                        }
                    }
                    continue;
                }
                collect_call_destinations(
                    program,
                    call.target_symbol,
                    call.runtime_call.map(|binding| binding.contract),
                    &call.machine_arguments,
                    arguments,
                    &mut calls,
                );
            }
            _ => {}
        }
    }

    for (ordinal, machine) in program.machines().iter().enumerate() {
        if ordinal < machine_frontier
            && completed
                .binary_search(&crate::lowerer::symbol_key(machine.symbol))
                .is_err()
        {
            continue;
        }
        for owned in program.machine_owned_data(machine) {
            if owned.initial_value.is_valid() && owned.type_reference.is_valid() {
                destinations.push((owned.initial_value, owned.type_reference, machine.symbol));
            }
        }
        for state in program.machine_states(machine) {
            let state_result = state.statement_nodes.handles().last();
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
                            // One declared-place query supplies the exact
                            // constructor application. Bounds, access and
                            // establishment remain lowered judgments.
                            match assigned_place_type(program, state, assignment.target) {
                                Some(receiving) => {
                                    destinations.push((assignment.value, receiving, machine.symbol))
                                }
                                None => {
                                    pending_destinations.push(assignment.value);
                                    // A cast can determine the type of a generated local
                                    // between passes. Only the final lookup can refuse it.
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
                    StatementNode::Call(call) => collect_call_destinations(
                        program,
                        call.target_symbol,
                        call.runtime_call.map(|binding| binding.contract),
                        &call.machine_arguments,
                        program.statement_table.expression_handles(call.arguments),
                        &mut calls,
                    ),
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
                                        None,
                                        &[],
                                        program.statement_table.expression_handles(*arguments),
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

    // Operator selection can supply an initializer's type only after all
    // declarations are available. Publish each result in statement order
    // so later locals can read the type of an earlier operand.
    for (handle, machine, owner, initializer) in inferred_locals {
        if let Some(reference) =
            crate::types::typing_queries::declared_expression_type(program, owner, initializer)
            && let StatementNode::LocalData(local) = program.statement_table.statement_mut(handle)
        {
            local.type_reference = reference;
            owners.propagate_type_under(program, machine, reference);
        }
    }

    for (machine, source_span) in unlanded {
        program.record_deferred_refusal(
            machine,
            crate::source_state::deferred_refusals::DeferredRequest::AssignmentLiteralDestination,
            source_span,
        );
    }
    for call in calls {
        if !call.target.is_valid() && call.runtime_contract.is_none() {
            pending_destinations.extend(call.arguments);
            continue;
        }
        let binders = if let Some(contract) = call.runtime_contract {
            program
                .state_signature_type_parameters(
                    &program.runtime_callable_contracts.get(contract).signature,
                )
                .to_vec()
        } else {
            program.declaration_type_parameters(call.target).to_vec()
        };
        if binders.len() != call.static_arguments.len() {
            continue;
        }
        let mut substitutions = Vec::with_capacity(binders.len());
        for (binder, argument) in binders.iter().zip(&call.static_arguments) {
            let actual = program
                .static_operand_type_reference(argument)
                .map_err(Diagnostic::error)?;
            substitutions.push((binder.symbol, actual));
        }
        let parameters = if let Some(contract) = call.runtime_contract {
            Some(
                program.state_signature_parameters(
                    &program
                        .declared_callable_contract(contract)
                        .map_err(Diagnostic::error)?
                        .signature,
                ),
            )
        } else {
            crate::types::typing_queries::call_target_parameters(program, call.target)?
        };
        let Some(parameters) = parameters else {
            if let Some(argument) = call
                .arguments
                .iter()
                .find(|argument| needs_destination(program, **argument))
            {
                deferred.push((*argument, DeferredRequest::CallParameterSelection));
            }
            continue;
        };
        let required: Vec<_> = parameters
            .iter()
            .map(|parameter| parameter.type_reference)
            .collect();
        for (argument, reference) in call.arguments.into_iter().zip(required) {
            if !needs_destination(program, argument) {
                continue;
            }
            let reference = if !substitutions.is_empty() {
                program
                    .apply_callable_type(reference, &substitutions, &[], call.target)
                    .map_err(Diagnostic::error)?
            } else if callee_owns_nominal_lifetimes(program, reference, call.target) {
                let occurrence = program.type_reference_table.fresh_occurrence(reference);
                program
                    .type_reference_table
                    .retain_operand_lifetime_owner(occurrence, call.target)
                    .map_err(Diagnostic::error)?;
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
            // A child constructor may get its complete application from an
            // enclosing field. Land explicit receiving contexts first; querying
            // every child before its parent would discard that application.
            for value in constructors {
                let position = value.arena_index() as usize;
                if receiving
                    .contexts
                    .get(position)
                    .is_some_and(|contexts| !contexts.known.is_empty())
                {
                    continue;
                }
                let ExpressionNode::StructLiteral(literal) =
                    program.expression_table.expression(value).clone()
                else {
                    continue;
                };
                let known_application = [
                    program
                        .expression_table
                        .construction_required_type_reference(value),
                    program
                        .expression_table
                        .constructed_value_type_reference(value),
                    literal.application_type,
                ]
                .into_iter()
                .any(|reference| reference.is_valid());
                let monomorphic = program
                    .unique_data_definition_by_symbol(literal.type_symbol)
                    .is_some_and(|data| {
                        data.type_parameters.is_empty() && data.generic_instance.is_none()
                    });
                if !known_application && !monomorphic {
                    // Keep the unresolved constructor intact. The checked reader
                    // refuses it if demanded without an exact receiving tuple;
                    // its payload cannot infer a different application here.
                    continue;
                }
                let fields = program
                    .expression_table
                    .struct_fields(literal.fields)
                    .to_vec();
                for field in fields {
                    let Some(field_type) =
                        selected_field_type(program, value, &literal, field.field_symbol)
                    else {
                        receiving.unselected.push(value);
                        break;
                    };
                    receiving.land_one(program, field.value, field_type, literal.type_symbol)?;
                }
            }
            receiving.complete_unreceived_calls(program, &result_calls)?;
            (
                receiving.cast_destinations,
                receiving.unselected,
                receiving.mutated_expressions,
            )
        } else {
            (Vec::new(), Vec::new(), Vec::new())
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

/// The type a constructor's field is built at, or `None` when typing does
/// not select it. The usual reason is a constructor of generic data
/// applied at arguments: its fields have the types of that application,
/// which exists once the data is specialized, and typing specializes
/// nothing.
fn selected_field_type(
    program: &TypedTrees,
    constructor: ExpressionHandle,
    literal: &crate::source_state::expression::TableStructLiteral,
    field: SymbolHandle,
) -> Option<TypeReferenceHandle> {
    selected_construction_field_type(program, constructor, literal, field).ok()
}

/// Records each value this pass could not land on the declaration that
/// holds it, under the request that names why. This pass sees the
/// program with every bundled library, so a value in a declaration the
/// program never reaches must not stop the program; the value keeps the
/// form it was written with, and its declaration is refused where it is
/// demanded. One that no declaration owns has no reader to raise it and
/// refuses here.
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
    let mut carrier = declared;
    while let TypeReferenceNode::Constrained { base_type, .. } =
        program.type_reference_table.type_reference(carrier)
    {
        carrier = *base_type;
    }
    // A literal written through a reference binding is built at its
    // referent's type. A projected field instead replaces the value
    // stored there, including a reference descriptor. Slice views also
    // retain their descriptor type. This supplies only the constructor's
    // carrier; the assignment reader still checks write access and the
    // destination's complete qualification.
    let binding = matches!(program.expression_table.expression(target),
        ExpressionNode::Name(path)
            if program.expression_table.name_path_members(path.members).len() == 1);
    match program.type_reference_table.type_reference(carrier) {
        TypeReferenceNode::Reference { referee, .. }
            if binding
                && !matches!(
                    program.type_reference_table.type_reference(
                        program
                            .type_reference_table
                            .unconstrained_type_reference(*referee)
                    ),
                    TypeReferenceNode::Slice { .. }
                ) =>
        {
            Some(*referee)
        }
        _ => Some(declared),
    }
}

fn collect_call_destinations(
    program: &TypedTrees,
    target_symbol: SymbolHandle,
    runtime_contract: Option<crate::source_state::callable_values::RuntimeCallableContractHandle>,
    static_arguments: &[StaticMachineArgument],
    arguments: &[ExpressionHandle],
    calls: &mut Vec<ConstructionCall>,
) {
    // Compiler operations have their own operand rules, not a declared
    // machine parameter list. Their typing and admission checks still
    // validate the operands; asking here would reject embed(old(value))
    // before those checks can interpret its nested call.
    if program
        .symbols
        .builtin_function_for_symbol(target_symbol)
        .is_some()
    {
        return;
    }
    if !arguments
        .iter()
        .any(|argument| needs_destination(program, *argument))
    {
        return;
    }
    calls.push(ConstructionCall {
        target: target_symbol,
        runtime_contract,
        static_arguments: static_arguments.to_vec(),
        arguments: arguments.to_vec(),
    });
}

fn needs_destination(program: &TypedTrees, value: ExpressionHandle) -> bool {
    value.is_valid()
        && match program.expression_table.expression(value) {
            ExpressionNode::Name(_) => {
                crate::expressions::runtime_callables::named_value_needs_destination(program, value)
            }
            ExpressionNode::MachineValue(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::Call(_)
            | ExpressionNode::String(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Match(_) => true,
            // A block delivers its final value.
            ExpressionNode::Block(block) => needs_destination(program, block.tail),
            ExpressionNode::Cast(cast) => cast.form.entry().is_some(),
            _ => false,
        }
}

/// An array literal's receiving carrier and element type. This is the
/// common type-formation question for a possible call and a selected
/// constructor destination; it does not land elements or prove domains.
pub(crate) fn array_literal_destination(
    program: &TypedTrees,
    value: ExpressionHandle,
    mut destination: TypeReferenceHandle,
) -> Option<(TypeReferenceHandle, TypeReferenceHandle)> {
    if !program.expression_table.expression_is_valid(value)
        || !matches!(
            program.expression_table.expression(value),
            ExpressionNode::ArrayLiteral(_)
        )
    {
        return None;
    }
    for _ in 0..program.type_reference_table.type_reference_count() {
        if !program
            .type_reference_table
            .contains_type_reference(destination)
        {
            return None;
        }
        match program.type_reference_table.type_reference(destination) {
            TypeReferenceNode::Constrained { base_type, .. } => destination = *base_type,
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                return program
                    .type_reference_table
                    .contains_type_reference(*element_type)
                    .then_some((destination, *element_type));
            }
            _ => return None,
        }
    }
    None
}

#[derive(Default)]
struct ReceivingContexts {
    pending: bool,
    known: Vec<(TypeReferenceHandle, SymbolHandle)>,
}

struct DestinationPreparation<'a> {
    calls: crate::declarations::constructor_applications::CallResultSelections<'a>,
    cast_destinations: Vec<TypeReferenceHandle>,
    contexts: Vec<ReceivingContexts>,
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
            cast_destinations: Vec::new(),
            contexts: Vec::new(),
            unselected: Vec::new(),
            mutated_expressions: Vec::new(),
        }
    }
    fn mark_pending(&mut self, program: &TypedTrees, roots: &[ExpressionHandle]) {
        use crate::source_state::references::{TypedReferences, visit_expression};
        struct Pending<'a> {
            program: &'a TypedTrees,
            contexts: &'a mut Vec<ReceivingContexts>,
            seen: Vec<bool>,
        }
        impl Extend<SymbolHandle> for Pending<'_> {
            fn extend<T: IntoIterator<Item = SymbolHandle>>(&mut self, _: T) {}
        }
        impl TypedReferences for Pending<'_> {
            fn derived_declaration_references(&self) -> bool {
                false
            }
            fn expression(&mut self, value: ExpressionHandle) -> bool {
                let index = value.arena_index() as usize;
                if self.seen.len() <= index {
                    self.seen.resize(index + 1, false);
                }
                if std::mem::replace(&mut self.seen[index], true) {
                    return false;
                }
                if self.program.expression_table.call_node(value).is_some() {
                    if self.contexts.len() <= index {
                        self.contexts
                            .resize_with(index + 1, ReceivingContexts::default);
                    }
                    self.contexts[index].pending = true;
                }
                true
            }
        }
        let mut pending = Pending {
            program,
            contexts: &mut self.contexts,
            seen: Vec::new(),
        };
        for root in roots {
            visit_expression(program, &mut pending, *root);
        }
    }

    fn complete_unreceived_calls(
        &mut self,
        program: &mut TypedTrees,
        calls: &[ExpressionHandle],
    ) -> Result<(), Diagnostic> {
        // An explicit receiving occurrence can be pending while a cast on
        // its place settles. It is not an absent context: only genuinely
        // unreceived calls may request the default empty domain set.
        for value in calls {
            if !self
                .contexts
                .get(value.arena_index() as usize)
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
            ));
        }
        if !program
            .type_reference_table
            .contains_type_reference(destination)
        {
            return Err(Diagnostic::error(
                "constructor destination refers to a missing receiving type occurrence",
            ));
        }
        // A receiving occurrence includes its complete type handle and lexical
        // region owner. Revisit a different context, but do not walk the same
        // descendants again through another root or the constructor census.
        let position = value.arena_index() as usize;
        if self
            .contexts
            .get(position)
            .is_some_and(|contexts| contexts.known.contains(&(destination, lifetime_owner)))
        {
            return Ok(true);
        }
        let landed = self.land_destination(program, value, destination, lifetime_owner)?;
        if landed {
            if self.contexts.len() <= position {
                self.contexts
                    .resize_with(position + 1, ReceivingContexts::default);
            }
            self.contexts[position]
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
        crate::expressions::runtime_callables::reject_runtime_boundary_slot_view(
            program,
            value,
            destination,
            lifetime_owner,
        )?;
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
            return Ok(true);
        }
        if let Some(dispatch) = program.expression_table.match_node(value) {
            let arms = program.expression_table.match_arms(dispatch.arms).to_vec();
            let mut landed = true;
            for arm in arms {
                landed &= self.land_one(program, arm.value, destination, lifetime_owner)?;
            }
            return Ok(landed);
        }
        // An expected type supplies a literal's carrier, never its domains.
        // Retain the destination at the complete cast, not at its operand:
        // accounting still checks every written addition, keep and removal.
        if program
            .expression_table
            .cast_node(value)
            .is_some_and(|cast| cast.form.entry().is_some())
        {
            // Expression handles are dense. Keep lookup independent of the
            // number of casts in a compiler-sized source cohort.
            let index = value.arena_index() as usize;
            if self.cast_destinations.len() <= index {
                self.cast_destinations
                    .resize(index + 1, TypeReferenceHandle::invalid());
            }
            self.cast_destinations[index] = destination;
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
        if let ExpressionNode::StructLiteral(literal) =
            program.expression_table.expression(value).clone()
        {
            // A value index is a type argument like a `const` one: this
            // type-only landing names the application, and construction
            // still owes the declaration's `requires` at it.
            let exact_template = matches!(program.type_reference_table.type_reference(carrier),
        TypeReferenceNode::Generic { base_symbol, .. } if *base_symbol == literal.type_symbol);
            if !exact_template
                && program
                    .closed_data_constructor_definition(destination, literal.type_symbol)
                    .is_none()
            {
                return Ok(false);
            }
            let prior = expression_table(program).construction_required_type_reference(value);
            let carrier = if (!prior.is_valid() || !literal.application_type.is_valid())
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
                    .map_err(Diagnostic::error)?;
                occurrence
            } else {
                carrier
            };
            // Normalization is complete before landing. Reuse its exact view;
            // only a fresh receiving occurrence needs another metadata row.
            if program.data_application_definition(carrier).is_none() {
                typed_trees::data_applications::prepare(program, carrier)
                    .map_err(Diagnostic::error)?;
            }
            let mut mutated = false;
            if !prior.is_valid() {
                expression_table_mut(program)
                    .set_construction_required_type_reference(value, carrier);
                mutated = true;
            }
            if !literal.application_type.is_valid()
                && let ExpressionNode::StructLiteral(retained) =
                    expression_table_mut(program).expression_mut(value)
            {
                retained.application_type = carrier;
                mutated = true;
            }
            if mutated {
                self.mutated_expressions.push(value);
            }
            let fields = expression_table(program)
                .struct_fields(literal.fields)
                .to_vec();
            let mut landed = true;
            for field in fields {
                let Some(field_type) =
                    selected_field_type(program, value, &literal, field.field_symbol)
                else {
                    self.unselected.push(value);
                    return Ok(false);
                };
                landed &= self.land_one(program, field.value, field_type, literal.type_symbol)?;
            }
            return Ok(landed);
        }
        if let Some((_, element_type)) = array_literal_destination(program, value, carrier) {
            let ExpressionNode::ArrayLiteral(elements) = program.expression_table.expression(value)
            else {
                unreachable!("array destination belongs to its literal")
            };
            let elements = expression_table(program)
                .expression_handles(*elements)
                .to_vec();
            let mut landed = true;
            for element in elements {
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
mod tests {
    use super::*;

    #[test]
    fn ordinary_named_call_arguments_need_no_constructor_signature() {
        use crate::source_state::expression::{TableCallExpression, TableNamePath};
        use crate::source_symbols::{SymbolTableBuilder, builtin_function_symbols};
        use symbols::{BuiltinFunction, SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            builtin_function_symbols().into_iter().chain([
                (SymbolKind::Parameter, SymbolNameRef::Static("parameter")),
                (SymbolKind::Local, SymbolNameRef::Static("local")),
                (SymbolKind::Field, SymbolNameRef::Static("field")),
                (SymbolKind::Machine, SymbolNameRef::Static("needs_type")),
            ]),
        );
        let contextual = declarations.handles().last().unwrap();
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let intrinsic = program
            .symbols
            .builtin_function_symbol(BuiltinFunction::IntegerEmbed)
            .unwrap();
        let mut arguments = Vec::new();
        for (symbol, name) in
            declarations
                .handles()
                .skip(BuiltinFunction::COUNT)
                .zip(["parameter", "local", "field"])
        {
            let mut members = Default::default();
            program
                .expression_table
                .push_name_path_member(&mut members, name.into());
            let value = program
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    members,
                    symbol,
                    head_symbol: symbol,
                    ..Default::default()
                }));
            arguments.push(value);
            let operands = program.expression_table.insert_expression_handles([value]);
            program
                .expression_table
                .insert(ExpressionNode::Call(TableCallExpression {
                    target_symbol: intrinsic,
                    arguments: operands,
                    ..Default::default()
                }));
        }
        prepare(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut program,
            0,
            0,
            &[],
        )
        .expect("ordinary values keep their identity without a constructor destination");
        for argument in arguments {
            assert!(matches!(
                program.expression_table.expression(argument),
                ExpressionNode::Name(_)
            ));
            assert!(
                !program
                    .expression_table
                    .construction_required_type_reference(argument)
                    .is_valid()
            );
        }
        // A contextual production passed to an ordinary callable still
        // needs its authored telescope. Builtins use their own operand
        // rules, so they do not exercise a missing callable signature.
        let literal = program
            .expression_table
            .insert(ExpressionNode::String(b"value".to_vec().into()));
        let operands = program
            .expression_table
            .insert_expression_handles([literal]);
        program
            .expression_table
            .insert(ExpressionNode::Call(TableCallExpression {
                target_symbol: contextual,
                arguments: operands,
                ..Default::default()
            }));
        let error = prepare(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut program,
            0,
            0,
            &[],
        )
        .unwrap_err();
        assert!(
            error.message.contains("selected call parameter types"),
            "{error:?}"
        );
    }

    #[test]
    fn a_named_machine_argument_keeps_its_exact_callable_destination() {
        use crate::source_state::{
            callable_values::RuntimeCallableContract,
            expression::{TableCallExpression, TableNamePath},
            machine::Machine,
            signature::{StateParameter, StateSignature},
            state::State,
        };
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let machines = symbols.insert_children(
            root,
            [
                (SymbolKind::Machine, SymbolNameRef::Static("accept")),
                (SymbolKind::Machine, SymbolNameRef::Static("selected")),
            ],
        );
        let (accept, selected) = (machines.handle_at(0), machines.handle_at(1));
        let accept_children = symbols.insert_children(
            accept,
            [
                (SymbolKind::State, SymbolNameRef::Static("entry")),
                (SymbolKind::State, SymbolNameRef::Static("contract")),
            ],
        );
        let selected_state = symbols
            .insert_children(
                selected,
                [(SymbolKind::State, SymbolNameRef::Static("entry"))],
            )
            .handle_at(0);
        let states = [accept_children.handle_at(0), selected_state];
        let contract_symbol = accept_children.handle_at(1);
        let parameter = symbols
            .insert_children(
                states[0],
                [(SymbolKind::Parameter, SymbolNameRef::Static("step"))],
            )
            .handle_at(0);
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let unit = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let contract = program
            .runtime_callable_contracts
            .insert(RuntimeCallableContract {
                lexical_owner: accept,
                signature: StateSignature {
                    symbol: contract_symbol,
                    name: "contract".into(),
                    return_type: unit,
                    ..Default::default()
                },
                ..Default::default()
            });
        let expected = program
            .type_reference_table
            .insert(TypeReferenceNode::Callable { contract });
        let parameters = program.state_parameters.insert_many([StateParameter {
            symbol: parameter,
            name: "step".into(),
            type_reference: expected,
            ..Default::default()
        }]);
        for (position, machine) in [accept, selected].into_iter().enumerate() {
            let state = program.machine_states.insert_many([State {
                symbol: states[position],
                name: "entry".into(),
                parameters: if position == 0 {
                    parameters
                } else {
                    Default::default()
                },
                return_type: unit,
                ..Default::default()
            }]);
            program.push_machine(Machine {
                symbol: machine,
                name: if position == 0 {
                    "accept".into()
                } else {
                    "selected".into()
                },
                states: state,
                ..Default::default()
            });
        }
        let mut members = Default::default();
        program
            .expression_table
            .push_name_path_member(&mut members, "selected".into());
        let argument = program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members,
                symbol: selected,
                head_symbol: selected,
                ..Default::default()
            }));
        let operands = program
            .expression_table
            .insert_expression_handles([argument]);
        program
            .expression_table
            .insert(ExpressionNode::Call(TableCallExpression {
                target_symbol: accept,
                arguments: operands,
                ..Default::default()
            }));
        prepare(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut program,
            0,
            0,
            &[],
        )
        .unwrap();
        let ExpressionNode::MachineValue(value) = program.expression_table.expression(argument)
        else {
            panic!("named code lost its contextual callable construction");
        };
        assert_eq!(value.type_reference, expected);
        assert_eq!(value.selected.symbol, states[1]);
        assert_eq!(
            program
                .expression_table
                .static_machine_application(value.application)
                .registration_operation,
            selected
        );
        assert_eq!(
            program
                .expression_table
                .construction_required_type_reference(argument),
            expected
        );
        assert_eq!(
            program
                .runtime_callable_contracts
                .get(contract)
                .signature
                .symbol,
            contract_symbol
        );
    }

    #[test]
    fn assignment_receivers_preserve_declared_types_without_inventing_unknown_types() {
        use crate::source_state::{
            data::DataDefinition,
            expression::{TableNamePath, TableStructLiteral},
            machine::Machine,
            signature::StateParameter,
            state::State,
            statement::TableAssignment,
        };
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let data = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Record"));
        let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("owner"));
        let state = symbols
            .insert_children(owner, [(SymbolKind::State, SymbolNameRef::Static("entry"))])
            .handles()
            .next()
            .unwrap();
        let formal = symbols
            .insert_children(
                state,
                [(SymbolKind::Parameter, SymbolNameRef::Static("target"))],
            )
            .handles()
            .next()
            .unwrap();
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        program.push_data_definition(DataDefinition {
            symbol: data,
            name: "Record".into(),
            ..Default::default()
        });
        let declared = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: data,
                name: "Record".into(),
            });
        program
            .type_reference_table
            .retain_operand_lifetime_owner(declared, state)
            .expect("the formal's declared type retains its actual state scope");
        let parameters = program.state_parameters.insert_many([StateParameter {
            symbol: formal,
            name: "target".into(),
            type_reference: declared,
            is_mutable: true,
            ..Default::default()
        }]);
        let mut names = Default::default();
        program
            .expression_table
            .push_name_path_member(&mut names, "target".into());
        let target = program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: names,
                head_symbol: formal,
                symbol: formal,
                ..Default::default()
            }));
        let mut missing_names = Default::default();
        program
            .expression_table
            .push_name_path_member(&mut missing_names, "missing".into());
        let missing = program
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath {
                members: missing_names,
                ..Default::default()
            }));
        let mut literal = || {
            program
                .expression_table
                .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                    type_symbol: data,
                    type_name: "Record".into(),
                    ..Default::default()
                }))
        };
        let value = literal();
        let unknown_value = literal();
        let body = program.statement_table.insert_statements([
            StatementNode::Assignment(TableAssignment { target, value }),
            StatementNode::Assignment(TableAssignment {
                target: missing,
                value: unknown_value,
            }),
        ]);
        let states = program.machine_states.insert_many([State {
            symbol: state,
            name: "entry".into(),
            parameters,
            statement_nodes: body,
            ..Default::default()
        }]);
        program.push_machine(Machine {
            symbol: owner,
            name: "owner".into(),
            states,
            ..Default::default()
        });

        prepare(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut program,
            0,
            0,
            &[],
        )
        .expect("retaining source destinations grants no assignment verdict");
        let statements = program.statement_table.statements(body);
        let StatementNode::Assignment(known) = statements[0] else {
            panic!("known assignment changed kind");
        };
        let StatementNode::Assignment(unknown) = statements[1] else {
            panic!("unknown assignment changed kind");
        };
        assert_eq!((known.target, known.value), (target, value));
        assert_eq!(
            crate::types::typing_queries::declared_place_type(
                &program,
                &program.machine_states(&program.machines()[0])[0],
                target
            )
            .unwrap(),
            declared
        );
        assert_eq!((unknown.target, unknown.value), (missing, unknown_value));
        assert!(
            !program
                .expression_table
                .construction_required_type_reference(unknown.value)
                .is_valid(),
            "an unresolved destination must not invent its constructor application"
        );
        assert_eq!(
            program
                .deferred_refusal(owner)
                .map(|refusal| refusal.request),
            Some(crate::source_state::deferred_refusals::DeferredRequest::AssignmentLiteralDestination),
            "the unresolved destination remains its owner's unserved request"
        );
        let ExpressionNode::StructLiteral(literal) = program.expression_table.expression(value)
        else {
            panic!("source constructor changed kind");
        };
        assert_eq!(literal.application_type, declared);
        assert_eq!(
            program
                .type_reference_table
                .operand_lifetime_owner(literal.application_type),
            state,
            "constructor landing preserves the supplying formal's lifetime scope"
        );
        assert_eq!(
            program
                .expression_table
                .construction_required_type_reference(value),
            declared
        );
    }

    #[test]
    fn an_assigned_literal_lands_on_its_binding_or_refuses_its_own_machine() {
        use crate::source_state::deferred_refusals::DeferredRequest;
        use crate::source_state::expression::{TableNamePath, TableStructLiteral};
        use crate::source_state::machine::{Machine, MachineBodyStatus};
        use crate::source_state::statement::{TableAssignment, TableLocalData};
        use crate::source_state::{
            data::{DataDefinition, DataField, DataMember},
            state::State,
        };
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (SymbolKind::Data, SymbolNameRef::Static("Record")),
                (SymbolKind::Machine, SymbolNameRef::Static("writer")),
            ],
        );
        let (data, writer) = (declarations.handle_at(0), declarations.handle_at(1));
        let field = symbols
            .insert_children(
                data,
                [(SymbolKind::Field, SymbolNameRef::Static("reference"))],
            )
            .handle_at(0);
        let inner = symbols.insert_children(
            writer,
            [
                (SymbolKind::State, SymbolNameRef::Static("run")),
                (SymbolKind::Local, SymbolNameRef::Static("owned")),
                (SymbolKind::Local, SymbolNameRef::Static("borrowed")),
            ],
        );
        let [state, owned, borrowed] = [0, 1, 2].map(|position| inner.handle_at(position));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let record = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: data,
                name: "Record".into(),
            });
        let reference = program
            .type_reference_table
            .insert(TypeReferenceNode::Reference {
                referee: record,
                access: language_core::ReferenceAccess::Mutable,
                lifetime: None,
            });
        let members = program
            .data_members
            .insert_many([DataMember::Field(DataField {
                symbol: field,
                name: "reference".into(),
                type_reference: reference,
                ..Default::default()
            })]);
        program.push_data_definition(DataDefinition {
            symbol: data,
            name: "Record".into(),
            members,
            ..Default::default()
        });
        let name = |program: &mut TypedTrees, symbol, spelled: &[&'static str]| {
            let mut members = Default::default();
            for member in spelled {
                program.expression_table.push_name_path_member(
                    &mut members,
                    crate::source_state::name::Identifier::generated(*member),
                );
            }
            program
                .expression_table
                .insert(ExpressionNode::Name(TableNamePath {
                    members,
                    symbol,
                    head_symbol: symbol,
                    ..Default::default()
                }))
        };
        let literal = |program: &mut TypedTrees| {
            program
                .expression_table
                .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                    type_symbol: data,
                    type_name: "Record".into(),
                    ..Default::default()
                }))
        };
        let local = |symbol, type_reference| {
            StatementNode::LocalData(TableLocalData {
                symbol,
                type_reference,
                ..Default::default()
            })
        };
        let target = name(&mut program, owned, &["owned"]);
        let value = literal(&mut program);
        let statement_nodes = program.statement_table.insert_statements([
            local(owned, record),
            local(borrowed, reference),
            StatementNode::Assignment(TableAssignment { target, value }),
        ]);
        let states = program.machine_states.insert_many([State {
            symbol: state,
            statement_nodes,
            ..Default::default()
        }]);
        program.push_machine(Machine {
            symbol: writer,
            states,
            body_is_present: true,
            body_status: MachineBodyStatus::Complete,
            ..Default::default()
        });

        // Both the owned binding and the reference's referent receive a
        // Record. Landing retains the writer's lifetime scope on the
        // literal's own type occurrence.
        for place in [target, name(&mut program, borrowed, &["borrowed"])] {
            let mut landed = program.clone();
            let handle = statement_nodes.handles().last().unwrap();
            let StatementNode::Assignment(assignment) =
                landed.statement_table.statement_mut(handle)
            else {
                panic!("assignment")
            };
            assignment.target = place;
            prepare(
                &crate::source_resolved::SymbolResolvedTrees::default(),
                &mut landed,
                0,
                0,
                &[],
            )
            .unwrap();
            assert!(landed.deferred_refusals.is_empty());
            let required = landed
                .expression_table
                .construction_required_type_reference(value);
            assert!(required.is_valid());
            assert_eq!(
                landed.type_reference_table.type_reference(required),
                landed.type_reference_table.type_reference(record)
            );
            assert_eq!(
                landed.type_reference_table.operand_lifetime_owner(required),
                writer
            );
        }

        // A field holding a reference receives that descriptor, rather
        // than a Record written through it. The plain binding above is
        // the operation that crosses the reference.
        let field = name(&mut program, owned, &["owned", "reference"]);
        assert_eq!(
            assigned_place_type(
                &program,
                &program.machine_states(&program.machines()[0])[0],
                field
            ),
            Some(reference)
        );

        // An unknown field still has no receiving type. Refuse only
        // the declaration holding that assignment.
        let place = name(&mut program, owned, &["owned", "field"]);
        let mut unlanded = program.clone();
        let handle = statement_nodes.handles().last().unwrap();
        let StatementNode::Assignment(assignment) = unlanded.statement_table.statement_mut(handle)
        else {
            panic!("assignment")
        };
        assignment.target = place;
        prepare(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut unlanded,
            0,
            0,
            &[],
        )
        .unwrap();
        assert_eq!(
            unlanded
                .deferred_refusal(writer)
                .map(|refusal| refusal.request),
            Some(DeferredRequest::AssignmentLiteralDestination)
        );
        assert!(
            !unlanded
                .expression_table
                .construction_required_type_reference(value)
                .is_valid()
        );
    }

    #[test]
    fn a_constructor_with_an_unselected_field_refuses_its_own_machine() {
        use crate::source_state::data::{DataDefinition, DataField, DataMember};
        use crate::source_state::deferred_refusals::DeferredRequest;
        use crate::source_state::expression::{TableStructLiteral, TableStructLiteralField};
        use crate::source_state::machine::{Machine, MachineBodyStatus};
        use crate::source_state::state::State;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (SymbolKind::Data, SymbolNameRef::Static("Record")),
                (SymbolKind::Data, SymbolNameRef::Static("Other")),
                (SymbolKind::Machine, SymbolNameRef::Static("builder")),
            ],
        );
        let [record, other, builder] = [0, 1, 2].map(|position| declarations.handle_at(position));
        let [own_field, foreign_field] = [record, other].map(|data| {
            symbols
                .insert_children(data, [(SymbolKind::Field, SymbolNameRef::Static("a"))])
                .handle_at(0)
        });
        let state = symbols
            .insert_children(builder, [(SymbolKind::State, SymbolNameRef::Static("run"))])
            .handle_at(0);
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        for (symbol, name, field) in [
            (record, "Record", own_field),
            (other, "Other", foreign_field),
        ] {
            let members = program
                .tables
                .data_members
                .insert_many([DataMember::Field(DataField {
                    symbol: field,
                    name: "a".into(),
                    ..Default::default()
                })]);
            program.push_data_definition(DataDefinition {
                symbol,
                name: name.into(),
                members,
                ..Default::default()
            });
        }
        let payload = program
            .expression_table
            .insert(ExpressionNode::Boolean(true));
        let constructor = |program: &mut TypedTrees, field_symbol| {
            let fields = program
                .expression_table
                .insert_struct_fields([TableStructLiteralField {
                    name: "a".into(),
                    field_symbol,
                    value: payload,
                }]);
            program
                .expression_table
                .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                    type_symbol: record,
                    type_name: "Record".into(),
                    fields,
                    ..Default::default()
                }))
        };
        let build = |program: &TypedTrees, field_symbol| {
            let mut program = program.clone();
            let value = constructor(&mut program, field_symbol);
            let statement_nodes = program
                .statement_table
                .insert_statements([StatementNode::Expression(value)]);
            let states = program.machine_states.insert_many([State {
                symbol: state,
                statement_nodes,
                ..Default::default()
            }]);
            program.push_machine(Machine {
                symbol: builder,
                states,
                body_is_present: true,
                body_status: MachineBodyStatus::Complete,
                ..Default::default()
            });
            prepare(
                &crate::source_resolved::SymbolResolvedTrees::default(),
                &mut program,
                0,
                0,
                &[],
            )
            .unwrap();
            program
        };
        // `Record { a: true }` names a field of the record it builds.
        assert!(build(&program, own_field).deferred_refusals.is_empty());
        // The twin names a field typing cannot place in that record. The
        // machine holding the constructor is refused, not the program.
        let refused = build(&program, foreign_field);
        assert_eq!(
            refused
                .deferred_refusal(builder)
                .map(|refusal| refusal.request),
            Some(DeferredRequest::ConstructorFieldSelection)
        );
        assert_eq!(refused.deferred_refusals.len(), 1);
    }

    #[test]
    fn a_call_typing_cannot_build_an_argument_for_refuses_its_own_machine() {
        use crate::source_state::expression::TableCallExpression;
        use crate::source_state::machine::{Machine, MachineBodyStatus};
        use crate::source_state::mathematical::MathematicalDefinition;
        use crate::source_state::state::State;
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            crate::source_symbols::builtin_type_symbols()
                .into_iter()
                .chain(crate::source_symbols::builtin_function_symbols())
                .chain([
                    (SymbolKind::Machine, SymbolNameRef::Static("caller")),
                    (SymbolKind::Machine, SymbolNameRef::Static("callee")),
                    (SymbolKind::Machine, SymbolNameRef::Static("bystander")),
                    (
                        SymbolKind::MathematicalDefinition,
                        SymbolNameRef::Static("measure"),
                    ),
                    (SymbolKind::Module, SymbolNameRef::Static("foreign")),
                ]),
        );
        let offset = symbols::BUILTIN_TYPE_COUNT + symbols::BuiltinFunction::COUNT;
        let [caller, callee, bystander, measure, foreign] = [0, 1, 2, 3, 4]
            .map(|position| declarations.handle_at(u32::try_from(offset + position).unwrap()));
        let same_spelling = symbols
            .insert_children(
                foreign,
                [(SymbolKind::Machine, SymbolNameRef::Static("embed"))],
            )
            .start();
        let [run, entry, idle] =
            [(caller, "run"), (callee, "entry"), (bystander, "idle")].map(|(machine, name)| {
                symbols
                    .insert_children(machine, [(SymbolKind::State, SymbolNameRef::Static(name))])
                    .handle_at(0)
            });
        let mut base = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        base.push_mathematical_definition(MathematicalDefinition {
            symbol: measure,
            ..Default::default()
        });
        let idle_states = base.machine_states.insert_many([State {
            symbol: idle,
            ..Default::default()
        }]);
        base.push_machine(Machine {
            symbol: bystander,
            states: idle_states,
            body_is_present: true,
            body_status: MachineBodyStatus::Complete,
            ..Default::default()
        });

        // `caller` evaluates `target(argument)`; `callee` has its entry
        // state only when `callee_has_state`.
        let build = |target: SymbolHandle, argument: ExpressionNode, callee_has_state| {
            let mut program = base.clone();
            let argument = program.expression_table.insert(argument);
            let arguments = program
                .expression_table
                .insert_expression_handles([argument]);
            let call = program
                .expression_table
                .insert(ExpressionNode::Call(TableCallExpression {
                    runtime_call: None,
                    authored_call_selection: None,
                    authored_call_binding: None,
                    build_selection: Default::default(),
                    authored_machine_application: Default::default(),
                    exact_coercion_target: Default::default(),
                    requirement_application: Default::default(),
                    receiver: Default::default(),
                    target_symbol: target,
                    static_machine_parameter: Default::default(),
                    callback_result_relation: Default::default(),
                    target: Default::default(),
                    static_requirement_dispatch: None,
                    machine_arguments: Box::default(),
                    quotient_operation: None,
                    private_layout_operation: None,
                    installed_interrupt_operation: None,
                    layout_query: None,
                    native_code_layout: None,
                    arguments,
                    evidence_arguments: Box::default(),
                    operational_acknowledgement: Default::default(),
                }));
            let statement_nodes = program
                .statement_table
                .insert_statements([StatementNode::Expression(call)]);
            let states = program.machine_states.insert_many([State {
                symbol: run,
                statement_nodes,
                ..Default::default()
            }]);
            program.push_machine(Machine {
                symbol: caller,
                states,
                body_is_present: true,
                body_status: MachineBodyStatus::Complete,
                ..Default::default()
            });
            let callee_states = if callee_has_state {
                program.machine_states.insert_many([State {
                    symbol: entry,
                    ..Default::default()
                }])
            } else {
                Default::default()
            };
            program.push_machine(Machine {
                symbol: callee,
                states: callee_states,
                body_is_present: true,
                body_status: MachineBodyStatus::Complete,
                ..Default::default()
            });
            prepare(
                &crate::source_resolved::SymbolResolvedTrees::default(),
                &mut program,
                0,
                0,
                &[],
            )
            .expect("an unlanded argument refuses its declaration, not the program");
            program
        };
        let array = || ExpressionNode::ArrayLiteral(Default::default());
        // This pass does not invent a machine signature for a compiler
        // operation. Its own reader still decides operand type and arity;
        // an ordinary callee without a state remains refused below.
        let embed = base
            .symbols
            .builtin_function_symbol(symbols::BuiltinFunction::IntegerEmbed)
            .unwrap();
        assert!(build(embed, array(), false).deferred_refusals.is_empty());
        assert_eq!(
            build(same_spelling, array(), false)
                .deferred_refusal(caller)
                .map(|refusal| refusal.request),
            Some(DeferredRequest::CallParameterSelection),
            "a same-spelled ordinary declaration still needs its actual parameters",
        );

        // The callee's entry state selects its parameters: nothing is
        // deferred. The twin's callee has no state to select them from,
        // so the machine holding the call carries the refusal and no
        // other declaration does.
        assert!(build(callee, array(), true).deferred_refusals.is_empty());
        let unselected = build(callee, array(), false);
        assert_eq!(
            unselected
                .deferred_refusal(caller)
                .map(|refusal| refusal.request),
            Some(DeferredRequest::CallParameterSelection)
        );
        assert_eq!(unselected.deferred_refusals.len(), 1);
        assert!(unselected.deferred_refusal(bystander).is_none());

        // A mathematical call with a scalar argument needs no receiving
        // type; the twin passes an array literal, which no pass builds
        // at a mathematical parameter.
        assert!(
            build(measure, ExpressionNode::Boolean(true), true)
                .deferred_refusals
                .is_empty()
        );
        let mathematical = build(measure, array(), true);
        assert_eq!(
            mathematical
                .deferred_refusal(caller)
                .map(|refusal| refusal.request),
            Some(DeferredRequest::MathematicalCallDestination)
        );
        assert_eq!(mathematical.deferred_refusals.len(), 1);
    }

    #[test]
    fn pending_call_result_context_waits_for_the_actual_receiving_type() {
        use crate::source_state::deferred_refusals::DeferredRequest;
        let mut program = crate::qualified_operator_home_tests::checked(&[
            ("kit/only.omg", "public machine only() -> u32 in Saturating { 0u32 }"),
            ("client.omg", "use kit/only.omg as kit; machine pending() { let selected: u32 in Saturating = |kit|::only(); }"),
        ]).unwrap();
        let (value, target) = program
            .expression_table
            .expression_entries()
            .find_map(|(value, node)| {
                let ExpressionNode::Call(call) = node else {
                    return None;
                };
                call.target
                    .as_str()
                    .ends_with("only")
                    .then_some((value, call.target_symbol))
            })
            .unwrap();
        let machine = program.machine_by_own_or_state_symbol(target).unwrap();
        let expected = program.machine_states(machine)[0].return_type;
        let owner = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "pending")
            .unwrap()
            .symbol;
        let source = crate::source_resolved::SymbolResolvedTrees::default();
        assert_eq!(
            program.normalized_result_dispatch_set(expected).identity(),
            "arithmetic:Saturating"
        );
        let mut absent = program.clone();
        let absent_owners = crate::expressions::operand_owners::CohortOperandOwners::full(&absent);
        let mut absent_context = DestinationPreparation::new(&source, &absent_owners);
        absent_context
            .complete_unreceived_calls(&mut absent, &[value])
            .unwrap();
        assert!(
            absent
                .deferred_refusals
                .iter()
                .any(|row| row.request == DeferredRequest::CallResultDomainMismatch),
            "call {:?}; selected {:?}; owners {:?}",
            program.expression_table.call_node(value),
            program.symbols.get(target),
            crate::source_state::references::collect_program_operand_owners(&program)
                .expression_owners(value)
                .collect::<Vec<_>>()
        );
        let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
        let mut receiving = DestinationPreparation::new(&source, &owners);
        receiving.mark_pending(&program, &[value]);
        receiving
            .complete_unreceived_calls(&mut program, &[value])
            .unwrap();
        receiving
            .land_one(&mut program, value, expected, owner)
            .unwrap();
        assert!(
            !program
                .deferred_refusals
                .iter()
                .any(|row| row.request == DeferredRequest::CallResultDomainMismatch)
        );
    }

    #[test]
    fn deferred_destinations_do_not_complete_or_hide_expression_identity() {
        use crate::source_state::{data::DataDefinition, expression::TableStructLiteral};
        use crate::source_symbols::SymbolTableBuilder;
        use symbols::{SymbolKind, SymbolNameRef};

        let mut symbols = SymbolTableBuilder::default();
        let data = symbols.insert_root(SymbolKind::Data, SymbolNameRef::Static("Record"));
        let owner = symbols.insert_root(SymbolKind::Machine, SymbolNameRef::Static("owner"));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        program.push_data_definition(DataDefinition {
            symbol: data,
            name: "Record".into(),
            ..Default::default()
        });
        let value = program
            .expression_table
            .insert(ExpressionNode::StructLiteral(TableStructLiteral {
                type_symbol: data,
                type_name: "Record".into(),
                ..Default::default()
            }));
        let unrelated = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let exact = program
            .type_reference_table
            .insert(TypeReferenceNode::Named {
                symbol: data,
                name: "Record".into(),
            });
        let source = crate::source_resolved::SymbolResolvedTrees::default();
        let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
        let mut receiving = DestinationPreparation::new(&source, &owners);
        assert!(
            !receiving
                .land_one(&mut program, value, unrelated, owner,)
                .unwrap()
        );
        assert!(
            receiving.contexts.is_empty(),
            "a deferred constructor stays eligible for the census"
        );
        assert!(
            receiving
                .land_one(&mut program, value, exact, owner,)
                .unwrap()
        );
        assert!(
            receiving
                .land_one(&mut program, value, exact, owner,)
                .unwrap()
        );
        assert_eq!(
            receiving.contexts[value.arena_index() as usize].known,
            [(exact, owner)]
        );
        assert!(
            receiving
                .land_one(&mut program, value, exact, data,)
                .unwrap()
        );
        assert_eq!(
            receiving.contexts[value.arena_index() as usize].known,
            [(exact, owner), (exact, data)]
        );

        let stale = ExpressionHandle::from_parts(value.arena_index(), value.generation() + 1);
        let error = receiving
            .land_one(&mut program, stale, exact, owner)
            .unwrap_err();
        assert!(
            error.message.contains("missing expression occurrence"),
            "{error:?}"
        );
        let stale_type =
            TypeReferenceHandle::from_parts(exact.arena_index(), exact.generation() + 1);
        let error = receiving
            .land_one(&mut program, value, stale_type, owner)
            .unwrap_err();
        assert!(
            error.message.contains("missing receiving type occurrence"),
            "{error:?}"
        );
    }
}
