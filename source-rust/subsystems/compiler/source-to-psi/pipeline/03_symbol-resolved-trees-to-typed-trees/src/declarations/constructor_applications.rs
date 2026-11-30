//! Constructed values retain the types their payloads determine. Ordinary
//! calls select the expected result-domain set, then match declared inputs.
//! This forms types and selections; the lowered checker still judges fields,
//! argument admission, generic eligibility and declaration requirements.

mod operand_types;
mod package;

use operand_types::unify;

use crate::declaration_selection::AuthoredDeclarationSelectionKind;
use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, StaticMachineArgument, TableBorrowExpression,
};
use crate::source_state::name::Identifier;
use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
use crate::source_state::{TypedTrees, data::TypeParameterKind};
use diagnostics::Diagnostic;
use symbols::{BuiltinTypeAtom, SymbolHandle};

#[cfg(test)]
pub(crate) fn prepare(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    frontier: usize,
) -> Result<(), Diagnostic> {
    let cohort = crate::lowerer::TypingCohort::for_expressions(frontier);
    let mut owners = crate::expressions::operand_owners::CohortOperandOwners::full(program);
    prepare_in_cohort(source, program, &cohort, &mut owners)
}

pub(crate) fn prepare_in_cohort(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    owners: &mut crate::expressions::operand_owners::CohortOperandOwners,
) -> Result<(), Diagnostic> {
    let frontier = cohort.typed_expressions;
    let expressions: Vec<_> = program
        .expression_table
        .iter_expressions_from(frontier + 1)
        .map(|(handle, _)| handle)
        .collect();
    let mut packages = Vec::new();
    let mut mutated_expressions = Vec::new();
    for expression in expressions {
        if let ExpressionNode::StructLiteral(literal) =
            program.expression_table.expression(expression)
            && let Some(data) = program.unique_data_definition_by_symbol(literal.type_symbol)
            && !data.package_parameters.is_empty()
        {
            packages.push(expression);
        }
        infer_recording(
            program,
            expression,
            &mut Vec::new(),
            &mut mutated_expressions,
        )?;
        let needs_owner = match program.expression_table.expression(expression) {
            ExpressionNode::Borrow(_) | ExpressionNode::Call(_) => true,
            ExpressionNode::Cast(cast) => cast.form.is_recast(),
            ExpressionNode::Indexed(indexed) => {
                program.expression_table.range_node(indexed.index).is_some()
            }
            _ => false,
        };
        if !needs_owner {
            continue;
        }
        owners.ensure(program, cohort);
        let Some(caller) = expression_owner(program, owners, expression) else {
            continue;
        };
        if let ExpressionNode::Cast(cast) = program.expression_table.expression(expression)
            && let Some(access) = cast.form.recast_access()
        {
            // A recast forms its written reference even without a destination.
            // Keep the occurrence and its lexical lifetime owner just as for
            // an explicit borrow; lowering must not invent its result type.
            let referent = cast.target_type;
            // A projected view still borrows storage from the enclosing place.
            // Keep its type so the layout policy can run before the checker
            // asks for the field offset, alignment and extent.
            let mut root = cast.value;
            while program.expression_table.expression_is_valid(root) {
                root = match program.expression_table.expression(root) {
                    ExpressionNode::Borrow(borrow) => borrow.target,
                    ExpressionNode::Member(member) => member.receiver,
                    ExpressionNode::Indexed(index) => index.collection,
                    _ => break,
                };
            }
            if let Some(storage) =
                crate::types::typing_queries::declared_expression_type(program, caller, root)
                && let ExpressionNode::Cast(row) =
                    program.expression_table.expression_mut(expression)
            {
                row.recast_storage_type = storage;
            }
            let reference = reference_formation_type(program, referent, access);
            program
                .type_reference_table
                .retain_operand_lifetime_owner(reference, caller)
                .map_err(Diagnostic::error)?;
            program
                .expression_table
                .set_constructed_value_type_reference(expression, reference);
            mutated_expressions.push(expression);
            continue;
        }

        if let ExpressionNode::Indexed(indexed) = program.expression_table.expression(expression) {
            let collection = indexed.collection;
            let Some(collection) = crate::types::typing_queries::DeclaredExpressionTypes::default()
                .get(program, caller, collection)
            else {
                continue;
            };
            if retain_builtin_range_type(program, caller, expression, collection)? {
                mutated_expressions.push(expression);
            }
            continue;
        }
        if let Some(borrow) = program
            .expression_table
            .borrow_expression(expression)
            .copied()
        {
            if retain_borrow_type(
                program,
                caller,
                expression,
                borrow,
                &mut mutated_expressions,
            )? {
                mutated_expressions.push(expression);
            }
            continue;
        }
        let Some(mut input) = CallInput::expression(program, expression, None) else {
            continue;
        };
        let previous = (input.target, input.application);
        let application = infer_call(program, &mut input, caller, &mut mutated_expressions)?;
        if application.is_some() || input.target != previous.0 {
            mutated_expressions.push(expression);
        }
        if input.target == previous.0 && application.is_none_or(|next| next == previous.1) {
            continue;
        }
        if let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) {
            call.target_symbol = input.target;
            if let Some(application) = application {
                call.authored_machine_application = application;
            }
        }
    }
    // Operand types (including fresh borrows) are now available, before the
    // receiving field types are used to select or check callable values.
    for literal in packages {
        package::construct(program, literal)?;
        mutated_expressions.push(literal);
    }
    owners.propagate_expressions(program, mutated_expressions);
    let mut statements = Vec::new();
    let mut terminal_calls = Vec::new();
    for (ordinal, machine) in program.machines().iter().enumerate() {
        if !cohort.owns_machine(ordinal, machine.symbol) {
            continue;
        }
        for state in program.machine_states(machine) {
            for handle in state.statement_nodes.handles() {
                match program.statement_table.statement(handle) {
                    crate::source_state::statement::StatementNode::Call(call) => {
                        statements.push((
                            machine.symbol,
                            handle,
                            CallInput {
                                target: call.target_symbol,
                                name: call.target.clone(),
                                application: call.authored_machine_application,
                                explicit: !call.machine_arguments.is_empty(),
                                ordinary: call.receiver.is_empty()
                                    && !call.static_machine_parameter.is_valid()
                                    && call.static_requirement_dispatch.is_none()
                                    && call.installed_interrupt_operation.is_none()
                                    && call.machine_arguments.is_empty()
                                    && call.evidence_arguments.is_empty(),
                                selection: call.authored_call_selection,
                                source_span: call.source_span,
                                expected_result: None,
                                binding: None,
                                arguments: program
                                    .statement_table
                                    .expression_handles(call.arguments)
                                    .to_vec(),
                            },
                        ));
                    }
                    crate::source_state::statement::StatementNode::Transition(transition) => {
                        for target_handle in transition.targets() {
                            let crate::source_state::statement::TransitionTargetNode::Named {
                                path,
                                static_machine_parameter,
                                arguments,
                                evidence_arguments,
                                source_span,
                                authored_call_selection,
                                ..
                            } = program.statement_table.transition_target(target_handle)
                            else {
                                continue;
                            };
                            let [name] = program.statement_table.name_path_members(path.members)
                            else {
                                continue;
                            };
                            terminal_calls.push((
                                machine.symbol,
                                target_handle,
                                CallInput {
                                    target: path.symbol,
                                    name: name.clone(),
                                    application: Default::default(),
                                    explicit: false,
                                    ordinary: !path.receiver_symbol.is_valid()
                                        && !static_machine_parameter.is_valid()
                                        && evidence_arguments.is_empty(),
                                    selection: *authored_call_selection,
                                    source_span: *source_span,
                                    expected_result: state
                                        .return_type
                                        .is_valid()
                                        .then_some(state.return_type),
                                    binding: None,
                                    arguments: program
                                        .statement_table
                                        .expression_handles(*arguments)
                                        .to_vec(),
                                },
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    let mut statement_mutated = Vec::new();
    for (caller, handle, mut input) in statements {
        let previous = (input.target, input.application);
        select_call(source, program, &mut input, caller, &mut statement_mutated)?;
        let application = infer_call(program, &mut input, caller, &mut statement_mutated)?;
        let changed = application.is_some() || input.target != previous.0;
        if (input.target != previous.0 || application.is_some_and(|next| next != previous.1))
            && let Some(call) = program.statement_table.call_mut(handle)
        {
            call.target_symbol = input.target;
            if let Some(application) = application {
                call.authored_machine_application = application;
            }
        }
        if changed {
            owners.propagate_statement_under(
                program,
                caller,
                program.statement_table.statement(handle),
            );
        }
    }
    for (caller, handle, mut input) in terminal_calls {
        let original = input.target;
        if original.is_valid() || !input.ordinary {
            continue;
        }
        select_call(source, program, &mut input, caller, &mut statement_mutated)?;
        infer_call(program, &mut input, caller, &mut statement_mutated)?;
        if input.target != original
            && let crate::source_state::statement::TransitionTargetNode::Named { path, .. } =
                program.statement_table.transition_target_mut(handle)
        {
            path.symbol = input.target;
            path.head_symbol = input.target;
        }
    }
    owners.propagate_expressions(program, statement_mutated);
    owners.sync_applications(program);
    Ok(())
}

/// Resolve projections in expression order after application fields and casts
/// have their declared types. A borrow of a newly typed range retains the
/// actual element and access at the point of formation.
pub(crate) fn retain_projection_types_in_cohort(
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    owners: &mut crate::expressions::operand_owners::CohortOperandOwners,
) -> Result<(), Diagnostic> {
    let frontier = cohort.typed_expressions;
    let projections = program
        .expression_table
        .iter_expressions_from(frontier + 1)
        .filter_map(|(expression, node)| {
            match node {
                ExpressionNode::Indexed(_) => Some((expression, None)),
                ExpressionNode::Borrow(borrow) if !program.type_reference_table.contains_type_reference(
                    program.expression_table.constructed_value_type_reference(expression),
                ) => Some((expression, Some(*borrow))),
                _ => None,
            }
        })
        .collect::<Vec<_>>();
    if projections.is_empty() {
        return Ok(());
    }
    owners.ensure(program, cohort);
    let mut declared = crate::types::typing_queries::DeclaredExpressionTypes::default();
    let mut mutated = Vec::new();
    for (expression, borrow) in projections {
        if let Some(borrow) = borrow {
            if let Some(owner) = expression_owner(program, owners, expression)
                && retain_borrow_type(program, owner, expression, borrow, &mut mutated)?
            {
                mutated.push(expression);
            }
        } else {
            retain_indexed_operand_type(program, owners, &mut declared, expression, &mut mutated)?;
        }
    }
    owners.propagate_expressions(program, mutated);
    Ok(())
}

fn retain_borrow_type(
    program: &mut TypedTrees,
    caller: SymbolHandle,
    expression: ExpressionHandle,
    borrow: TableBorrowExpression,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<bool, Diagnostic> {
    // The destination may attenuate the reference. Its parent loan carries
    // the written formation's actual referent, access and lifetime owner.
    let referent = match crate::types::typing_queries::declared_expression_type(
        program,
        caller,
        borrow.target,
    ) {
        Some(reference) => Some(reference),
        None => infer_recording(program, borrow.target, &mut Vec::new(), mutated)?,
    };
    if let Some(mut referent) = referent {
        if let Some(indexed) = program.expression_table.indexed_node(borrow.target)
            && program.expression_table.range_node(indexed.index).is_some()
            && let Some(collection) = crate::types::typing_queries::declared_expression_type(
                program,
                caller,
                indexed.collection,
            )
            && let Some(element_type) =
                builtin_range_element(program, caller, borrow.target, collection)
        {
            // The written access selects the range view. A named slot that
            // holds that same view can itself be borrowed as an ordinary value.
            referent = program
                .type_reference_table
                .insert(TypeReferenceNode::Slice { element_type });
        }
        let reference = reference_formation_type(program, referent, borrow.access);
        program
            .type_reference_table
            .retain_operand_lifetime_owner(reference, caller)
            .map_err(Diagnostic::error)?;
        program
            .expression_table
            .set_constructed_value_type_reference(expression, reference);
        return Ok(true);
    }
    Ok(false)
}

pub(crate) fn retain_indexed_operand_type(
    program: &mut TypedTrees,
    owners: &crate::expressions::operand_owners::CohortOperandOwners,
    declared: &mut crate::types::typing_queries::DeclaredExpressionTypes,
    expression: ExpressionHandle,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<(), Diagnostic> {
    let ExpressionNode::Indexed(indexed) = program.expression_table.expression(expression) else {
        unreachable!("collected an indexed expression");
    };
    let collection = indexed.collection;
    let index = indexed.index;
    let Some(owner) = expression_owner(program, owners, expression) else {
        return Ok(());
    };
    let Some(reference) = declared.get(program, owner, collection) else {
        return Ok(());
    };
    // Keep the original reference, qualifiers and applied arguments. This
    // supplies neither implicit borrowing nor an operator-selection result.
    program
        .expression_table
        .set_constructed_value_type_reference(collection, reference);
    mutated.push(collection);
    if program.expression_table.range_node(index).is_some() {
        // Domain removal has settled since the first formation pass. Select
        // the range from this exact result before a consuming cast reads it.
        if retain_builtin_range_type(program, owner, expression, reference)? {
            mutated.push(expression);
        }
    } else if let Some(selector) = declared.get(program, owner, index) {
        program
            .expression_table
            .set_constructed_value_type_reference(index, selector);
        mutated.push(index);
    }
    Ok(())
}

/// Only a core range supplies the built-in slice presentation. An overloaded
/// range keeps the selected machine's result, including any reference layers.
fn builtin_range_element(
    program: &mut TypedTrees,
    caller: SymbolHandle,
    expression: ExpressionHandle,
    collection: TypeReferenceHandle,
) -> Option<TypeReferenceHandle> {
    let count = builtin(program, BuiltinTypeAtom::U64)?;
    let operands = [Some(collection), Some(count), Some(count)];
    if !crate::source_state::operator::resolve_indexed_spelling_for_operands(
        program,
        language_core::OperatorSpelling::Range,
        &operands,
        program.expression_table.source_span(expression),
    )
    .is_empty()
        || !crate::source_state::operator::has_builtin_spelled_expression_meaning(
            program,
            caller,
            expression,
            language_core::OperatorSpelling::Range,
            &operands,
        )
    {
        return None;
    }
    crate::types::typing_queries::collection_element_type(program, collection).ok()
}

fn retain_builtin_range_type(
    program: &mut TypedTrees,
    caller: SymbolHandle,
    expression: ExpressionHandle,
    collection: TypeReferenceHandle,
) -> Result<bool, Diagnostic> {
    if program.type_reference_table.contains_type_reference(
        program
            .expression_table
            .constructed_value_type_reference(expression),
    ) {
        return Ok(false);
    }
    let Some(element_type) = builtin_range_element(program, caller, expression, collection) else {
        return Ok(false);
    };
    let slice = program
        .type_reference_table
        .insert(TypeReferenceNode::Slice { element_type });
    let view = program
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee: slice,
            access: language_core::ReferenceAccess::Shared,
            lifetime: None,
        });
    program
        .type_reference_table
        .retain_operand_lifetime_owner(view, caller)
        .map_err(Diagnostic::error)?;
    program
        .expression_table
        .set_constructed_value_type_reference(expression, view);
    Ok(true)
}

fn expression_owner(
    program: &TypedTrees,
    owners: &crate::expressions::operand_owners::CohortOperandOwners,
    expression: ExpressionHandle,
) -> Option<SymbolHandle> {
    let mut callers = owners.expression_owners(expression);
    let first = callers.next()?;
    let caller = if let Some(call) = program.expression_table.call_node(expression)
        && call.target_symbol.is_valid()
        && call.authored_machine_application.is_valid()
        && let owner = program
            .expression_table
            .static_machine_application(call.authored_machine_application)
            .lexical_owner
        && owner.is_valid()
        && (owner == first || callers.any(|other| other == owner))
    {
        // A constant and its generated entry may share an expression.
        // Its already selected source application supplies the scope.
        owner
    } else {
        if !first.is_valid()
            || owners
                .expression_owners(expression)
                .any(|other| other != first)
        {
            return None;
        }
        first
    };
    Some(caller)
}

/// Every call position asks the same application question; only its operand
/// arenas and the place where the answer is retained differ.
struct CallInput {
    target: SymbolHandle,
    name: Identifier,
    application: crate::source_state::static_applications::StaticMachineApplicationHandle,
    explicit: bool,
    ordinary: bool,
    selection: Option<crate::source_state::AuthoredDeclarationSelectionOccurrenceId>,
    source_span: source_text::SourceSpan,
    arguments: Vec<ExpressionHandle>,
    expected_result: Option<TypeReferenceHandle>,
    binding: Option<crate::declaration_selection::ResolvedAuthoredCallBinding>,
}

impl CallInput {
    fn expression(
        program: &TypedTrees,
        expression: ExpressionHandle,
        expected_result: Option<TypeReferenceHandle>,
    ) -> Option<Self> {
        let call = program.expression_table.call_node(expression)?;
        Some(CallInput {
            target: call.target_symbol,
            name: call.target.clone(),
            application: call.authored_machine_application,
            explicit: !call.machine_arguments.is_empty(),
            ordinary: call.is_ordinary_positional_call(),
            selection: call.authored_call_selection,
            source_span: program.expression_table.source_span(expression),
            expected_result,
            binding: call.authored_call_binding,
            arguments: program
                .expression_table
                .expression_handles(call.arguments)
                .to_vec(),
        })
    }
}

/// The existing destination walk owns this source-scoped selection context.
/// It chooses a result-domain overload; it grants no domain membership.
pub(crate) struct CallResultSelections<'a> {
    source: &'a crate::source_resolved::SymbolResolvedTrees,
    owners: &'a crate::expressions::operand_owners::CohortOperandOwners,
}

impl<'a> CallResultSelections<'a> {
    pub(crate) fn new(
        source: &'a crate::source_resolved::SymbolResolvedTrees,
        owners: &'a crate::expressions::operand_owners::CohortOperandOwners,
    ) -> Self {
        Self { source, owners }
    }

    pub(crate) fn source(&self) -> &'a crate::source_resolved::SymbolResolvedTrees {
        self.source
    }

    pub(crate) fn select(
        &self,
        program: &mut TypedTrees,
        expression: ExpressionHandle,
        expected: Option<TypeReferenceHandle>,
        mutated: &mut Vec<ExpressionHandle>,
    ) -> Result<(), Diagnostic> {
        let Some(caller) = expression_owner(program, self.owners, expression) else {
            return Ok(());
        };
        let Some(mut input) = CallInput::expression(program, expression, expected) else {
            return Ok(());
        };
        let previous = input.target;
        select_call(self.source, program, &mut input, caller, mutated)?;
        let application = infer_call(program, &mut input, caller, mutated)?;
        if application.is_some() || input.target != previous {
            mutated.push(expression);
        }
        if let ExpressionNode::Call(call) = program.expression_table.expression_mut(expression) {
            call.target_symbol = input.target;
            if let Some(application) = application {
                call.authored_machine_application = application;
            }
        }
        Ok(())
    }
}

fn select_call(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    call: &mut CallInput,
    caller: SymbolHandle,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<(), Diagnostic> {
    // Token operators are already selected by their operand types. A later
    // walk sees their lowered call form, but its result keeps that selection.
    if call
        .selection
        .and_then(|id| program.authored_declaration_selections().get(id))
        .is_some_and(|selection| {
            selection.kind() == AuthoredDeclarationSelectionKind::Operator
                && selection
                    .target()
                    .as_resolved()
                    .is_some_and(|target| target.selected_symbol() == call.target)
        })
    {
        return Ok(());
    }
    if call.target.is_valid()
        && call.ordinary
        && let Some(machine) = program.machine_by_own_or_state_symbol(call.target)
        && program.machine_type_parameters(machine).is_empty()
        && !machine.has_data_owner()
        && !program
            .symbols
            .get(machine.symbol)
            .declaration_owner
            .is_valid()
        && let Some(state) = program
            .state_by_symbol(call.target)
            .or_else(|| program.machine_states(machine).first())
    {
        let actual = program.normalized_result_dispatch_set(state.return_type);
        let expected = program.normalized_result_dispatch_set(
            call.expected_result
                .unwrap_or_else(TypeReferenceHandle::invalid),
        );
        if actual != expected {
            program.record_deferred_refusal_with_detail(
                caller,
                crate::source_state::deferred_refusals::DeferredRequest::CallResultDomainMismatch,
                call.source_span,
                format!(
                    "declared result domains `{}`; expected `{}`",
                    actual.identity(),
                    expected.identity()
                ),
            );
        }
        return Ok(());
    }
    let source_owner = if program.symbols.get(caller).kind == symbols::SymbolKind::State {
        program.symbols.get(caller).parent
    } else {
        caller
    };
    // The declared input retains trait-default lexical context before typing
    // drops that template-only field. An unresolved bare call there still needs
    // its public requirement dispatcher, not an unrelated root declaration.
    let ordinary_scope = call.name.as_str().contains("::")
        || source.machine(source_owner).is_some_and(|owner| {
            owner.trait_default_origin.trait_source.is_empty()
                && !owner.trait_default_origin.declaring_trait.is_valid()
        });
    if !call.target.is_valid()
        && !call.application.is_valid()
        && call.binding.is_none()
        && call.ordinary
        && ordinary_scope
        && let Some(target) =
            select_closed_call(program, call, caller, call.expected_result, mutated)?
    {
        if let Some(occurrence) = call.selection {
            crate::expressions::call_and_product_selections::bind_generated_call_selection(
                program, occurrence, target,
            )?;
        }
        call.target = target;
    }
    Ok(())
}

fn infer_call(
    program: &mut TypedTrees,
    call: &mut CallInput,
    caller: SymbolHandle,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<
    Option<crate::source_state::static_applications::StaticMachineApplicationHandle>,
    Diagnostic,
> {
    let supplied = if call.application.is_valid() {
        program
            .expression_table
            .static_machine_application_arguments(call.application)
    } else if call.explicit {
        // A different source context owns arguments that were not retained
        // as an ordinary application.
        return Ok(None);
    } else {
        &[]
    };
    let (parameters, formals, result) =
        if let Some((owner, signature)) = program.trait_machine_signature(call.target) {
            if !owner.type_parameters.is_empty()
                || !owner.lifetime_parameters.is_empty()
                || !signature.lifetime_parameters.is_empty()
            {
                return Ok(None);
            }
            (
                program.state_signature_type_parameters(signature).to_vec(),
                program.state_signature_parameters(signature).to_vec(),
                signature.return_type,
            )
        } else {
            // The retained declaration owns the written prefix. Complete
            // that application before specialization asks for its bindings.
            if !call.application.is_valid() {
                return Ok(None);
            }
            let application = program
                .expression_table
                .static_machine_application(call.application);
            let Some(machine) = program.machine_by_symbol(application.binding_declaration) else {
                return Ok(None);
            };
            let state = if call.target == machine.symbol {
                program.machine_states(machine).first()
            } else {
                program
                    .state_by_symbol(call.target)
                    .filter(|state| program.symbols.get(state.symbol).parent == machine.symbol)
            };
            let Some(state) = state else {
                return Ok(None);
            };
            if machine.type_parameters.len() <= supplied.len() {
                return Ok(None);
            }
            (
                program.machine_callable_parameters(machine),
                program.state_parameters(state).to_vec(),
                state.return_type,
            )
        };
    let Some(omitted) = parameters.get(supplied.len()..) else {
        return Ok(None);
    };
    if omitted.is_empty()
        || omitted.iter().any(|parameter| {
            !matches!(
                parameter.kind,
                TypeParameterKind::Type
                    | TypeParameterKind::Const { .. }
                    | TypeParameterKind::Value { .. }
            )
        })
        || formals.len() != call.arguments.len()
    {
        return Ok(None);
    }
    let mut arguments = supplied.to_vec();
    let mut inferred = vec![None; omitted.len()];
    for (formal, argument) in formals.iter().zip(call.arguments.iter().copied()) {
        infer_operand_bindings_recording(
            program,
            formal.type_reference,
            argument,
            omitted,
            &mut inferred,
            &mut Vec::new(),
            Some(mutated),
        )
        .map_err(|error| error.with_source_span(call.source_span))?;
    }
    // A borrowed view can name its type only in the result. Its destination
    // then supplies the argument that the operands leave open.
    if let Some(expected) = call.expected_result
        && inferred.iter().any(Option::is_none)
        && program.type_reference_table.contains_type_reference(result)
        && program
            .type_reference_table
            .contains_type_reference(expected)
    {
        unify(program, result, expected, omitted, &mut inferred)
            .map_err(|error| error.with_source_span(call.source_span))?;
    }
    let Some(inferred) = inferred.into_iter().collect::<Option<Vec<_>>>() else {
        return Ok(None);
    };
    arguments.extend(
        inferred
            .into_iter()
            .map(|type_reference| StaticMachineArgument {
                type_reference,
                ..Default::default()
            }),
    );
    let application = if call.application.is_valid() {
        program
            .expression_table
            .set_static_machine_application_arguments(call.application, &arguments);
        call.application
    } else {
        let application = program.expression_table.retain_static_machine_application(
            call.target,
            call.name.clone(),
            &arguments,
        );
        program
            .expression_table
            .static_machine_application_mut(application)
            .lexical_owner = caller;
        application
    };
    Ok(Some(application))
}

/// The complete family allowed by this exact occurrence's ordinary source
/// scope. Existence distinguishes an unserved choice from an unknown name;
/// it never supplies a selected body, contract or invocation permission.
/// `None` retains an unserved required-contract scope; an empty family means
/// that no ordinary declaration has the name in this occurrence's scope.
pub(crate) fn source_call_candidates(
    program: &TypedTrees,
    owner: SymbolHandle,
    name: &str,
    source: source_text::SourceSpan,
) -> Option<Vec<SymbolHandle>> {
    use symbols::SymbolKind;
    if !program.symbols.symbols().nodes().is_valid(owner) {
        return None;
    }
    let kinds = &[
        SymbolKind::Machine,
        SymbolKind::Operator,
        SymbolKind::Proposition,
        SymbolKind::MathematicalDefinition,
    ];
    let owner = if program.symbols.get(owner).kind == SymbolKind::State {
        program.symbols.get(owner).parent
    } else {
        owner
    };
    let lexical = program
        .symbols
        .lexical_declaration_candidates(owner, name, kinds);
    if !lexical.is_empty() {
        return Some(lexical);
    }
    if !name.contains("::") {
        // A missing ordinary declaration in a required-contract scope is not
        // permission to borrow an unrelated root name. Its dispatch owner
        // must retain the original public requirement/application first.
        let mut scope = program.symbols.authored_origin(owner);
        for _ in 0..program.symbols.symbols().nodes().len() {
            if !program.symbols.symbols().nodes().is_valid(scope) {
                break;
            }
            let symbol = program.symbols.get(scope);
            if symbol.declaration_owner.is_valid()
                || matches!(symbol.kind, SymbolKind::Trait | SymbolKind::Conformance)
            {
                return None;
            }
            if !matches!(symbol.kind, SymbolKind::Machine | SymbolKind::State) {
                break;
            }
            scope = symbol.parent;
        }
    }
    Some(
        program
            .symbols
            .top_level_candidates_from_source(name, kinds, source),
    )
}

// A family is not an invocation target. Read every source-visible declaration
// and the whole actual operand list before retaining one exact public header.
// Unsupported members keep the family unresolved; they cannot be discarded to
// make another member win. The lowered checker still judges the selected call.
fn select_closed_call(
    program: &mut TypedTrees,
    call: &CallInput,
    caller: SymbolHandle,
    expected_result: Option<TypeReferenceHandle>,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<Option<SymbolHandle>, Diagnostic> {
    let Some(candidates) =
        source_call_candidates(program, caller, call.name.as_str(), call.source_span)
    else {
        return Ok(None);
    };
    if candidates.is_empty() {
        return Ok(None);
    }
    let expected_dispatch = program.normalized_result_dispatch_set(
        expected_result.unwrap_or_else(TypeReferenceHandle::invalid),
    );
    let mut headers = Vec::with_capacity(candidates.len());
    for candidate in candidates {
        let Some(machine) = program.machine_by_symbol(candidate) else {
            return Ok(None);
        };
        let Some(state) = program.machine_states(machine).first() else {
            return Ok(None);
        };
        let parameters = program.state_parameters(state);
        if parameters.len() != call.arguments.len()
            || program.normalized_result_dispatch_set(state.return_type) != expected_dispatch
        {
            continue;
        }
        // Lifetime names do not choose a carrier overload. The existing
        // carrier identity compares type, access and domains; ordinary call
        // formation must still instantiate and check the selected lifetimes.
        if !program.machine_type_parameters(machine).is_empty()
            || machine.has_data_owner()
            || program.symbols.get(candidate).declaration_owner.is_valid()
        {
            return Ok(None);
        }
        let identity = program.machine_callable_identity(machine);
        if !identity.is_valid() {
            return Ok(None);
        }
        headers.push((
            candidate,
            parameters
                .iter()
                .map(|parameter| parameter.type_reference)
                .collect::<Vec<_>>(),
        ));
    }
    let mut selected = None;
    for (candidate, parameters) in headers {
        let mut compatible = true;
        for (argument, expected) in call.arguments.iter().zip(&parameters) {
            let actual = infer_at_destination(
                program,
                *argument,
                *expected,
                &mut Vec::new(),
                Some(mutated),
            )?;
            compatible &= actual.is_some_and(|actual| same_closed_type(program, actual, *expected));
        }
        if !compatible {
            continue;
        }
        if selected.is_some_and(|previous| previous != candidate) {
            return Err(Diagnostic::error(
                "the complete argument types select more than one declared machine",
            )
            .with_source_span(call.source_span));
        }
        selected = Some(candidate);
    }
    Ok(selected)
}

fn same_closed_type(
    program: &TypedTrees,
    actual: TypeReferenceHandle,
    expected: TypeReferenceHandle,
) -> bool {
    if !program.type_reference_table.contains_type_reference(actual)
        || !program
            .type_reference_table
            .contains_type_reference(expected)
    {
        return false;
    }
    let actual = program.normalized_type_identity(actual);
    let expected = program.normalized_type_identity(expected);
    actual.is_valid() && expected.is_valid() && actual == expected
}

fn builtin(program: &mut TypedTrees, atom: BuiltinTypeAtom) -> Option<TypeReferenceHandle> {
    let symbol = program.symbols.builtin_atom_symbol(atom)?;
    let name = Identifier::generated(program.symbols.name(symbol).to_owned());
    Some(
        program
            .type_reference_table
            .insert(TypeReferenceNode::Named { symbol, name }),
    )
}

/// Each written reference layer keeps the complete type of its operand.
fn reference_formation_type(
    program: &mut TypedTrees,
    referee: TypeReferenceHandle,
    access: language_core::ReferenceAccess,
) -> TypeReferenceHandle {
    program
        .type_reference_table
        .insert(TypeReferenceNode::Reference {
            referee,
            access,
            lifetime: None,
        })
}

fn infer_recording(
    program: &mut TypedTrees,
    value: ExpressionHandle,
    active: &mut Vec<ExpressionHandle>,
    mutated: &mut Vec<ExpressionHandle>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    infer(program, value, active, Some(mutated))
}

fn infer(
    program: &mut TypedTrees,
    value: ExpressionHandle,
    active: &mut Vec<ExpressionHandle>,
    mut mutated: Option<&mut Vec<ExpressionHandle>>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    if !program.expression_table.expression_is_valid(value) {
        return Ok(None);
    }
    if let Some(projection) = program.package_projection(value) {
        return Ok(Some(projection.result_type));
    }
    let retained = program
        .expression_table
        .constructed_value_type_reference(value);
    if retained.is_valid() {
        return Ok(Some(retained));
    }
    if active.contains(&value) {
        return Err(Diagnostic::error(
            "constructor type inference encountered a cyclic expression",
        ));
    }
    active.push(value);
    let result = match program.expression_table.expression(value).clone() {
        ExpressionNode::StructLiteral(literal) => {
            if literal.application_type.is_valid() {
                Some(literal.application_type)
            } else if let Some(data) = program
                .unique_data_definition_by_symbol(literal.type_symbol)
                .cloned()
            {
                let parameters = program.data_type_parameters(&data).to_vec();
                if parameters.is_empty() {
                    Some(
                        program
                            .type_reference_table
                            .insert(TypeReferenceNode::Named {
                                symbol: data.symbol,
                                name: data.name.clone(),
                            }),
                    )
                } else if data.lifetime_parameters.is_empty() {
                    let mut inferred = vec![None; parameters.len()];
                    let fields = program
                        .expression_table
                        .struct_fields(literal.fields)
                        .to_vec();
                    for field in fields {
                        if let Some(declared) = crate::types::typing_queries::exact_declared_field(
                            program,
                            field.field_symbol,
                        )
                        .map(|field| field.type_reference)
                        {
                            infer_operand_bindings_recording(
                                program,
                                declared,
                                field.value,
                                &parameters,
                                &mut inferred,
                                active,
                                mutated.as_deref_mut(),
                            )?;
                        }
                    }
                    // Only the canonical locator vocabulary defines inactive
                    // coordinates to be zero. Ordinary generic data must have
                    // every argument determined by its payload or destination.
                    if matches!(
                        program.core_vocabulary(data.symbol),
                        Some(language_core::core_vocabulary::CoreVocabulary::ExternalBinding(
                            language_core::core_vocabulary::ExternalBindingVocabulary::ForeignBinding
                            | language_core::core_vocabulary::ExternalBindingVocabulary::DllImport
                        ))
                    ) {
                        let used: Vec<_> = program
                            .data_members(&data)
                            .iter()
                            .filter_map(|member| match member {
                                crate::source_state::data::DataMember::Variant(case)
                                    if Some(case.symbol) == literal.case_symbol =>
                                {
                                    Some(case)
                                }
                                _ => None,
                            })
                            .flat_map(|case| program.data_payload_fields(case))
                            .flat_map(|field| {
                                crate::source_state::references::collect_type_symbol_dependencies(
                                    program,
                                    field.type_reference,
                                )
                            })
                            .collect();
                        for (parameter, argument) in parameters.iter().zip(&mut inferred) {
                            if argument.is_none()
                                && !used.contains(&parameter.symbol)
                                && matches!(parameter.kind, TypeParameterKind::Const { .. })
                            {
                                *argument = Some(integer_argument(program, 0));
                            }
                        }
                    }
                    if let Some(arguments) = inferred.into_iter().collect::<Option<Vec<_>>>() {
                        let arguments = program
                            .type_reference_table
                            .insert_type_reference_handles(arguments);
                        Some(
                            program
                                .type_reference_table
                                .insert(TypeReferenceNode::Generic {
                                    base_symbol: data.symbol,
                                    base_name: data.name.clone(),
                                    arguments,
                                    lifetime_arguments: Vec::new(),
                                }),
                        )
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        }
        ExpressionNode::Member(member) => {
            infer(program, member.receiver, active, mutated.as_deref_mut())?.and_then(|receiver| {
                crate::types::typing_queries::declared_field_type(
                    program,
                    receiver,
                    member.member.as_str(),
                    member.selection.field_symbol(),
                )
                .ok()
            })
        }
        // The owner selects the range operator and its access in retain_borrow_type.
        ExpressionNode::Borrow(borrow)
            if program
                .expression_table
                .indexed_node(borrow.target)
                .is_some_and(|indexed| {
                    program.expression_table.range_node(indexed.index).is_some()
                }) =>
        {
            None
        }
        ExpressionNode::Borrow(borrow) => {
            infer(program, borrow.target, active, mutated.as_deref_mut())?
                .map(|referee| reference_formation_type(program, referee, borrow.access))
        }
        ExpressionNode::ArrayLiteral(_) => {
            infer_array(program, value, None, active, mutated.as_deref_mut())?
        }
        ExpressionNode::Integer(literal) => literal.landing().and_then(|landing| {
            let reference = builtin(
                program,
                crate::source_state::types::builtin_type_atom(landing.landed_type),
            )?;
            crate::types::type_reference::retain_arithmetic_result_type(
                &program.symbols,
                &mut program.tables.type_reference_table,
                reference,
                Some(landing.domain),
            );
            let TypeReferenceNode::Named { symbol, .. } =
                program.type_reference_table.type_reference(reference)
            else {
                return None;
            };
            program
                .type_reference_table
                .find_arithmetic_result_type_reference(*symbol, landing.domain)
        }),
        ExpressionNode::Float(literal) => literal.landing().and_then(|format| {
            builtin(
                program,
                crate::types::typing_queries::float_literal_atom(format),
            )
        }),
        ExpressionNode::Boolean(_) => builtin(program, BuiltinTypeAtom::Bool),
        ExpressionNode::Name(path) => {
            if let Some(constant) = program.named_const_declaration(&path) {
                Some(constant.declared_type)
            } else {
                path.resolved_symbol().and_then(|binder| {
                    let owner = program.symbols.get(binder).parent;
                    let state = program.state_by_symbol(owner).or_else(|| {
                        program
                            .machine_by_symbol(owner)
                            .and_then(|machine| program.machine_states(machine).first())
                    })?;
                    crate::types::typing_queries::declared_place_type(program, state, value).ok()
                })
            }
        }
        ExpressionNode::Call(call) => call_result(program, &call)?,
        ExpressionNode::ZeroValue(reference) | ExpressionNode::TypeExpression(reference) => {
            Some(reference)
        }
        _ => None,
    };
    active.pop();
    if let Some(reference) = result
        && matches!(
            program.expression_table.expression(value),
            ExpressionNode::StructLiteral(_)
        )
    {
        if let ExpressionNode::StructLiteral(literal) =
            program.expression_table.expression_mut(value)
        {
            literal.application_type = reference;
        }
        program
            .expression_table
            .set_constructed_value_type_reference(value, reference);
        if let Some(mutated) = mutated {
            mutated.push(value);
        }
    }
    Ok(result)
}

// A candidate may ask for a literal's type, but it must not install that
// candidate's destination on the expression. Only ordinary landing after a
// unique choice may commit the receiving context.
fn infer_at_destination(
    program: &mut TypedTrees,
    value: ExpressionHandle,
    destination: TypeReferenceHandle,
    active: &mut Vec<ExpressionHandle>,
    mutated: Option<&mut Vec<ExpressionHandle>>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    if !program.expression_table.expression_is_valid(value) {
        return Ok(None);
    }
    if program
        .expression_table
        .constructed_value_type_reference(value)
        .is_valid()
    {
        return infer(program, value, active, mutated);
    }
    match program.expression_table.expression(value) {
        ExpressionNode::ArrayLiteral(_) => {
            if active.contains(&value) {
                return Err(Diagnostic::error(
                    "constructor type inference encountered a cyclic expression",
                ));
            }
            active.push(value);
            let result = infer_array(program, value, Some(destination), active, mutated);
            active.pop();
            result
        }
        _ => infer(program, value, active, mutated),
    }
}

fn infer_array(
    program: &mut TypedTrees,
    value: ExpressionHandle,
    destination: Option<TypeReferenceHandle>,
    active: &mut Vec<ExpressionHandle>,
    mut mutated: Option<&mut Vec<ExpressionHandle>>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    let receiving = destination.and_then(|destination| {
        crate::expressions::construction_destinations::array_literal_destination(
            program,
            value,
            destination,
        )
    });
    if destination.is_some() && receiving.is_none() {
        return Ok(None);
    }
    let ExpressionNode::ArrayLiteral(elements) = program.expression_table.expression(value) else {
        return Ok(None);
    };
    let elements = program
        .expression_table
        .expression_handles(*elements)
        .to_vec();
    let mut element_type = None;
    for element in &elements {
        let actual = if let Some((_, required)) = receiving {
            infer_at_destination(program, *element, required, active, mutated.as_deref_mut())?
        } else {
            infer(program, *element, active, mutated.as_deref_mut())?
        };
        let Some(actual) = actual else {
            return Ok(None);
        };
        if element_type.is_some_and(|previous| !same_closed_type(program, previous, actual)) {
            return Ok(None);
        }
        element_type = Some(actual);
    }
    let Some(element_type) = element_type.or_else(|| receiving.map(|(_, element)| element)) else {
        return Ok(None);
    };
    // A literal can form the received collection carrier; an existing array
    // or reference never reaches this path and keeps its written type.
    let node = if receiving.is_some_and(|(carrier, _)| {
        matches!(
            program.type_reference_table.type_reference(carrier),
            TypeReferenceNode::Slice { .. }
        )
    }) {
        TypeReferenceNode::Slice { element_type }
    } else {
        TypeReferenceNode::FixedArray {
            element_type,
            length: FixedArrayLength::Literal(elements.len()),
        }
    };
    Ok(Some(program.type_reference_table.insert(node)))
}

fn integer_argument(program: &mut TypedTrees, value: usize) -> TypeReferenceHandle {
    let literal = numeric_literals::IntegerLiteral::from_integer(value.into());
    let expression = program
        .expression_table
        .insert(ExpressionNode::Integer(literal));
    program
        .type_reference_table
        .insert(TypeReferenceNode::ConstExpression(expression))
}

/// A fixed-array field or parameter receives the literal's owned bytes.
/// Use their element type and exact width to infer the receiving declaration's
/// arguments. The same literal in an unconstrained expression is a shared view.
fn infer_operand_bindings(
    program: &mut TypedTrees,
    formal: TypeReferenceHandle,
    value: ExpressionHandle,
    parameters: &[crate::source_state::data::TypeParameter],
    inferred: &mut [Option<TypeReferenceHandle>],
    active: &mut Vec<ExpressionHandle>,
) -> Result<(), Diagnostic> {
    infer_operand_bindings_recording(program, formal, value, parameters, inferred, active, None)
}

fn infer_operand_bindings_recording(
    program: &mut TypedTrees,
    formal: TypeReferenceHandle,
    value: ExpressionHandle,
    parameters: &[crate::source_state::data::TypeParameter],
    inferred: &mut [Option<TypeReferenceHandle>],
    active: &mut Vec<ExpressionHandle>,
    mutated: Option<&mut Vec<ExpressionHandle>>,
) -> Result<(), Diagnostic> {
    if !program.expression_table.expression_is_valid(value)
        || !program.type_reference_table.contains_type_reference(formal)
    {
        return Ok(());
    }
    let carrier = program
        .type_reference_table
        .unconstrained_type_reference(formal);
    let actual = match (
        program.expression_table.expression(value),
        program.type_reference_table.type_reference(carrier),
    ) {
        (ExpressionNode::String(bytes), TypeReferenceNode::FixedArray { .. }) => {
            let length = FixedArrayLength::Literal(bytes.len());
            builtin(program, BuiltinTypeAtom::U8).map(|element_type| {
                program
                    .type_reference_table
                    .insert(TypeReferenceNode::FixedArray {
                        element_type,
                        length,
                    })
            })
        }
        _ => infer(program, value, active, mutated)?,
    };
    if let Some(actual) = actual {
        unify(program, formal, actual, parameters, inferred)?;
    }
    Ok(())
}

/// A call's result carries the same application as its declaration. Reading
/// that type does not claim the call satisfies its preconditions.
fn call_result(
    program: &mut TypedTrees,
    call: &crate::source_state::expression::TableCallExpression,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    let declaration =
        if let Some((_, signature)) = program.trait_machine_signature(call.target_symbol) {
            Some((
                signature.return_type,
                program.state_signature_type_parameters(signature).to_vec(),
            ))
        } else {
            let machine = program.machine_by_symbol(call.target_symbol).or_else(|| {
                program
                    .state_by_symbol(call.target_symbol)
                    .and_then(|state| {
                        program.machine_by_symbol(program.symbols.get(state.symbol).parent)
                    })
            });
            machine.and_then(|machine| {
                program.machine_states(machine).first().map(|state| {
                    (
                        state.return_type,
                        program.machine_type_parameters(machine).to_vec(),
                    )
                })
            })
        };
    let Some((result, parameters)) = declaration else {
        return Ok(None);
    };
    if !result.is_valid() {
        return Ok(None);
    }
    if parameters.is_empty() {
        return Ok(Some(result));
    }
    let arguments = if call.authored_machine_application.is_valid() {
        program
            .expression_table
            .static_machine_application_arguments(call.authored_machine_application)
            .to_vec()
    } else {
        call.machine_arguments.to_vec()
    };
    if arguments.len() != parameters.len() {
        return Ok(None);
    }
    let mut substitutions = Vec::with_capacity(parameters.len());
    for (parameter, argument) in parameters.iter().zip(&arguments) {
        if !matches!(
            parameter.kind,
            TypeParameterKind::Type
                | TypeParameterKind::Const { .. }
                | TypeParameterKind::Value { .. }
        ) {
            return Ok(None);
        }
        let Ok(reference) = program.static_operand_type_reference(argument) else {
            return Ok(None);
        };
        if parameter.kind.is_const_or_value()
            && program
                .static_const_literal_from_type_reference(reference)
                .and_then(|literal| literal.value_u64())
                .and_then(|value| usize::try_from(value).ok())
                .is_none()
        {
            return Ok(None);
        }
        substitutions.push((parameter.symbol, reference));
    }
    program
        .tables
        .type_reference_table
        .instantiate(result, &substitutions, &program.tables.expression_table)
        .map(Some)
        .map_err(Diagnostic::error)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::qualified_operator_home_tests::checked;
    use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
    use crate::source_state::statement::{StatementNode, TransitionTargetNode};

    /// `path[0..0]` on a `Marked` slice view selects the `[..]` declared over
    /// that exact type, so typing replaces the range with a call of
    /// `alternative` over the collection and both endpoints, and no builtin
    /// range meaning remains for that occurrence.
    #[test]
    fn a_declared_qualified_range_keeps_its_exact_operand_selection() {
        let program = checked(&[(
            "main.omg",
            r#"
            domain [u8]::Marked;
            machine [..] alternative(path: @[u8] in Marked, start: u64, end: u64) -> @[u8] {
                "selected"
            }
            machine build_entry(path: @[u8] in Marked) {
                let prefix: @[u8] = path[0..0];
            }
        "#,
        )])
        .unwrap();
        assert!(
            !program
                .expression_table
                .expression_entries()
                .any(|(_, node)| matches!(node, ExpressionNode::Indexed(_)))
        );
        let calls = program
            .expression_table
            .expression_entries()
            .filter_map(|(_, node)| match node {
                ExpressionNode::Call(call) => Some(call),
                _ => None,
            })
            .filter(|call| {
                program
                    .machine_by_symbol(call.target_symbol)
                    .is_some_and(|machine| machine.name.as_str() == "alternative")
            })
            .collect::<Vec<_>>();
        let [call] = calls[..] else {
            panic!("the range is one call of `alternative`: {calls:?}")
        };
        let arguments = program.expression_table.expression_handles(call.arguments);
        let written = arguments
            .iter()
            .map(|argument| program.expression_table.display_name(*argument))
            .collect::<Vec<_>>();
        assert_eq!(written, ["path", "0", "0"]);
    }

    #[test]
    fn indexed_operands_keep_qualified_field_and_borrowed_formal_types() {
        let program = checked(&[(
            "main.omg",
            r#"
            domain [u8; 4]::Marked;
            data Buffer { storage: [u8; 4] in Marked; }
            machine ranged(buffer: @Buffer) {
                let view: @[u8] = @buffer.storage[..];
            }
            machine indexed(buffer: @Buffer) -> u8 { buffer.storage[0u64] }
            machine direct(items: @mutable [u8; 4] in Marked) {
                let view: @[u8] = @items[..];
            }
        "#,
        )])
        .unwrap();
        let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
        let buffer = program
            .data_definitions()
            .iter()
            .find(|data| data.name.as_str() == "Buffer")
            .unwrap();
        let field = program
            .data_members(buffer)
            .iter()
            .filter_map(crate::source_state::data::DataMember::as_field)
            .next()
            .unwrap();
        let mut observed = Vec::new();
        for (expression, node) in program.expression_table.expression_entries() {
            let ExpressionNode::Indexed(indexed) = node else {
                continue;
            };
            let owner = expression_owner(&program, &owners, expression).unwrap();
            let declaration = program
                .machine_by_symbol(owner)
                .or_else(|| program.machine_holding_state(owner))
                .unwrap();
            let actual = program
                .expression_table
                .constructed_value_type_reference(indexed.collection);
            assert!(
                program.type_reference_table.contains_type_reference(actual),
                "the actual indexed operand retains a declared reference"
            );
            if declaration.name.as_str() == "direct" {
                let state = program.machine_states(declaration).first().unwrap();
                let expected = program.state_parameters(state)[0].type_reference;
                assert_eq!(
                    actual, expected,
                    "a borrowed formal keeps its original full reference"
                );
                assert!(matches!(
                    program.type_reference_table.type_reference(actual),
                    TypeReferenceNode::Reference {
                        access: language_core::ReferenceAccess::Mutable,
                        ..
                    }
                ));
            } else {
                assert_eq!(
                    program.normalized_type_identity(actual),
                    program.normalized_type_identity(field.type_reference)
                );
                assert!(
                    matches!(
                        program.type_reference_table.type_reference(actual),
                        TypeReferenceNode::Constrained { .. }
                    ),
                    "the field's Marked domain remains in operator lookup"
                );
            }
            observed.push(declaration.name.as_str());
        }
        observed.sort_unstable();
        assert_eq!(observed, ["direct", "indexed", "ranged"]);
    }

    #[test]
    fn indexed_operands_keep_applied_field_carriers_distinct() {
        use crate::source_state::types::PrimitiveType;
        let program = checked(&[(
            "main.omg",
            r#"
            data Buffer<T> { storage: [T; 4]; }
            machine bytes(buffer: @Buffer<u8>) -> u8 { buffer.storage[0u64] }
            machine words(buffer: @Buffer<u16>) -> u16 { buffer.storage[0u64] }
        "#,
        )])
        .unwrap();
        let owners = crate::expressions::operand_owners::CohortOperandOwners::full(&program);
        let mut observed = Vec::new();
        for (expression, node) in program.expression_table.expression_entries() {
            let ExpressionNode::Indexed(indexed) = node else {
                continue;
            };
            let owner = expression_owner(&program, &owners, expression).unwrap();
            let declaration = program
                .machine_by_symbol(owner)
                .or_else(|| program.machine_holding_state(owner))
                .unwrap();
            let state = program.machine_states(declaration).first().unwrap();
            let parameter = program.state_parameters(state)[0].type_reference;
            let data = program
                .closed_data_field_definition(
                    program
                        .type_reference_table
                        .peeled_type_reference(parameter),
                )
                .unwrap();
            let field = program
                .data_members(data)
                .iter()
                .filter_map(crate::source_state::data::DataMember::as_field)
                .next()
                .unwrap();
            let expected =
                crate::source_state::type_system::source_projections::SourceTypeCursor::new(
                    parameter,
                )
                .field(&program, field.symbol)
                .unwrap();
            let actual = program
                .expression_table
                .constructed_value_type_reference(indexed.collection);
            assert!(program.type_reference_table.contains_type_reference(actual));
            assert_eq!(
                program.normalized_type_identity(actual),
                program.normalized_type_identity(expected),
                "the actual source field application supplies its retained type"
            );
            let TypeReferenceNode::FixedArray { element_type, .. } =
                program.type_reference_table.type_reference(actual)
            else {
                panic!("a closed applied fixed array")
            };
            let wanted = if declaration.name.as_str() == "bytes" {
                PrimitiveType::U8
            } else {
                PrimitiveType::Integer(
                    numerics::integer_carrier::FixedInteger::new(
                        numerics::integer_carrier::IntegerSign::Unsigned,
                        16,
                    )
                    .unwrap(),
                )
            };
            assert_eq!(
                program.primitive_type_reference(*element_type),
                Some(wanted)
            );
            observed.push(declaration.name.as_str());
        }
        observed.sort_unstable();
        assert_eq!(observed, ["bytes", "words"]);
    }

    #[test]
    fn recasts_retain_their_written_reference_type_and_lifetime_owner() {
        let program = checked(&[(
            "main.omg",
            "machine observe(items: @[u32]) { let bytes: @[u8] = items as @[u8]; }",
        )])
        .expect("a recast has an exact written destination");
        let (expression, cast) = program
            .expression_table
            .expression_entries()
            .find_map(|(expression, node)| match node {
                ExpressionNode::Cast(cast) if cast.form.is_recast() => Some((expression, cast)),
                _ => None,
            })
            .unwrap();
        let reference = program
            .expression_table
            .constructed_value_type_reference(expression);
        assert!(matches!(
            program.type_reference_table.type_reference(reference),
            TypeReferenceNode::Reference {
                referee,
                access: language_core::ReferenceAccess::Shared,
                ..
            } if *referee == cast.target_type
        ));
        let owner = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "observe")
            .unwrap()
            .symbol;
        assert_eq!(
            program
                .type_reference_table
                .operand_lifetime_owner(reference),
            owner
        );
    }

    #[test]
    fn a_bodyless_call_infers_its_header_without_inventing_an_unused_argument() {
        let source = r#"
            boundary machine exchange<Field, Value>(field: @mutable Field) -> Value;
            machine caller(field: @mutable u8) -> u32 {
                let value: u32 = exchange(field);
                value
            }
        "#;
        let arguments = |text: &str| {
            let program = checked(&[("main.omg", text)]).unwrap();
            let call = program
                .expression_table
                .expression_entries()
                .find_map(|(_, node)| match node {
                    ExpressionNode::Call(call) if call.target.as_str() == "exchange" => Some(call),
                    _ => None,
                })
                .unwrap();
            program
                .expression_table
                .static_machine_application_arguments(call.authored_machine_application)
                .iter()
                .map(|argument| program.display_type_reference(argument.type_reference))
                .collect::<Vec<_>>()
        };
        assert_eq!(arguments(source), ["u8", "u32"]);
        let missing = source.replace("exchange<Field, Value>", "exchange<Field, Value, Missing>");
        assert!(arguments(&missing).is_empty());
    }

    #[test]
    fn ordinary_call_inference_completes_the_existing_application() {
        let source = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/03_symbol-resolved-trees-to-typed-trees/tests/fixtures/generics/run/inferred_static_call_types/main.omg"
        ));
        let program = checked(&[("main.omg", source)]).expect("the fixture types");
        let expressions = &program.expression_table;
        let mut completed = 0;
        for (_, node) in expressions.expression_entries() {
            let ExpressionNode::Call(call) = node else {
                continue;
            };
            let [written] = call.machine_arguments.as_ref() else {
                continue;
            };
            if call.target.as_str() != "apply" {
                continue;
            }
            let [selected, inferred] =
                expressions.static_machine_application_arguments(call.authored_machine_application)
            else {
                panic!("the source application needs the written callback and its inferred type");
            };
            assert_eq!(selected, written);
            let inferred_type = program
                .type_reference_table
                .type_reference(inferred.type_reference);
            assert!(matches!(
                inferred_type,
                TypeReferenceNode::Named { symbol, .. }
                    if program.symbols.builtin_type_atom(*symbol) == Some(BuiltinTypeAtom::Bool)
            ));
            completed += 1;
        }
        assert!(completed >= 3, "constant and runtime applications");
    }

    #[test]
    fn a_requirement_call_keeps_its_explicit_count_and_infers_the_element_type() {
        let source = r#"
            boundary trait Bytes {
                machine last<const Count: u64, T [copy]>(values: @[T; Count]) -> T reaches none crashes none;
            }
            machine read(values: @[u8; 3]) -> u8 { Bytes::last::<3u64>(values) }
        "#;
        let program =
            checked(&[("main.omg", source)]).expect("the array supplies its element type");
        let (call, written) = program
            .expression_table
            .expression_entries()
            .find_map(|(_, node)| {
                let ExpressionNode::Call(call) = node else {
                    return None;
                };
                let [written] = call.machine_arguments.as_ref() else {
                    return None;
                };
                Some((call, written))
            })
            .expect("the method call has a written count");
        let [count, element] = program
            .expression_table
            .static_machine_application_arguments(call.authored_machine_application)
        else {
            panic!("the method needs the explicit count and the inferred element");
        };
        assert_eq!(count, written);
        assert!(matches!(
            program.type_reference_table.type_reference(element.type_reference),
            TypeReferenceNode::Named { symbol, .. }
                if program.symbols.builtin_type_atom(*symbol) == Some(BuiltinTypeAtom::U8)
        ));
    }

    #[test]
    fn ordinary_call_inference_recovers_a_repeated_const_array_extent() {
        let source = r#"
            machine extent<const N: u64>(left: @[u8; N], right: @[u8; N]) -> u64 { N }
            machine use_it(left: @[u8; 3], right: @[u8; 3]) -> u64 { extent(left, right) }
        "#;
        let program = checked(&[("main.omg", source)]).expect("the array shape determines N");
        let call = program
            .expression_table
            .expression_entries()
            .find_map(|(_, node)| match node {
                ExpressionNode::Call(call) if call.target.as_str() == "extent" => Some(call),
                _ => None,
            })
            .unwrap();
        let [argument] = program
            .expression_table
            .static_machine_application_arguments(call.authored_machine_application)
        else {
            panic!("the inferred application must retain its one const argument")
        };
        let ExpressionNode::Integer(literal) = program
            .prepare_callable_scalar_argument(
                crate::source_state::types::PrimitiveType::U64,
                argument,
            )
            .unwrap()
        else {
            panic!("N has its declared integer carrier")
        };
        assert_eq!(literal.value_bignum().unwrap().to_string(), "3");
        let conflicting = source.replace("right: @[u8; 3]", "right: @[u8; 4]");
        let refusal = checked(&[("main.omg", &conflicting)]).unwrap_err();
        assert!(
            format!("{refusal:?}").contains("conflicting generic arguments"),
            "{refusal:?}"
        );
    }

    #[test]
    fn explicit_array_views_infer_slice_element_type_without_coercing_array_borrows() {
        let source = r#"
            machine length<T>(items: @[T]) -> u64 { items.length }
            machine from_view(bytes: @[u8; 4]) -> u64 { length(@bytes[..]) }
            machine from_array(bytes: @[u8; 4]) -> u64 { length(@bytes) }
        "#;
        let program = checked(&[("main.omg", source)]).expect("both machines type");
        let mut inferred_view = false;
        let mut uninferred_array = false;
        for (handle, node) in program.expression_table.expression_entries() {
            let ExpressionNode::Call(call) = node else {
                continue;
            };
            if call.target.as_str() != "length" {
                continue;
            }
            let args = program
                .expression_table
                .static_machine_application_arguments(call.authored_machine_application);
            let call_args = program.expression_table.expression_handles(call.arguments);
            let is_range = program
                .expression_table
                .borrow_expression(call_args[0])
                .and_then(|borrow| program.expression_table.indexed_node(borrow.target))
                .is_some_and(|indexed| {
                    program.expression_table.range_node(indexed.index).is_some()
                });
            if is_range {
                let [element] = args else {
                    panic!("@bytes[..] must infer T = u8 at {handle:?}");
                };
                assert!(matches!(
                    program.type_reference_table.type_reference(element.type_reference),
                    TypeReferenceNode::Named { symbol, .. }
                        if program.symbols.builtin_type_atom(*symbol) == Some(BuiltinTypeAtom::U8)
                ));
                inferred_view = true;
            } else {
                assert!(
                    args.is_empty(),
                    "@bytes must not infer a slice element type: {args:?}"
                );
                uninferred_array = true;
            }
        }
        assert!(inferred_view && uninferred_array);
    }

    #[test]
    fn quoted_fields_infer_the_same_owned_extent_from_their_encoded_bytes() {
        let source = r#"
            data Pair<const N: u64> { left: [u8; N]; right: [u8; N]; }
            machine width<const N: u64>(value: Pair<N>) -> u64 { N }
            machine measure() -> u64 { width(Pair { left: "é", right: "ab" }) }
        "#;
        let program = checked(&[("main.omg", source)]).expect("both payloads contain two bytes");
        let application = program
            .expression_table
            .expression_entries()
            .find_map(|(_, node)| {
                let ExpressionNode::Call(call) = node else {
                    return None;
                };
                (call.target.as_str() == "width").then_some(call.authored_machine_application)
            })
            .unwrap();
        let [argument] = program
            .expression_table
            .static_machine_application_arguments(application)
        else {
            panic!("the result needs one inferred byte count");
        };
        let ExpressionNode::Integer(length) = program
            .prepare_callable_scalar_argument(
                crate::source_state::types::PrimitiveType::U64,
                argument,
            )
            .unwrap()
        else {
            panic!("the count must be an integer")
        };
        assert_eq!(length.value_bignum().unwrap().to_string(), "2");
        let unequal = source.replace(r#""ab""#, r#""a""#);
        let refusal = checked(&[("main.omg", &unequal)]).unwrap_err();
        assert!(
            format!("{refusal:?}").contains("conflicting generic arguments"),
            "{refusal:?}"
        );
    }

    #[test]
    fn prepared_statement_calls_keep_retained_body_storage_shared() {
        let mut symbols = crate::source_symbols::SymbolTableBuilder::default();
        let caller = symbols.insert_root(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Static("caller"),
        );
        let target = symbols.insert_root(
            symbols::SymbolKind::Machine,
            symbols::SymbolNameRef::Static("target"),
        );
        let symbols = symbols.finish();
        let source = crate::source_resolved::SymbolResolvedTrees {
            symbols: symbols.clone(),
            ..Default::default()
        };
        let mut program = TypedTrees {
            symbols,
            ..Default::default()
        };
        let statements = program
            .statement_table
            .insert_statements([StatementNode::Call(
                crate::source_state::statement::TableCall {
                    target_symbol: target,
                    ..Default::default()
                },
            )]);
        let states =
            program
                .tables
                .machine_states
                .insert_many([crate::source_state::state::State {
                    statement_nodes: statements,
                    ..Default::default()
                }]);
        program.push_machine(crate::source_state::machine::Machine {
            symbol: caller,
            states,
            ..Default::default()
        });
        let retained = program.clone();
        prepare(&source, &mut program, 0).unwrap();
        assert_eq!(program, retained);
        assert!(std::ptr::eq(
            program.statement_table.statement(statements.start()),
            retained.statement_table.statement(statements.start())
        ));
    }

    fn owned_call(
        program: &TypedTrees,
        owner: &str,
    ) -> (
        SymbolHandle,
        Option<AuthoredDeclarationSelectionOccurrenceId>,
    ) {
        let machine = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == owner)
            .expect("the actual caller declaration");
        let owners = crate::source_state::references::collect_program_operand_owners(program);
        let mut calls = program
            .expression_table
            .expression_entries()
            .filter_map(|(value, node)| {
                let ExpressionNode::Call(call) = node else {
                    return None;
                };
                owners
                    .expression_owners(value)
                    .any(|owner| owner == machine.symbol)
                    .then_some((call.target_symbol, call.authored_call_selection))
            })
            .collect::<Vec<_>>();
        for state in program.machine_states(machine) {
            for statement in program.statement_table.statements(state.statement_nodes) {
                match statement {
                    StatementNode::Call(call) => {
                        calls.push((call.target_symbol, call.authored_call_selection))
                    }
                    StatementNode::Transition(transition) => {
                        for target in transition.targets() {
                            if let TransitionTargetNode::Named {
                                path,
                                authored_call_selection,
                                ..
                            } = program.statement_table.transition_target(target)
                            {
                                calls.push((path.symbol, *authored_call_selection));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let [call] = calls.as_slice() else {
            panic!("one authored call in {owner}; found {}", calls.len())
        };
        *call
    }

    #[test]
    fn a_generic_sibling_with_another_arity_cannot_block_a_file_qualified_call() {
        let program = checked(&[
            (
                "kit.omg",
                "public machine read(value: u32) -> u32 { value } \
                 public machine read<T>(value: T, other: u32) -> u32 { other }",
            ),
            (
                "main.omg",
                "use kit.omg; machine matching(value: u32) -> u32 { |kit|::read(value) } \
                 machine wrong(value: bool) -> u32 { |kit|::read(value) }",
            ),
        ])
        .unwrap();
        let (target, occurrence) = owned_call(&program, "matching");
        let machine = program.machine_by_own_or_state_symbol(target).unwrap();
        assert!(program.machine_type_parameters(machine).is_empty());
        let choice = program
            .authored_declaration_selections()
            .get(occurrence.unwrap())
            .unwrap();
        assert_eq!(
            choice.target().as_resolved().unwrap().selected_symbol(),
            target
        );
        assert!(!owned_call(&program, "wrong").0.is_valid());
    }

    #[test]
    fn qualified_constant_supplies_its_declared_type_to_overload_selection() {
        let program = checked(&[(
            "main.omg",
            r#"
                public data Format [copy] { bits: u32; }
                public const Format::BINARY: Format = Format { bits: 64u32 };
                machine Meaning::read(format: Format, value: u16) -> u32 { 16u32 }
                machine Meaning::read(format: Format, value: u32) -> u32 { value }
                machine matching(value: u32) -> u32 { Meaning::read(Format::BINARY, value) }
                machine incompatible(value: bool) -> u32 { Meaning::read(Format::BINARY, value) }
            "#,
        )])
        .unwrap();
        let (target, occurrence) = owned_call(&program, "matching");
        let machine = program.machine_by_own_or_state_symbol(target).unwrap();
        let state = &program.machine_states(machine)[0];
        let formal = &program.state_parameters(state)[1];
        assert_eq!(
            program.normalized_type_identity(formal.type_reference),
            program.normalized_type_identity(state.return_type),
            "the u32 operand selects the u32 overload"
        );
        let choice = |occurrence| {
            program
                .authored_declaration_selections()
                .get(occurrence)
                .unwrap()
                .target()
        };
        assert_eq!(
            choice(occurrence.unwrap())
                .as_resolved()
                .unwrap()
                .selected_symbol(),
            target
        );
        let (target, occurrence) = owned_call(&program, "incompatible");
        assert!(!target.is_valid());
        assert!(choice(occurrence.unwrap()).as_resolved().is_none());
    }

    // These are real source calls, including their original selection rows.
    // The same declared argument types must choose the same public header in
    // value, discarded-result and terminal positions, without a body guess.
    #[test]
    fn ranges_retain_view_types_before_calls_and_exclusive_formations() {
        let program = checked(&[
            (
                "kit/overloads.omg",
                "public machine pick(value: u8) {} \
                 public machine pick(value: @[u8]) {}",
            ),
            (
                "client.omg",
                "use kit/overloads.omg as kit; machine ordinary(bytes: @mutable [u8; 3]) { |kit|::pick(bytes[..]); } \
                 machine exclusive(bytes: @mutable [u8; 3]) { sink(@mutable bytes[..]); } \
                 data Batch<const Count: u64> { storage: [u8; Count]; } \
                 machine consume_closed(row: @mutable Batch<2>) { sink(@mutable row.storage[..]); } \
                 machine consume_family<const N: u64>(row: @mutable Batch<N>) { sink(@mutable row.storage[..]); } \
                 machine sink(value: @mutable [u8]) {}",
            ),
        ])
        .expect("the source retains its range and written borrow");
        let view_access = |reference| {
            let TypeReferenceNode::Reference {
                referee, access, ..
            } = program.type_reference_table.type_reference(reference)
            else {
                panic!("the actual range result is a view")
            };
            let TypeReferenceNode::Slice { element_type } =
                program.type_reference_table.type_reference(*referee)
            else {
                panic!("the view observes the actual element slice")
            };
            let TypeReferenceNode::Named { symbol, .. } =
                program.type_reference_table.type_reference(*element_type)
            else {
                panic!("the byte element keeps its declared carrier")
            };
            assert_eq!(
                program.symbols.builtin_type_atom(*symbol),
                Some(BuiltinTypeAtom::U8)
            );
            *access
        };
        let mut ranges = 0;
        let mut formations = 0;
        for (expression, node) in program.expression_table.expression_entries() {
            let expected = match node {
                ExpressionNode::Indexed(indexed)
                    if program.expression_table.range_node(indexed.index).is_some() =>
                {
                    ranges += 1;
                    language_core::ReferenceAccess::Shared
                }
                ExpressionNode::Borrow(_) => {
                    formations += 1;
                    language_core::ReferenceAccess::Mutable
                }
                _ => continue,
            };
            assert_eq!(
                view_access(
                    program
                        .expression_table
                        .constructed_value_type_reference(expression)
                ),
                expected
            );
        }
        assert_eq!((ranges, formations), (4, 3));
        let (target, _) = owned_call(&program, "ordinary");
        let callee = program
            .machine_by_symbol(target)
            .expect("the selected view overload");
        let state = program.machine_states(callee).first().unwrap();
        assert_eq!(
            view_access(program.state_parameters(state)[0].type_reference),
            language_core::ReferenceAccess::Shared
        );
    }

    #[test]
    fn fields_select_overloads_by_their_declared_type() {
        let library = "public machine pick(value: u32) -> u32 { value } public machine pick(value: u64) -> u64 { value }";
        let client = r#"
            use choices.omg;
            data Fields { small: u32; large: u64; }
            data Outer { fields: Fields; }
            machine small(input: @mutable Outer) -> u32 { |choices|::pick(input.fields.small) }
            machine large(input: @Outer) -> u64 { |choices|::pick(input.fields.large) }
        "#;
        let program = checked(&[("choices.omg", library), ("main.omg", client)]).unwrap();
        for (owner, expected) in [
            (
                "small",
                BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(32)),
            ),
            ("large", BuiltinTypeAtom::U64),
        ] {
            let (symbol, _) = owned_call(&program, owner);
            let declaration = program
                .machine_by_symbol(symbol)
                .expect("selected overload");
            let state = &program.machine_states(declaration)[0];
            let formal = program.state_parameters(state)[0].type_reference;
            let TypeReferenceNode::Named { symbol, .. } =
                program.type_reference_table.type_reference(formal)
            else {
                panic!("expected the selected integer carrier");
            };
            assert_eq!(program.symbols.builtin_type_atom(*symbol), Some(expected));
        }
    }

    #[test]
    fn closed_call_families_bind_complete_operands_in_every_call_position() {
        let library = r#"
            public machine pick(value: u32) -> u32 { value }
            public machine pick(value: u64) -> u64 { value }
            public machine borrow(value: @u32) {}
            public machine borrow(value: @mutable u32) {}
            public machine array(values: [u32]) {}
            public machine array(values: [u64]) {}
            public machine view(values: @[u32]) {}
            public machine view(values: @[u64]) {}
        "#;
        let client = r#"
            use kit/overloads.omg as kit;
            machine expression(value: u32) -> u32 { |kit|::pick(value) }
            machine statement(value: u64) { |kit|::pick(value); }
            machine terminal(value: u32) -> u32 { transition { _ -> |kit|::pick(value) } }
            machine shared(value: @u32) { |kit|::borrow(value); }
            machine exclusive(value: @mutable u32) { |kit|::borrow(value); }
            machine array_value(value: u64) { |kit|::array([value]); }
            machine slice_view(value: @[u32]) { |kit|::view(value); }
            machine before_local(value: u32) { |kit|::pick(value); let kit: u32 = 0; }
            machine expression_before_local(value: u32) -> u32 {
                let result_value: u32 = |kit|::pick(value);
                let kit: u32 = 0;
                result_value
            }
            machine pick(value: u64) -> u64 { 0u64 }
            machine nested_precedence(value: u64) -> u64 {
                pick(value)
                machine pick(inner: u32) -> u32 { inner }
                machine pick(inner: u64) -> u64 { inner }
            }
        "#;
        let program = checked(&[("kit/overloads.omg", library), ("client.omg", client)])
            .expect("type actual source families");
        let u32_atom =
            BuiltinTypeAtom::Integer(numerics::integer_carrier::FixedInteger::unsigned(32));
        for (owner, atom, access) in [
            ("expression", u32_atom, None),
            ("before_local", u32_atom, None),
            ("expression_before_local", u32_atom, None),
            ("statement", BuiltinTypeAtom::U64, None),
            ("terminal", u32_atom, None),
            (
                "shared",
                u32_atom,
                Some(language_core::ReferenceAccess::Shared),
            ),
            (
                "exclusive",
                u32_atom,
                Some(language_core::ReferenceAccess::Mutable),
            ),
            ("array_value", BuiltinTypeAtom::U64, None),
            (
                "slice_view",
                u32_atom,
                Some(language_core::ReferenceAccess::Shared),
            ),
        ] {
            let (target, occurrence) = owned_call(&program, owner);
            let declaration = program
                .machine_by_own_or_state_symbol(target)
                .expect("one selected ordinary public declaration");
            assert!(declaration.is_public);
            let entry = &program.machine_states(declaration)[0];
            let Some([parameter]) = program.state_parameters(entry).as_array() else {
                panic!("one actual formal")
            };
            let mut reference = parameter.type_reference;
            if let Some(access) = access {
                let TypeReferenceNode::Reference {
                    referee,
                    access: actual,
                    ..
                } = program.type_reference_table.type_reference(reference)
                else {
                    panic!("reference formal")
                };
                assert_eq!(*actual, access);
                reference = *referee;
            }
            if matches!(owner, "array_value" | "slice_view") {
                let TypeReferenceNode::Slice { element_type } =
                    program.type_reference_table.type_reference(reference)
                else {
                    panic!("collection formal")
                };
                reference = *element_type;
            }
            let TypeReferenceNode::Named { symbol, .. } =
                program.type_reference_table.type_reference(reference)
            else {
                panic!("the selected declared carrier")
            };
            assert_eq!(
                program.symbols.builtin_type_atom(*symbol),
                Some(atom),
                "{owner}"
            );
            let selection = program
                .authored_declaration_selections()
                .get(occurrence.expect("authored call row"))
                .expect("same retained occurrence");
            assert_eq!(
                selection.target().as_resolved().unwrap().selected_symbol(),
                target
            );
        }
        let (target, _) = owned_call(&program, "nested_precedence");
        let owner = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "nested_precedence")
            .unwrap();
        assert_eq!(
            program.symbols.get(target).parent,
            owner.symbol,
            "the nearest nested family cannot be replaced by a root helper"
        );
    }

    #[test]
    fn result_domain_families_use_the_complete_receiving_set_and_cast_input() {
        let library = r#"
            public domain u32::Tagged;
            public domain u32::OtherTagged;
            public machine pick(value: u32) -> u32 { value }
            public machine pick(value: u32) -> u32 in Saturating { value }
            public machine pick(value: u32) -> u32 in Tagged { value }
            public machine only() -> u32 in Tagged { 0u32 }
        "#;
        let client = r#"
            machine policy(value: u32) { let selected: u32 in Saturating = pick(value); }
            machine plain(value: u32) { pick(value); }
            machine absent(value: u32) -> bool { pick(value) == value }
            machine tagged(value: u32) -> u32 in Tagged { pick(value) }
            machine added(value: u32) -> u32 in Tagged { pick(value) as +Tagged }
            machine removed(value: u32) -> u32 { pick(value) as -Saturating }
            machine unmatched(value: u32) -> u32 in OtherTagged { pick(value) }
            machine unique_missing_context() { only(); }
            machine unique_matching_context() -> u32 in Tagged { only() }
        "#;
        let unit = format!("{library}\n{client}");
        let program = checked(&[("kit/overloads.omg", &unit)])
            .expect("retain source selections without claiming their body proofs");
        for (owner, expected) in [
            ("policy", "arithmetic:Saturating"),
            ("removed", "arithmetic:Saturating"),
            ("plain", ""),
            ("absent", ""),
            ("added", ""),
        ] {
            let (target, occurrence) = owned_call(&program, owner);
            let machine = program.machine_by_own_or_state_symbol(target).expect(owner);
            let entry = &program.machine_states(machine)[0];
            assert_eq!(
                program
                    .normalized_result_dispatch_set(entry.return_type)
                    .identity(),
                expected,
                "{owner}"
            );
            assert_eq!(
                program
                    .authored_declaration_selections()
                    .get(occurrence.unwrap())
                    .unwrap()
                    .target()
                    .as_resolved()
                    .unwrap()
                    .selected_symbol(),
                target
            );
        }
        let (target, _) = owned_call(&program, "tagged");
        let selected = program.machine_by_own_or_state_symbol(target).unwrap();
        let caller = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "tagged")
            .unwrap();
        assert_eq!(
            program.normalized_result_dispatch_set(program.machine_states(selected)[0].return_type),
            program.normalized_result_dispatch_set(program.machine_states(caller)[0].return_type)
        );
        for (owner, rejects) in [
            ("unique_missing_context", true),
            ("unique_matching_context", false),
        ] {
            let machine = program
                .machines()
                .iter()
                .find(|machine| machine.name.as_str() == owner)
                .unwrap();
            assert!(
                owned_call(&program, owner).0.is_valid(),
                "retain the resolved declaration"
            );
            assert_eq!(program.deferred_refusals.iter().any(|row| row.declaration == machine.symbol
                && row.request == crate::source_state::deferred_refusals::DeferredRequest::CallResultDomainMismatch), rejects, "{owner}");
        }
        assert!(
            !owned_call(&program, "unmatched").0.is_valid(),
            "another domain set cannot supply the result"
        );
    }

    #[test]
    fn file_qualified_calls_preserve_ordinary_and_data_ownership() {
        let mut program = checked(&[
            (
                "operations.omg",
                r#"
                public machine pick(value: u32) -> u32 { value }
                public machine pick(value: u32) -> u32 in Saturating { value }
                public data Owned {}
                public machine Owned::pick(value: u32) -> u32 { value }
                public machine Owned::pick(value: u32) -> u32 in Saturating { value }
                machine data_call(value: u32) {
                    let selected: u32 in Saturating = Owned::pick(value);
                }
            "#,
            ),
            (
                "client.omg",
                r#"
                use operations.omg as ops;
                machine namespace_call(value: u32) {
                    let selected: u32 in Saturating = |ops|::pick(value);
                }
                machine foreign_data_call(value: u32) {
                    let selected: u32 in Saturating = |ops|::Owned::pick(value);
                }
            "#,
            ),
        ])
        .expect("retain real declaration forms before their body judgments");
        let (target, _) = owned_call(&program, "namespace_call");
        let selected = program
            .machine_by_own_or_state_symbol(target)
            .expect("module member selected");
        assert!(selected.attached_data.is_none());
        assert!(!selected.has_data_owner());
        assert_eq!(
            program
                .normalized_result_dispatch_set(program.machine_states(selected)[0].return_type)
                .identity(),
            "arithmetic:Saturating"
        );
        assert!(
            program
                .machines()
                .iter()
                .any(|machine| machine.has_data_owner()),
            "control has real data attachment"
        );
        assert!(
            !owned_call(&program, "foreign_data_call").0.is_valid(),
            "file qualification cannot expose a retired data-attached machine",
        );
        let (data_target, _) = owned_call(&program, "data_call");
        let data_owned = program.machine_by_own_or_state_symbol(data_target).unwrap();
        assert!(
            data_owned.has_data_owner(),
            "the retained choice still has data ownership and stage05 rejects it"
        );
        let expected = program.machine_states(data_owned)[0].return_type;
        let expression = program
            .expression_table
            .expression_entries()
            .find_map(|(value, node)| {
                matches!(node, ExpressionNode::Call(call) if call.target_symbol == data_target)
                    .then_some(value)
            })
            .unwrap();
        let mut input = CallInput::expression(&program, expression, Some(expected)).unwrap();
        assert_eq!(
            input.binding.unwrap().selected,
            data_target,
            "preserve source02's actual choice"
        );
        let caller = program
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "data_call")
            .unwrap()
            .symbol;
        assert!(
            !input.ordinary,
            "a data receiver is not an ordinary module call"
        );
        let original = (input.target, input.binding);
        select_call(
            &crate::source_resolved::SymbolResolvedTrees::default(),
            &mut program,
            &mut input,
            caller,
            &mut Vec::new(),
        )
        .unwrap();
        assert_eq!(
            (input.target, input.binding),
            original,
            "retain its actual source choice without granting a new one"
        );
        assert!(
            program
                .machine_by_own_or_state_symbol(input.target)
                .unwrap()
                .has_data_owner()
        );
    }

    #[test]
    fn closed_call_families_select_lifetime_bound_headers() {
        let library = r#"
            public data Payload<'text> [copy] { text: @'text [u8]; }
            public machine choose<'text>(value: Payload<'text>) -> u32 { 17u32 }
            public machine choose<'text>(value: @'text u32) -> u32 { 64u32 }
        "#;
        let client = r#"
            use kit/overloads.omg as kit;
            machine stored<'text>(value: |kit|::Payload<'text>) -> u32 { |kit|::choose(value) }
            machine shared(value: @u32) -> u32 { |kit|::choose(value) }
            machine incompatible(value: bool) -> u32 { |kit|::choose(value) }
            machine access_mismatch(value: @mutable u32) -> u32 { |kit|::choose(value) }
        "#;
        let program = checked(&[("kit/overloads.omg", library), ("client.omg", client)])
            .expect("select actual lifetime-bound headers from their argument carriers");
        for owner in ["stored", "shared"] {
            let (target, occurrence) = owned_call(&program, owner);
            let declaration = program
                .machine_by_own_or_state_symbol(target)
                .expect("the complete actual selects one declared header");
            assert!(declaration.is_public);
            assert_eq!(declaration.lifetime_parameters.len(), 1);
            let Some([parameter]) = program
                .state_parameters(&program.machine_states(declaration)[0])
                .as_array()
            else {
                panic!("one retained formal")
            };
            assert_eq!(
                matches!(
                    program
                        .type_reference_table
                        .type_reference(parameter.type_reference),
                    TypeReferenceNode::Reference { .. }
                ),
                owner == "shared"
            );
            assert_eq!(
                program
                    .authored_declaration_selections()
                    .get(occurrence.expect("same source call occurrence"))
                    .unwrap()
                    .target()
                    .as_resolved()
                    .unwrap()
                    .selected_symbol(),
                target
            );
        }
        for owner in ["incompatible", "access_mismatch"] {
            assert!(!owned_call(&program, owner).0.is_valid(), "{owner}");
            let declaration = program
                .machines()
                .iter()
                .find(|machine| machine.name.as_str() == owner)
                .unwrap();
            assert_eq!(
                program
                    .deferred_refusal(declaration.symbol)
                    .unwrap()
                    .request,
                crate::source_state::deferred_refusals::DeferredRequest::UnresolvedCallTarget
            );
        }
    }

    #[test]
    fn closed_call_families_refuse_missing_incompatible_access_domains_and_ambiguity() {
        let library = r#"
            public domain u32::Tagged;
            public domain u32::OtherTagged;
            public machine pick(value: u32) -> u32 { value }
            public machine pick(value: u64) -> u64 { value }
            public machine borrow(value: @u32) {}
            public machine borrow(value: @mutable u32) {}
            public machine domain_value(value: u32 in Tagged) {}
            public machine domain_value(value: u32 in OtherTagged) {}
            public machine view(values: @[u32]) {}
            public machine view(values: @[u64]) {}
            public machine scoped(value: bool) -> bool { value }
            public machine scoped(value: u8) -> u8 { value }
            trait RequiredScope {
                machine scoped(value: u32) -> u32;
                machine scoped(value: u64) -> u64;
                machine forward(value: bool) -> bool { scoped(value) }
                machine broken() { undeclared_in_default(); }
            }
            ActualScope satisfies RequiredScope {
                machine scoped(value: u32) -> u32 { value }
                machine scoped(value: u64) -> u64 { value }
            }
        "#;
        let client = r#"
            use kit/overloads.omg as kit;
            machine incompatible(value: bool) -> u32 { |kit|::pick(value) }
            machine access_mismatch(value: u32) { |kit|::borrow(value); }
            machine domain_mismatch(value: u32) { |kit|::domain_value(value); }
            machine domain_match(value: u32 in |kit|::Tagged) { |kit|::domain_value(value); }
            machine array_reference(value: @[u32; 1]) { |kit|::view(value); }
            machine parameter_shadow(kit: u32) { kit.pick(7u32); }
            machine local_shadow() { let kit: u32 = 0; kit.pick(7u32); }
            machine missing(value: u32) -> u32 { |kit|::absent(value) }
            machine pick(value: bool) -> bool { value }
            machine nested_mismatch(value: bool) -> bool {
                pick(value)
                machine pick(inner: u32) -> u32 { inner }
                machine pick(inner: u64) -> u64 { inner }
            }
        "#;
        let program = checked(&[("kit/overloads.omg", library), ("client.omg", client)])
            .expect("retain real unavailable source calls");
        // Defaults enter the ordinary machine path through an actual selected
        // implementation. An unused trait template has no typed body to inspect.
        let mut required_call = None;
        let mut unknown_call = None;
        for (handle, node) in program.expression_table.iter_expressions() {
            if let ExpressionNode::Call(call) = node {
                match call.target.as_str() {
                    "scoped" => required_call = Some(call.target_symbol),
                    "undeclared_in_default" => {
                        unknown_call = Some(program.expression_table.source_span(handle))
                    }
                    _ => {}
                }
            }
        }
        for machine in program.machines() {
            for state in program.machine_states(machine) {
                for statement in program.statement_table.statements(state.statement_nodes) {
                    if let Some(call) = statement.as_call()
                        && call.target.as_str() == "undeclared_in_default"
                    {
                        unknown_call = Some(call.source_span);
                    }
                }
            }
        }
        let required_target = required_call.expect("actual trait-default call");
        let implementation = program
            .conformances()
            .iter()
            .find(|declaration| {
                declaration
                    .alias
                    .as_ref()
                    .is_some_and(|name| name.as_str() == "ActualScope")
            })
            .expect("actual named implementation prepares the default");
        let selected = implementation
            .rows
            .iter()
            .find(|row| {
                row.realization_machine == required_target
                    || row.realization_state == required_target
            })
            .expect("the default retains its implementation's exact requirement row");
        let (owner, requirement) = program
            .trait_machine_signature(selected.requirement)
            .expect("the routed row retains its public header");
        assert_eq!(owner.symbol, implementation.trait_symbol);
        assert_eq!(selected.declaring_trait, owner.symbol);
        assert_eq!(requirement.name.as_str(), "scoped");
        assert!(
            !requirement.is_default,
            "the original scoped headers remain bodyless"
        );
        let unknown = unknown_call.expect("actual unknown name in a default body");
        assert!(
            program
                .deferred_refusals
                .iter()
                .any(|row| row.source_span == unknown
                    && row.request
                        == crate::source_state::deferred_refusals::DeferredRequest::UndeclaredCallName),
            "an unserved requirement scope must not hide an absolutely unknown name"
        );
        assert!(
            owned_call(&program, "domain_match").0.is_valid(),
            "an exact named domain matches its actual declaration"
        );
        for owner in [
            "incompatible",
            "access_mismatch",
            "domain_mismatch",
            "array_reference",
            "parameter_shadow",
            "local_shadow",
            "nested_mismatch",
            "missing",
        ] {
            assert!(
                !owned_call(&program, owner).0.is_valid(),
                "{owner} has no matching declaration"
            );
            let declaration = program
                .machines()
                .iter()
                .find(|machine| machine.name.as_str() == owner)
                .unwrap();
            let request = program
                .deferred_refusal(declaration.symbol)
                .expect("actual call remains refused")
                .request;
            assert_eq!(
                request,
                if matches!(owner, "missing" | "parameter_shadow" | "local_shadow") {
                    crate::source_state::deferred_refusals::DeferredRequest::UndeclaredCallName
                } else {
                    crate::source_state::deferred_refusals::DeferredRequest::UnresolvedCallTarget
                },
                "{owner}"
            );
        }
        let explicit = checked(&[
            (
                "left/pick.omg",
                "public machine pick(value: u32) -> u32 { value }",
            ),
            (
                "right/pick.omg",
                "public machine pick(value: u32) -> u32 { value }",
            ),
            (
                "client.omg",
                "use left/pick.omg as left; use right/pick.omg as right; machine from_left(value: u32) -> u32 { |left|::pick(value) } machine from_right(value: u32) -> u32 { |right|::pick(value) } machine unqualified(value: u32) -> u32 { pick(value) }",
            ),
        ]).unwrap();
        let left = owned_call(&explicit, "from_left").0;
        let right = owned_call(&explicit, "from_right").0;
        assert!(left.is_valid() && right.is_valid());
        assert_ne!(left, right);
        assert!(!owned_call(&explicit, "unqualified").0.is_valid());
    }
}
