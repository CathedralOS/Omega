//! Constructed values retain the types their payloads determine. Ordinary
//! calls select the expected result-domain set, then match declared inputs.
//! This forms types and selections; the lowered checker still judges fields,
//! argument admission, generic eligibility and declaration requirements.

pub(crate) mod call_selection;
mod inference;
mod operand_types;
mod package;
#[cfg(test)]
mod tests;

pub(crate) use call_selection::CallResultSelections;
use call_selection::{CallInput, infer_call, select_and_infer_call};
use inference::{
    builtin, infer_operand_bindings, infer_recording, integer_argument, reference_formation_type,
};
use operand_types::unify;

use crate::source_state::TypedTrees;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableBorrowExpression};
use crate::source_state::types::{FixedArrayLength, TypeReferenceHandle, TypeReferenceNode};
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
    // A call written as another call's operand or an operator's operand has no
    // statement of its own, so its overload family is selected here from its
    // operand types (e.g. `pick(get(x) | 2u32)` learns `get(x)` before `pick`).
    let mut operands: Vec<u32> = Vec::new();
    for &expression in &expressions {
        match program.expression_table.expression(expression) {
            ExpressionNode::Call(call) => {
                operands.extend(
                    program
                        .expression_table
                        .expression_handles(call.arguments)
                        .iter()
                        .map(|operand| operand.arena_index()),
                );
            }
            ExpressionNode::Binary(binary) => {
                operands.push(binary.left.arena_index());
                operands.push(binary.right.arena_index());
            }
            _ => {}
        }
    }
    // A constant's initializer has no statement of its own either, so
    // `const VALUE: f32 = |float|::from_bits(..)` selects its family here.
    // The materialized copy has no operand owner yet; the constant scopes it.
    let mut constant_initializers: Vec<(u32, SymbolHandle)> = Vec::new();
    for handle in program
        .roots
        .const_declarations
        .handles()
        .skip(cohort.const_declarations)
    {
        let constant = program.tables.const_declarations.get(handle);
        for initializer in [
            constant.materialized_initializer,
            constant.authored_initializer,
        ] {
            if program.expression_table.expression_is_valid(initializer) {
                operands.push(initializer.arena_index());
                constant_initializers.push((initializer.arena_index(), constant.symbol));
            }
        }
    }
    if constant_initializers.len() > 1
        && !constant_initializers.is_sorted_by_key(|(index, _)| *index)
    {
        constant_initializers.sort_unstable_by_key(|(index, _)| *index);
    }
    if operands.len() > 1 {
        if !operands.is_sorted() {
            operands.sort_unstable();
        }
        operands.dedup();
    }
    let mut packages = Vec::new();
    let mut mutated_expressions = Vec::new();
    let mut visiting = Vec::new();
    let mut declared_types = crate::types::typing_queries::DeclaredExpressionTypes::default();
    for expression in expressions {
        if let ExpressionNode::StructLiteral(literal) =
            program.expression_table.expression(expression)
            && literal.type_symbol.is_valid()
            && program
                .symbols
                .symbols()
                .nodes()
                .is_valid(literal.type_symbol)
            && program.symbols.get(literal.type_symbol).kind == symbols::SymbolKind::Data
            && let Some(data) = program.unique_data_definition_by_symbol(literal.type_symbol)
            && !data.package_parameters.is_empty()
        {
            packages.push(expression);
        }
        visiting.clear();
        infer_recording(program, expression, &mut visiting, &mut mutated_expressions)?;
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
        let Some(caller) = expression_owner(program, owners, expression).or_else(|| {
            (!constant_initializers.is_empty())
                .then(|| {
                    constant_initializers
                        .binary_search_by_key(&expression.arena_index(), |(index, _)| *index)
                        .ok()
                        .map(|position| constant_initializers[position].1)
                })
                .flatten()
        }) else {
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
                .map_err(|reason| {
                    Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::TypingRefusalKind::ConstructorInferenceInvalid,
                    )
                })?;
            program
                .expression_table
                .set_constructed_value_type_reference(expression, reference);
            mutated_expressions.push(expression);
            continue;
        }

        if let ExpressionNode::Indexed(indexed) = program.expression_table.expression(expression) {
            let collection = indexed.collection;
            let Some(collection) = declared_types.get(program, caller, collection) else {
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
        let application = if !input.target.is_valid()
            && !operands.is_empty()
            && operands.binary_search(&expression.arena_index()).is_ok()
        {
            select_and_infer_call(
                source,
                program,
                &mut input,
                caller,
                &mut mutated_expressions,
            )?
        } else {
            infer_call(program, &mut input, caller, &mut mutated_expressions)?
        };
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
            for handle in program.body_statement_handles(state.statement_nodes) {
                match program.statement_table.statement(handle) {
                    crate::source_state::statement::StatementNode::Call(call) => {
                        statements.push((
                            machine.symbol,
                            handle,
                            CallInput {
                                target: call.target_symbol,
                                trait_receiver: if call.static_requirement_dispatch.is_none()
                                    && call.machine_arguments.is_empty()
                                    && call.evidence_arguments.is_empty()
                                    && call.receiver_symbol.is_valid()
                                    && program
                                        .symbols
                                        .symbols()
                                        .nodes()
                                        .is_valid(call.receiver_symbol)
                                    && program.symbols.get(call.receiver_symbol).kind
                                        == symbols::SymbolKind::Trait
                                    && program
                                        .trait_definition_by_symbol(call.receiver_symbol)
                                        .is_some()
                                {
                                    call.receiver_symbol
                                } else {
                                    SymbolHandle::invalid()
                                },
                                name: call.target.clone(),
                                application: call.authored_machine_application,
                                explicit: !call.machine_arguments.is_empty(),
                                ordinary: call.receiver.is_empty()
                                    && !call.static_machine_parameter.is_valid()
                                    && call.static_requirement_dispatch.is_none()
                                    && call.installed_interrupt_operation.is_none()
                                    && call.machine_arguments.is_empty()
                                    && call.evidence_arguments.is_empty(),
                                explicit_nominal: call.receiver.is_empty()
                                    && !call.static_machine_parameter.is_valid()
                                    && call.static_requirement_dispatch.is_none()
                                    && call.installed_interrupt_operation.is_none()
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
                            if path.symbol.is_valid()
                                || path.receiver_symbol.is_valid()
                                || static_machine_parameter.is_valid()
                                || !evidence_arguments.is_empty()
                            {
                                continue;
                            }
                            let [name] = program.statement_table.name_path_members(path.members)
                            else {
                                continue;
                            };
                            terminal_calls.push((
                                machine.symbol,
                                target_handle,
                                CallInput {
                                    target: path.symbol,
                                    trait_receiver: SymbolHandle::invalid(),
                                    name: name.clone(),
                                    application: Default::default(),
                                    explicit: false,
                                    ordinary: true,
                                    explicit_nominal: false,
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
        let application =
            select_and_infer_call(source, program, &mut input, caller, &mut statement_mutated)?;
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
        select_and_infer_call(source, program, &mut input, caller, &mut statement_mutated)?;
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
        .filter_map(|(expression, node)| match node {
            ExpressionNode::Indexed(_) => Some((expression, None)),
            ExpressionNode::Borrow(borrow)
                if !program.type_reference_table.contains_type_reference(
                    program
                        .expression_table
                        .constructed_value_type_reference(expression),
                ) =>
            {
                Some((expression, Some(*borrow)))
            }
            _ => None,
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
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::ConstructorInferenceInvalid)
            })?;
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
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::TypingRefusalKind::ConstructorInferenceInvalid)
        })?;
    program
        .expression_table
        .set_constructed_value_type_reference(expression, view);
    Ok(true)
}

pub(super) fn expression_owner(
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
