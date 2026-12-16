use crate::source_symbols::SymbolTable;
use arena::RetainedArena as Arena;
use symbols::{SymbolHandle, SymbolKind};

use crate::names::expressions::{
    assign_expression_span_symbols, assign_statement_expression_symbols,
};
use crate::names::paths::resolve_lexical_members;
use crate::names::scopes::MachineScope;
use crate::names::targets::{
    assign_call_machine_argument_symbols, assign_transition_target_symbols,
    resolve_call_target_symbol,
};
use crate::names::type_references::assign_type_reference_symbol_with_locals_and_constraints;
use crate::source_resolved::statement::TransitionGuard;

pub(in crate::names) fn assign_local_type_symbols(
    machine: &MachineScope<'_>,
    parameters: &[crate::source_resolved::signature::StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut crate::source_resolved::expression::ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<crate::source_resolved::types::DomainConstraint>,
    reference: &mut crate::source_resolved::types::TypeReference,
    symbols: &SymbolTable,
) {
    assign_type_reference_symbol_with_locals_and_constraints(
        symbols,
        child_type_references,
        type_constraints,
        machine.type_parameters,
        reference,
    );
    crate::names::type_references::assign_type_value_expression_symbols(
        symbols,
        machine,
        parameters,
        state_symbol,
        expression_table,
        child_type_references,
        reference,
    );
}

/*
    Assigns symbols across a statement slice so each statement sees only its
    stamped predecessors: receivers and locals may name earlier statements,
    never their own binding or a later one.
*/
pub(in crate::names) fn assign_statement_slice_symbols(
    machine_scope: &MachineScope<'_>,
    statements: &mut [crate::source_resolved::statement::Statement],
    parameters: &[crate::source_resolved::signature::StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut crate::source_resolved::expression::ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<crate::source_resolved::types::DomainConstraint>,
    statement_path_members: &mut Arena<crate::source_resolved::name::DiagnosticName>,
    symbols: &SymbolTable,
) {
    for index in 0..statements.len() {
        let (prior_statements, remaining) = statements.split_at_mut(index);
        let scope = MachineScope {
            prior_statements,
            ..*machine_scope
        };
        assign_statement_symbols(
            &scope,
            parameters,
            state_symbol,
            expression_table,
            child_type_references,
            type_constraints,
            statement_path_members,
            &mut remaining[0],
            symbols,
        );
    }
}

pub(in crate::names) fn assign_statement_symbols(
    machine: &MachineScope<'_>,
    parameters: &[crate::source_resolved::signature::StateParameter],
    state_symbol: SymbolHandle,
    expression_table: &mut crate::source_resolved::expression::ExpressionTable,
    child_type_references: &mut crate::source_resolved::types::TypeReferenceArena,
    type_constraints: &Arena<crate::source_resolved::types::DomainConstraint>,
    statement_path_members: &mut Arena<crate::source_resolved::name::DiagnosticName>,
    statement: &mut crate::source_resolved::statement::Statement,
    symbols: &SymbolTable,
) {
    let visible = crate::names::scopes::with_local_openings(
        machine.type_parameters,
        child_type_references,
        machine.prior_statements,
    );
    let machine = &MachineScope {
        type_parameters: &visible,
        ..*machine
    };
    macro_rules! assign_expr {
        ($expression:expr) => {
            assign_statement_expression_symbols(
                symbols,
                machine,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                $expression,
            )
        };
    }

    match statement {
        crate::source_resolved::statement::Statement::Assembly(_) => {}
        crate::source_resolved::statement::Statement::RootBinding(binding) => {
            assign_expr!(binding.receiver);
            if binding.implementation_operand.is_valid() {
                assign_expr!(binding.implementation_operand);
                let described = match expression_table.expression(binding.implementation_operand) {
                    crate::source_resolved::expression::ExpressionNode::Name(path) => matches!(
                        symbols.get(path.symbol).kind,
                        SymbolKind::Local | SymbolKind::Parameter | SymbolKind::Field
                    ),
                    _ => true,
                };
                if !described {
                    binding.implementation_operand =
                        crate::source_resolved::expression::ExpressionHandle::invalid();
                }
            }
        }
        crate::source_resolved::statement::Statement::AssemblyFact(fact) => {
            assign_expr!(fact.expression);
        }
        crate::source_resolved::statement::Statement::Assignment(assignment) => {
            assign_expr!(assignment.target);
            assign_expr!(assignment.value);
        }
        crate::source_resolved::statement::Statement::Call(call) => {
            if call.callee.is_valid() {
                assign_expr!(call.callee);
            }
            assign_expression_span_symbols(
                symbols,
                machine,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                call.arguments,
            );
            if !call.receiver.is_empty() {
                let members = statement_path_members.span_or_empty(call.receiver);
                let (root, symbol) = resolve_lexical_members(symbols, machine, parameters, members);
                call.receiver_root_symbol = root;
                call.receiver_symbol = symbol;
            }

            let value_callee = crate::source_resolved::callable_values::callee_uses_value_binding(
                symbols,
                expression_table,
                call.callee,
            );
            call.target_symbol = if value_callee {
                SymbolHandle::invalid()
            } else {
                crate::names::targets::normalize_statement_module_call(
                    symbols,
                    machine.type_parameters,
                    statement_path_members,
                    call,
                )
                .unwrap_or_else(|| {
                    resolve_call_target_symbol(
                        machine,
                        parameters,
                        !call.receiver.is_empty(),
                        call.receiver_symbol,
                        &call.target,
                        child_type_references,
                        symbols,
                    )
                })
            };
            call.unresolved_name = if value_callee || call.target_symbol.is_valid() {
                Default::default()
            } else {
                crate::names::expressions::unresolved_call_name(
                    symbols,
                    machine,
                    parameters,
                    statement_path_members.span_or_empty(call.receiver),
                    call.receiver_symbol,
                    &call.target,
                )
            };
            if !call.machine_arguments.is_empty() {
                crate::names::expressions::assign_static_arguments_type_symbols(
                    symbols,
                    machine,
                    parameters,
                    state_symbol,
                    expression_table,
                    child_type_references,
                    &call.machine_arguments,
                );
                assign_call_machine_argument_symbols(
                    symbols,
                    machine,
                    state_symbol,
                    expression_table,
                    child_type_references,
                    &call.target,
                    call.target_symbol,
                    !call.receiver.is_empty(),
                    &mut call.storage.machine_arguments,
                );
            }
        }
        crate::source_resolved::statement::Statement::ProofOutputBindingStatement(binding) => {
            binding.machine_symbol = machine.symbol;
            binding.state_symbol = state_symbol;
            assign_expr!(binding.call);
        }
        crate::source_resolved::statement::Statement::Expression(expression)
        | crate::source_resolved::statement::Statement::Evaluate { expression, .. } => {
            assign_expr!(*expression);
        }
        crate::source_resolved::statement::Statement::LocalData(local_data) => {
            assign_local_type_symbols(
                machine,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                type_constraints,
                &mut local_data.type_reference,
                symbols,
            );
            if local_data.role == language_core::LocalBindingRole::RecordPattern
                && let crate::source_resolved::types::TypeReference::Named { symbol, name, .. } =
                    &mut local_data.type_reference
                && !symbol.is_valid()
                && let Some((owner, case)) = name.as_str().rsplit_once("::")
            {
                let reference = name.source_span();
                if let crate::source_symbols::SymbolLookup::Unique(owner_symbol) = symbols
                    .lookup_top_level_by_name_and_kinds_from_source_matching(
                        owner,
                        &[SymbolKind::Data],
                        reference,
                        |candidate| {
                            crate::names::lookup::child_symbol_by_kinds(
                                symbols,
                                candidate,
                                &[SymbolKind::Variant],
                                case,
                            )
                            .is_valid()
                        },
                    )
                {
                    let variant = crate::names::lookup::child_symbol_by_kinds(
                        symbols,
                        owner_symbol,
                        &[SymbolKind::Variant],
                        case,
                    );
                    if variant.is_valid() {
                        *symbol = variant;
                    }
                }
            }
            if local_data.initial_value.is_valid() {
                assign_expr!(local_data.initial_value);
            }
        }
        crate::source_resolved::statement::Statement::Transition(transition) => {
            use crate::source_resolved::expression::{
                BinaryOperator, ExpressionHandle, ExpressionNode, TableBinaryExpression,
                TableMembershipExpression,
            };
            if !transition.patterns.is_empty() {
                let original_guard = transition
                    .source_guard
                    .clone()
                    .unwrap_or_else(|| transition.guard.clone());
                transition.source_guard = Some(original_guard.clone());
                let mut selected_guard = None;
                for retained in transition.patterns.iter_mut() {
                    if retained.pattern.application_type.is_valid() {
                        crate::names::type_references::reassign_type_reference_symbols_and_values(
                            symbols,
                            machine,
                            parameters,
                            state_symbol,
                            expression_table,
                            child_type_references,
                            retained.pattern.application_type,
                        );
                    }
                    assign_expr!(retained.subject);
                    crate::names::expressions::assign_pattern_head_symbols(
                        symbols,
                        machine,
                        parameters,
                        state_symbol,
                        expression_table,
                        child_type_references,
                        retained.pattern.head,
                    );
                    if let Some((head, application)) =
                        crate::names::lookup::normalize_payload_free_head(
                            symbols,
                            expression_table,
                            retained.pattern.head,
                        )
                    {
                        retained.pattern.head = head;
                        if !retained.pattern.application_type.is_valid() {
                            retained.pattern.application_type = application;
                        }
                    }
                    let head = expression_table
                        .name_path_node(retained.pattern.head)
                        .copied();
                    let selected = head.map(|head| head.symbol).unwrap_or_default();
                    for position in 0..retained.pattern.fields.count() {
                        let handle = retained.pattern.fields.handle_at(position);
                        let field = &expression_table.match_fields(retained.pattern.fields)
                            [position as usize];
                        let symbol = crate::names::expression_paths::pattern_field_symbol(
                            symbols,
                            selected,
                            field.member.as_str(),
                        );
                        expression_table.match_field_mut(handle).field_symbol = symbol;
                    }
                    assign_expr!(retained.pattern.condition);
                    if retained.pattern.subject_binding.is_valid()
                        && !retained.pattern.guard.is_valid()
                    {
                        continue;
                    }
                    let mut scalar_value = false;
                    let domain =
                        selected.is_valid() && symbols.get(selected).kind == SymbolKind::Domain;
                    let has_domain_test = domain
                        && crate::names::expressions::leading_domain_membership(
                            expression_table,
                            retained.pattern.condition,
                            selected,
                        )
                        .is_some_and(|test| test.is_pattern && test.value == retained.subject);
                    let test = if has_domain_test {
                        None
                    } else if selected.is_valid()
                        && matches!(
                            symbols.get(selected).kind,
                            SymbolKind::Variant | SymbolKind::Domain
                        )
                    {
                        let is_case = symbols.get(selected).kind == SymbolKind::Variant;
                        Some(expression_table.insert(ExpressionNode::Membership(
                            TableMembershipExpression {
                                is_pattern: true,
                                value: retained.subject,
                                domain: head.expect("selected pattern head").members,
                                domain_arguments: arena::HandleSpan::empty(),
                                domain_symbol: if is_case {
                                    SymbolHandle::invalid()
                                } else {
                                    selected
                                },
                                case_type_symbol: if is_case {
                                    symbols.get(selected).parent
                                } else {
                                    SymbolHandle::invalid()
                                },
                                case_symbol: if is_case {
                                    selected
                                } else {
                                    SymbolHandle::invalid()
                                },
                            },
                        )))
                    } else if !retained.is_structural && retained.pattern.head.is_valid() {
                        scalar_value = true;
                        let test = expression_table.insert(ExpressionNode::Binary(
                            TableBinaryExpression {
                                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                                negation: false,
                                left: retained.subject,
                                operator: BinaryOperator::Equal,
                                right: retained.pattern.head,
                            },
                        ));
                        // A scalar pattern selects ordinary equality at its
                        // head. Retain that source question so policy and
                        // user declarations use the same selection owner.
                        expression_table.set_source_span(
                            test,
                            expression_table.source_span(retained.pattern.head),
                        );
                        if let Some(exposure) =
                            expression_table.authored_expression_exposure(retained.pattern.head)
                        {
                            expression_table.set_authored_expression_exposure(test, exposure);
                        }
                        if let Some(partition) =
                            expression_table.compiler_selection_partition(retained.pattern.head)
                        {
                            expression_table.set_compiler_selection_partition(test, partition);
                        }
                        Some(test)
                    } else {
                        None
                    };
                    let axis = if let Some(test) = test {
                        if matches!(
                            expression_table.expression(retained.pattern.condition),
                            ExpressionNode::Boolean(true)
                        ) {
                            test
                        } else {
                            expression_table.insert(ExpressionNode::Binary(TableBinaryExpression {
                                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                                negation: false,
                                left: test,
                                operator: BinaryOperator::And,
                                right: retained.pattern.condition,
                            }))
                        }
                    } else {
                        retained.pattern.condition
                    };
                    if scalar_value {
                        // The comparison now owns the value expression and its
                        // source choice. Later readers consume that condition;
                        // only case/domain patterns retain a nominal head.
                        retained.pattern.head = ExpressionHandle::invalid();
                        retained.pattern.condition = axis;
                    } else if domain {
                        // Both dispatch forms keep the checked membership test on
                        // the arm. A bare domain head requests no field bindings.
                        retained.pattern.condition = axis;
                        if !retained.is_structural {
                            retained.pattern.has_rest = true;
                        }
                    }
                    selected_guard = Some(if let Some(prior) = selected_guard {
                        expression_table.insert(ExpressionNode::Binary(TableBinaryExpression {
                            policy: numerics::arithmetic::ArithmeticDomain::Exact,
                            negation: false,
                            left: prior,
                            operator: BinaryOperator::And,
                            right: axis,
                        }))
                    } else {
                        axis
                    });
                }
                if let Some(test) = selected_guard {
                    transition.guard = TransitionGuard::When(match original_guard {
                        TransitionGuard::Always => test,
                        TransitionGuard::When(predicate) => {
                            expression_table.insert(ExpressionNode::Binary(TableBinaryExpression {
                                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                                negation: false,
                                left: test,
                                operator: BinaryOperator::And,
                                right: predicate,
                            }))
                        }
                    });
                }
            }

            if let TransitionGuard::When(expression) = &mut transition.guard {
                assign_expr!(*expression);
            }
            assign_transition_target_symbols(
                machine,
                parameters,
                state_symbol,
                expression_table,
                child_type_references,
                statement_path_members,
                &mut transition.target,
                symbols,
            );
            if let Some(continuation) = &mut transition.continuation {
                assign_transition_target_symbols(
                    machine,
                    parameters,
                    state_symbol,
                    expression_table,
                    child_type_references,
                    statement_path_members,
                    continuation,
                    symbols,
                );
            }
        }
    }
}
