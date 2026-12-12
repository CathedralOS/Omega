use crate::expressions::statement::{LocalTypes, lower_statement_into};
use crate::lowerer::Lowerer;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::tables::{expression_table, statement_table_mut};
use diagnostics::{Diagnostic, TypingRefusalKind};
use language_core::CallOperationalAcknowledgementOrigin;
use symbols::SymbolHandle;
use typed::expression::ExpressionHandle;

pub(crate) fn lower_state_declaration(
    lowerer: &mut Lowerer,
    state: &resolved::state::State,
) -> Result<typed::state::State, Diagnostic> {
    let mut typed_state = typed::state::State {
        symbol: state.symbol,
        name: crate::lowerer::name::lower_name(&state.name),
        parameters: Default::default(),
        return_type: crate::types::type_reference::lower_return_type(lowerer, &state.return_type)?,
        contracts: Default::default(),
        statement_nodes: Default::default(),
    };

    let domain_constrained_parameters =
        crate::contracts::parameter_domains::lower_state_parameters_collecting_domain_constraints(
            lowerer,
            state.parameters,
            |typed_trees, parameter| typed_trees.push_state_parameter(&mut typed_state, parameter),
        )?;

    for contract in lowerer.source_trees.signature_contracts(state.contracts) {
        let contract = crate::contracts::proof_facts::lower_signature_contract(lowerer, contract)?;
        lowerer
            .typed_trees
            .push_state_contract(&mut typed_state, contract);
    }

    crate::contracts::parameter_domains::push_domain_membership_contracts(
        lowerer,
        domain_constrained_parameters,
        |typed_trees, contract| typed_trees.push_state_contract(&mut typed_state, contract),
    );

    Ok(typed_state)
}

pub(crate) fn complete_state_body(
    lowerer: &mut Lowerer,
    state: &resolved::state::State,
    typed_state: &mut typed::state::State,
) -> Result<(), Diagnostic> {
    if typed_state.symbol != state.symbol || !typed_state.statement_nodes.is_empty() {
        return Err(Diagnostic::error(
            "internal compiler error: completed state body does not match its recorded declaration",
        )
        .with_refusal_kind(TypingRefusalKind::SeededContinuationMismatch));
    }
    let statements = lowerer.source_trees.state_body(state);
    if statements.is_empty() && lowerer.typed_trees.state_parameters(typed_state).is_empty() {
        if !lowerer.pending_blocks.is_empty() {
            return Err(Diagnostic::error(
                "internal compiler error: block expression typed outside its enclosing statement",
            )
            .with_refusal_kind(TypingRefusalKind::BlockValuePositionInvalid));
        }
        return Ok(());
    }
    let locals = LocalTypes::new(
        &lowerer.typed_trees,
        typed_state,
        lowerer.source_trees,
        statements,
    )?;
    let outer = std::mem::replace(&mut lowerer.local_types, locals);
    let result = lower_body_statements(lowerer, typed_state, statements);
    lowerer.local_types = outer;
    result
}

fn lower_body_statements(
    lowerer: &mut Lowerer,
    typed_state: &mut typed::state::State,
    statements: &[resolved::statement::StatementNode],
) -> Result<(), Diagnostic> {
    let mut pending = Vec::with_capacity(statements.len());
    for (index, statement) in statements.iter().enumerate() {
        let closes_run = matches!(statement,
            resolved::statement::StatementNode::Transition(transition) if transition.ends_dispatch
        ) || !matches!(
            statements.get(index + 1),
            Some(resolved::statement::StatementNode::Transition(_))
        );
        if let resolved::statement::StatementNode::ProofOutputBindingStatement(package) = statement
        {
            let call =
                crate::expressions::expression::lower_expression_handle(lowerer, package.call)?;
            let runtime_call_statement_index = package
                .bindings
                .iter()
                .any(|binding| {
                    binding.output_field.as_str() == "value" && binding.binding.as_str() != "_"
                })
                .then(|| {
                    pending
                        .len()
                        .checked_sub(1)
                        .expect("a proof-output Type value has its synthesized local first")
                });
            let runtime_call_statement_index = if runtime_call_statement_index.is_some() {
                runtime_call_statement_index
            } else if proof_output_call_requires_execution(lowerer, call) {
                let statement_index = pending.len();
                let call = proof_output_runtime_call(lowerer, call)?;
                pending.push(typed::statement::StatementNode::Call(Box::new(call)));
                Some(statement_index)
            } else {
                None
            };
            lowerer
                .typed_trees
                .proof_output_calls
                .push(typed::ProofOutputCall {
                    machine_symbol: package.machine_symbol,
                    state_symbol: package.state_symbol,
                    statement_index: pending.len(),
                    source_statement_index: package.statement_index,
                    runtime_call_statement_index,
                    bindings: package
                        .bindings
                        .iter()
                        .map(|binding| typed::ProofOutputSelector {
                            output_field: crate::lowerer::name::lower_name(&binding.output_field),
                            binding: crate::lowerer::name::lower_name(&binding.binding),
                        })
                        .collect(),
                    call,
                });
            continue;
        }
        lower_statement_into(lowerer, statement, closes_run, &mut pending)?;
    }

    // Every block value is typed by the statement that holds it.
    if !lowerer.pending_blocks.is_empty() {
        return Err(Diagnostic::error(
            "internal compiler error: block expression typed outside its enclosing statement",
        )
        .with_refusal_kind(TypingRefusalKind::BlockValuePositionInvalid));
    }
    typed_state.statement_nodes =
        statement_table_mut(&mut lowerer.typed_trees).insert_statements(pending);
    Ok(())
}

fn find_state_by_symbol(
    source_trees: &resolved::SymbolResolvedTrees,
    target_symbol: SymbolHandle,
) -> Option<(&resolved::machine::Machine, &resolved::state::State)> {
    if !target_symbol.is_valid() {
        return None;
    }
    if source_trees
        .symbols
        .symbols()
        .nodes()
        .is_valid(target_symbol)
    {
        let owner = source_trees.symbols.get(target_symbol).parent;
        if let Some(machine) = source_trees.machine(owner)
            && let Some(state) = source_trees
                .machine_state_handles(machine.states)
                .iter()
                .map(|state| source_trees.machine_state(*state))
                .find(|state| state.symbol == target_symbol)
        {
            return Some((machine, state));
        }
    }
    source_trees.machines.iter().find_map(|machine| {
        source_trees
            .machine_state_handles(machine.states)
            .iter()
            .map(|state| source_trees.machine_state(*state))
            .find(|state| state.symbol == target_symbol)
            .map(|state| (machine, state))
    })
}

fn proof_output_call_requires_execution(lowerer: &Lowerer, call: ExpressionHandle) -> bool {
    let typed::expression::ExpressionNode::Call(call) =
        lowerer.typed_trees.expression_table.expression(call)
    else {
        return true;
    };
    let Some((machine, state)) = find_state_by_symbol(lowerer.source_trees, call.target_symbol)
    else {
        return true;
    };

    state.return_type.is_none()
        && (machine.supply_mode != source_declarations::MachineSupplyMode::CheckedBody
            || lowerer
                .source_trees
                .machine_state_handles(machine.states)
                .len()
                != 1
            || !state.statement_nodes.is_empty())
}

fn proof_output_runtime_call(
    lowerer: &mut Lowerer,
    call_handle: ExpressionHandle,
) -> Result<typed::statement::TableCall, Diagnostic> {
    let source_span = expression_table(&lowerer.typed_trees).source_span(call_handle);
    let (runtime_call, operational_acknowledgement, receiver_handle) = {
        let typed::expression::ExpressionNode::Call(call) =
            expression_table(&lowerer.typed_trees).expression(call_handle)
        else {
            return Err(
                Diagnostic::error("proof-output binding requires a direct call")
                    .with_refusal_kind(TypingRefusalKind::ProofOutputBindingInvalid),
            );
        };
        (
            call.runtime_call,
            call.operational_acknowledgement,
            call.receiver,
        )
    };
    let mut call_occurrence_count: usize = 0;
    let mut single_call_occurrence = None;
    for occurrence in
        expression_table(&lowerer.typed_trees).authored_selection_occurrences(call_handle)
    {
        let Some(selection) = lowerer
            .typed_trees
            .authored_declaration_selections()
            .get(occurrence)
        else {
            return Err(Diagnostic::error(format!(
                "internal compiler error: proof-output call references unknown selection occurrence {}",
                occurrence.ordinal(),
            ))
            .with_refusal_kind(TypingRefusalKind::ProofOutputBindingInvalid));
        };
        if selection.kind() == crate::declaration_selection::AuthoredDeclarationSelectionKind::Call
        {
            if call_occurrence_count == 0 {
                single_call_occurrence = Some(occurrence);
            }
            call_occurrence_count += 1;
        }
    }
    let authored_call_selection = match (runtime_call, operational_acknowledgement.origin) {
        (Some(_), _) => None,
        (None, CallOperationalAcknowledgementOrigin::Source) => {
            if call_occurrence_count != 1 {
                return Err(Diagnostic::error(format!(
                    "internal compiler error: proof-output call recorded {call_occurrence_count} call selections; expected 1",
                ))
                .with_refusal_kind(TypingRefusalKind::ProofOutputBindingInvalid));
            }
            single_call_occurrence
        }
        (None, CallOperationalAcknowledgementOrigin::CompilerSynthesized) => None,
    };
    let (receiver_root_symbol, receiver_symbol, receiver_members) = if runtime_call.is_some() {
        (SymbolHandle::invalid(), SymbolHandle::invalid(), Vec::new())
    } else {
        proof_output_receiver_parts(&lowerer.typed_trees, receiver_handle).ok_or_else(|| {
            Diagnostic::error("proof-output call receiver must be a name path")
                .with_refusal_kind(TypingRefusalKind::ProofOutputBindingInvalid)
        })?
    };
    let mut receiver = arena::HandleSpan::empty();
    for member in receiver_members {
        statement_table_mut(&mut lowerer.typed_trees).push_name_path_member(&mut receiver, member);
    }
    let tables = &mut lowerer.typed_trees.tables;
    let typed::expression::ExpressionNode::Call(call) =
        tables.expression_table.expression(call_handle)
    else {
        unreachable!("validated call expression above");
    };
    let arguments = tables.statement_table.insert_expression_handles(
        tables
            .expression_table
            .expression_handles(call.arguments)
            .iter()
            .copied(),
    );
    Ok(typed::statement::TableCall {
        runtime_call,
        unresolved_name: tables.expression_table.unresolved_name(call_handle),
        installed_interrupt_operation: call.installed_interrupt_operation.clone(),
        authored_machine_application: call.authored_machine_application,
        receiver_root_symbol,
        receiver_symbol,
        target_symbol: call.target_symbol,
        receiver,
        target: call.target.clone(),
        static_machine_parameter: call.static_machine_parameter,
        static_requirement_dispatch: call.static_requirement_dispatch.clone(),
        machine_arguments: call.machine_arguments.clone(),
        arguments,
        evidence_arguments: call.evidence_arguments.clone(),
        operational_acknowledgement,
        discards_result: false,
        source_span,
        authored_call_selection,
        reflected_field_origin: None,
    })
}

fn proof_output_receiver_parts(
    program: &typed::TypedTrees,
    expression: ExpressionHandle,
) -> Option<(SymbolHandle, SymbolHandle, Vec<typed::name::Identifier>)> {
    if !expression.is_valid() {
        return Some((SymbolHandle::invalid(), SymbolHandle::invalid(), Vec::new()));
    }
    match program.expression_table.expression(expression) {
        typed::expression::ExpressionNode::Borrow(inner) => {
            proof_output_receiver_parts(program, inner.target)
        }
        typed::expression::ExpressionNode::Name(path) => Some((
            path.head_symbol,
            path.symbol,
            expression_table(program)
                .name_path_members(path.members)
                .to_vec(),
        )),
        typed::expression::ExpressionNode::Member(member) => {
            let (root, _, mut members) = proof_output_receiver_parts(program, member.receiver)?;
            members.push(member.member.clone());
            Some((root, member.selection.field_symbol(), members))
        }
        _ => None,
    }
}
