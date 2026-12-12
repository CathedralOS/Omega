use crate::expressions::proposition::is_proposition_call_target;
use crate::lowerer::Lowerer;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::tables::{expression_table_mut, resolved_statements};
use diagnostics::{Diagnostic, TypingRefusalKind};
use typed::statement::StatementNode;

use super::arguments::{lower_statement_argument_span, lower_statement_path_members};

pub(crate) fn lower_call_statement(
    lowerer: &mut Lowerer,
    call: &resolved::statement::TableCall,
) -> Result<StatementNode, Diagnostic> {
    let mut node = lower_call(lowerer, call)?;
    if !call.lifetime_arguments.is_empty() {
        let source = Some(lowerer.source_trees);
        match &mut node {
            StatementNode::Call(typed_call) => {
                typed_call.authored_machine_application =
                    crate::signatures::lexical_context::pin_call_lifetimes(
                        source,
                        &mut lowerer.typed_trees,
                        lowerer.source_owner,
                        typed::references::StaticArgumentCall::Statement(typed_call),
                        &call.lifetime_arguments,
                    )?;
            }
            StatementNode::Expression(expression) => {
                crate::signatures::lexical_context::pin_expression_lifetimes(
                    source,
                    &mut lowerer.typed_trees,
                    lowerer.source_owner,
                    *expression,
                    &call.lifetime_arguments,
                )?;
            }
            _ => {
                return Err(
                    Diagnostic::error("explicit call lifetimes need a declared target")
                        .with_refusal_kind(TypingRefusalKind::InvalidLifetimeArgument)
                        .with_source_span(call.target.source_span()),
                );
            }
        }
    }
    Ok(node)
}

fn lower_call(
    lowerer: &mut Lowerer,
    call: &resolved::statement::TableCall,
) -> Result<StatementNode, Diagnostic> {
    if crate::expressions::runtime_callables::callee_is_value(
        Some(lowerer.source_trees),
        &lowerer.source_trees.tables.bodies.expressions,
        call.callee,
    ) {
        return Ok(StatementNode::Call(Box::new(lower_runtime_value_call(
            lowerer, call,
        )?)));
    }
    let table = resolved_statements(lowerer.source_trees);
    let arguments = table.expression_handles(call.arguments);
    let operand = match arguments {
        [operand] => Some(*operand),
        _ => None,
    };
    if call.machine_arguments.is_empty()
        && call.evidence_arguments.is_empty()
        && let Some(request) = crate::expressions::product_queries::description_request(
            lowerer.source_trees,
            &mut lowerer.typed_trees,
            crate::tables::resolved_expressions(lowerer.source_trees),
            call.target_symbol,
            (!call.receiver.is_empty()).then_some(call.receiver_symbol),
            operand,
            call.target.source_span(),
        )?
    {
        let expression = crate::expressions::build_selections::lower(
            lowerer.source_trees,
            &mut lowerer.typed_trees,
            request.request,
            request.inputs,
            lowerer.source_owner,
            Vec::new(),
            call.operational_acknowledgement,
        )?;
        if let Some(occurrence) = call.authored_call_selection
            && let typed::expression::ExpressionNode::Call(generated) =
                lowerer.typed_trees.expression_table.expression(expression)
        {
            let selected = generated.target_symbol;
            crate::expressions::call_and_product_selections::bind_generated_call_selection(
                &mut lowerer.typed_trees,
                occurrence,
                selected,
            )?;
        }
        return Ok(StatementNode::Expression(expression));
    }
    if let Some(operation) = crate::expressions::product_queries::operation(
        lowerer.source_trees,
        call.target_symbol,
        (!call.receiver.is_empty()).then_some(call.receiver_symbol),
    ) {
        if !call.machine_arguments.is_empty() || !call.evidence_arguments.is_empty() {
            return Err(Diagnostic::error(
                "Product queries accept only their ordinary value arguments",
            )
            .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid));
        }
        let mut lowered = lower_direct_call(lowerer, call)?;
        let protocol = lowerer
            .source_trees
            .trait_definition(operation.namespace)
            .ok_or_else(|| {
                Diagnostic::error("Product query lost its toolchain protocol")
                    .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
            })?;
        lowered.receiver = Default::default();
        lowerer.typed_trees.statement_table.push_name_path_member(
            &mut lowered.receiver,
            crate::lowerer::name::lower_name(&protocol.name),
        );
        lowered.receiver_root_symbol = operation.namespace;
        lowered.receiver_symbol = operation.namespace;
        lowered.target_symbol = operation.target;
        let signature = lowerer
            .source_trees
            .trait_machine_signatures(protocol.machines)
            .iter()
            .find(|signature| signature.symbol == operation.target)
            .ok_or_else(|| {
                Diagnostic::error("Product query lost its exact operation")
                    .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
            })?;
        lowered.target = crate::lowerer::name::lower_name(&signature.name);
        if let Some(occurrence) = call.authored_call_selection
            && !crate::expressions::call_and_product_selections::bind_generated_call_selection(
                &mut lowerer.typed_trees,
                occurrence,
                operation.target,
            )?
        {
            // The author named the declared query of the prelude; the
            // protocol call typing spells is not that call.
            lowered.authored_call_selection = None;
        }
        return Ok(StatementNode::Call(Box::new(lowered)));
    }
    if let Some(request) = crate::expressions::product_selections::request(
        lowerer.source_trees,
        &mut lowerer.typed_trees,
        lowerer.type_reference_exposure,
        &call.authored_static_argument_selections,
        call.receiver_symbol,
        call.target_symbol,
        call.target.as_str(),
        &call.machine_arguments,
        call.arguments.len(),
        call.evidence_arguments.len(),
        call.target.source_span(),
    )? {
        let mut occurrences = Vec::with_capacity(
            usize::from(call.authored_call_selection.is_some())
                + call.authored_static_argument_selections.len(),
        );
        if let Some(occurrence) = call.authored_call_selection {
            occurrences.push(occurrence);
        }
        occurrences.extend(call.authored_static_argument_selections.iter().copied());
        let argument_count = call.arguments.len();
        let mut arguments = Vec::with_capacity(argument_count);
        for argument_index in 0..argument_count {
            let argument = resolved_statements(lowerer.source_trees)
                .expression_handles(call.arguments)[argument_index];
            arguments.push(super::arguments::lower_statement_expression(
                lowerer, argument,
            )?);
        }
        let expression = crate::expressions::build_selections::lower(
            lowerer.source_trees,
            &mut lowerer.typed_trees,
            request.request,
            request.inputs,
            lowerer.source_owner,
            arguments,
            call.operational_acknowledgement,
        )?;
        if let Some(occurrence) = call.authored_call_selection
            && let typed::expression::ExpressionNode::Call(generated) =
                lowerer.typed_trees.expression_table.expression(expression)
        {
            let selected = generated.target_symbol;
            crate::expressions::call_and_product_selections::bind_generated_call_selection(
                &mut lowerer.typed_trees,
                occurrence,
                selected,
            )?;
        }
        expression_table_mut(&mut lowerer.typed_trees)
            .attach_authored_selection_occurrences(expression, occurrences);
        return Ok(StatementNode::Expression(expression));
    }
    Ok(StatementNode::Call(Box::new(lower_direct_call(
        lowerer, call,
    )?)))
}

fn lower_runtime_value_call(
    lowerer: &mut Lowerer,
    call: &resolved::statement::TableCall,
) -> Result<typed::statement::TableCall, Diagnostic> {
    let callee = super::arguments::lower_statement_expression(lowerer, call.callee)?;
    let arguments = lower_statement_argument_span(lowerer, call.arguments)?;
    let machine_arguments = crate::signatures::lexical_context::call_arguments(
        Some(lowerer.source_trees),
        &mut lowerer.typed_trees,
        lowerer.source_owner,
        lowerer.type_reference_exposure,
        symbols::SymbolHandle::invalid(),
        &call.machine_arguments,
        &call.authored_static_argument_selections,
    )?;
    let evidence_arguments = if call.evidence_arguments.is_empty() {
        Box::default()
    } else {
        call.evidence_arguments
            .iter()
            .map(crate::lowerer::name::lower_name)
            .collect::<Vec<_>>()
            .into_boxed_slice()
    };
    Ok(typed::statement::TableCall {
        authored_call_selection: call.authored_call_selection,
        runtime_call: Some(typed::callable_values::RuntimeCallBinding {
            callee,
            contract: Default::default(),
        }),
        target: crate::lowerer::name::lower_name(&call.target),
        machine_arguments,
        arguments,
        evidence_arguments,
        operational_acknowledgement: call.operational_acknowledgement,
        discards_result: call.discards_result,
        source_span: call.target.source_span(),
        ..Default::default()
    })
}

fn lower_direct_call(
    lowerer: &mut Lowerer,
    call: &resolved::statement::TableCall,
) -> Result<typed::statement::TableCall, Diagnostic> {
    if is_proposition_call_target(&lowerer.source_trees.symbols, call.target_symbol) {
        return Err(Diagnostic::error(
            "a proposition application is proof-only and cannot appear as an executable call statement",
        )
        .with_refusal_kind(TypingRefusalKind::ProofOnlyInRuntimePosition));
    }
    let installed_interrupt_operation = crate::expressions::installed_interrupts::lower_request(
        Some(lowerer.source_trees),
        &mut lowerer.typed_trees,
        lowerer.type_reference_exposure,
        &call.authored_static_argument_selections,
        call.target_symbol,
        &call.machine_arguments,
    )?;
    let ordinary_arguments = if installed_interrupt_operation.is_some() {
        &call.machine_arguments[2..]
    } else {
        &call.machine_arguments
    };
    let arguments = lower_statement_argument_span(lowerer, call.arguments)?;

    Ok(typed::statement::TableCall {
        runtime_call: None,
        unresolved_name: call.unresolved_name,
        installed_interrupt_operation: installed_interrupt_operation.map(Box::new),
        authored_machine_application: Default::default(),
        receiver_root_symbol: call.receiver_root_symbol,
        receiver_symbol: call.receiver_symbol,
        target_symbol: call.target_symbol,
        receiver: lower_statement_path_members(lowerer, call.receiver),
        target: crate::lowerer::name::lower_name(&call.target),
        static_machine_parameter: symbols::SymbolHandle::invalid(),
        static_requirement_dispatch: None,
        machine_arguments: crate::signatures::lexical_context::call_arguments(
            Some(lowerer.source_trees),
            &mut lowerer.typed_trees,
            lowerer.source_owner,
            lowerer.type_reference_exposure,
            call.target_symbol,
            ordinary_arguments,
            &call.authored_static_argument_selections,
        )?,
        arguments,
        evidence_arguments: if call.evidence_arguments.is_empty() {
            Box::default()
        } else {
            call.evidence_arguments
                .iter()
                .map(crate::lowerer::name::lower_name)
                .collect::<Vec<_>>()
                .into_boxed_slice()
        },
        operational_acknowledgement: call.operational_acknowledgement,
        discards_result: call.discards_result,
        source_span: call.target.source_span(),
        authored_call_selection: call.authored_call_selection,
        reflected_field_origin: None,
    })
}
