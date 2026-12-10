use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::BuildSelectionRequest;
use crate::declaration_selection::RootBindingOperand;
use crate::source_state::expression::{
    BuildSelectionCall, BuildSelectionInput, BuildSelectionInputs, BuildSelectionPhase,
    ExpressionHandle, ExpressionNode, TableCallExpression, TableNamePath,
};
use diagnostics::{Diagnostic, TypingRefusalKind};

pub(crate) fn lower(
    source: &crate::source_resolved::SymbolResolvedTrees,
    target: &mut crate::source_state::TypedTrees,
    request: crate::source_state::expression::BuildSelectionRequest,
    inputs: Vec<BuildSelectionInput>,
    lexical_owner: symbols::SymbolHandle,
    mut arguments: Vec<ExpressionHandle>,
    acknowledgement: language_core::CallOperationalAcknowledgement,
) -> Result<ExpressionHandle, Diagnostic> {
    let source_span = request.source_span();
    if !source.symbols.symbols().nodes().is_valid(lexical_owner)
        || source.symbols.get(lexical_owner).kind != symbols::SymbolKind::Machine
    {
        return Err(
            Diagnostic::error("Build selection has no exact lexical machine owner")
                .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(source_span),
        );
    }
    for input in &inputs {
        let selection = target
            .authored_declaration_selections()
            .get(input.occurrence)
            .ok_or_else(|| {
                Diagnostic::error("Build input lost its exact ledger occurrence")
                    .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
            })?;
        if selection.target() != input.target {
            return Err(
                Diagnostic::error("Build input changes its captured ledger target")
                    .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
                    .with_source_span(selection.source_span()),
            );
        }
    }
    let operand_selections = inputs
        .iter()
        .map(|input| input.occurrence)
        .collect::<Vec<_>>();
    use language_core::build_protocol::SelectionProtocolOperation as Protocol;
    let operation = match (&request, arguments.len()) {
        (BuildSelectionRequest::Service { operation, .. }, 1) => match operation {
            crate::declaration_selection::BuildServiceOperation::Describe => {
                Protocol::DescribeService
            }
            crate::declaration_selection::BuildServiceOperation::EnableUnsafe(_) => {
                Protocol::EnableUnsafe
            }
        },
        (BuildSelectionRequest::ProviderReadiness(_), 1) => Protocol::AwaitProvider,
        (BuildSelectionRequest::Exclusion(_), 2) => Protocol::Exclude,
        (BuildSelectionRequest::Entry(binding), 1)
            if matches!(binding.implementation, RootBindingOperand::AuthoredPath(_)) =>
        {
            Protocol::Bind
        }
        (BuildSelectionRequest::Entry(binding), 2)
            if matches!(binding.implementation, RootBindingOperand::Description) =>
        {
            Protocol::BindDescription
        }
        (BuildSelectionRequest::Declaration(binding), 1)
            if binding.operation == BuildOperation::ProviderSelection =>
        {
            Protocol::Select
        }
        (BuildSelectionRequest::Declaration(binding), 1)
            if binding.operation == BuildOperation::ServiceDescription =>
        {
            Protocol::DescribeService
        }
        (BuildSelectionRequest::Declaration(binding), 2)
            if binding.operation == BuildOperation::ProviderSelection =>
        {
            Protocol::SelectProviderOption
        }
        (BuildSelectionRequest::Declaration(binding), count) => binding
            .operation
            .product_recording_operation()
            .filter(|(_, arity)| count == *arity)
            .map(|(operation, _)| operation)
            .ok_or_else(|| {
                Diagnostic::error("Build selection has unexpected ordinary operands")
                    .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
                    .with_source_span(source_span)
            })?,
        _ => {
            return Err(
                Diagnostic::error("Build selection has unexpected ordinary operands")
                    .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
                    .with_source_span(source_span),
            );
        }
    };
    let owner = source
        .traits
        .iter()
        .find(|definition| {
            definition.is_boundary
                && crate::source_symbols::is_build_protocol(
                    &source.symbols,
                    definition.symbol,
                    language_core::build_protocol::SELECTION_PROTOCOL,
                )
        })
        .ok_or_else(|| {
            Diagnostic::error("Build selection requires its exact toolchain protocol")
                .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(source_span)
        })?;
    // The one place an operation meets its declared requirement: the
    // generated call targets that declaration, and its row records the
    // operation so no later reader matches the name again.
    let find = |operation: Protocol| {
        let name = operation.requirement_name();
        source
            .trait_machine_signatures(owner.machines)
            .iter()
            .find(|signature| signature.name.as_str() == name)
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "Build selection protocol has no `{name}` operation"
                ))
                .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(source_span)
            })
    };
    // Test-group registration is authorized by the Build's own `tests`
    // facet, the operand it was authored on; every other selection by the
    // original Build value.
    let tests_facet = matches!(&request,
        BuildSelectionRequest::Declaration(binding) if binding.operation.uses_tests_facet());
    let preparing = if tests_facet {
        Protocol::PrepareTests
    } else {
        Protocol::Prepare
    };
    let describes = matches!(
        operation,
        Protocol::DescribeParameter | Protocol::DescribeField | Protocol::DescribeCase
    );
    let preparation = (!describes).then(|| find(preparing)).transpose()?;
    let commit = find(operation)?;
    let mut value_helpers = [(0usize, ""); 2];
    let mut value_helper_len = 0usize;
    if !tests_facet && !describes {
        value_helpers[value_helper_len] = (0, "build_selection_receiver");
        value_helper_len += 1;
    }
    match (&request, operation) {
        (BuildSelectionRequest::Exclusion(request), _) => {
            value_helpers[value_helper_len] = (1, request.vocabulary.helper());
            value_helper_len += 1;
        }
        (_, Protocol::BindNative | Protocol::ExportNative | Protocol::SelectProvider) => {
            value_helpers[value_helper_len] = (1, "build_selection_target");
            value_helper_len += 1;
        }
        _ => {}
    }
    let table = &mut target.expression_table;
    let mut members = Default::default();
    let mut member_symbols = Default::default();
    table.push_name_path_member(&mut members, crate::lowerer::name::lower_name(&owner.name));
    table.push_name_path_member_symbol(&mut member_symbols, owner.symbol);
    let receiver = table.insert(ExpressionNode::Name(TableNamePath::new(
        members,
        member_symbols,
        owner.symbol,
        owner.symbol,
    )));
    let prepared_selection = preparation.map(|preparation| {
        (
            preparation,
            table.insert_build_selection_call(BuildSelectionCall {
                request: request.clone(),
                operation: preparing,
            }),
        )
    });
    let committed_selection =
        table.insert_build_selection_call(BuildSelectionCall { request, operation });
    let emit_call = |table: &mut crate::source_state::expression::ExpressionTable,
                     symbol,
                     name: crate::source_state::name::Identifier,
                     receiver,
                     arguments: arena::HandleSpan<ExpressionHandle>,
                     context,
                     operational_acknowledgement| {
        let expression = table.insert(ExpressionNode::Call(Box::new(TableCallExpression {
            authored_operator: None,
            runtime_call: None,
            authored_call_selection: None,
            authored_call_binding: None,
            authored_machine_application: Default::default(),
            exact_coercion_target: Default::default(),
            requirement_application: Default::default(),
            receiver,
            target_symbol: symbol,
            static_machine_parameter: Default::default(),
            callback_result_relation: Default::default(),
            target: name,
            static_requirement_dispatch: None,
            machine_arguments: Box::default(),
            quotient_operation: None,
            private_layout_operation: None,
            installed_interrupt_operation: None,
            layout_query: None,
            native_code_layout: None,
            build_selection: context,
            arguments,
            evidence_arguments: Box::default(),
            operational_acknowledgement,
        })));
        table.set_source_span(expression, source_span);
        expression
    };
    for &(position, helper_name) in &value_helpers[..value_helper_len] {
        let helper = source
            .machines
            .iter()
            .find(|machine| {
                machine.name.as_str() == helper_name
                    && source.symbols.is_build_prelude_symbol(machine.symbol)
            })
            .and_then(|machine| source.machine_state_handles(machine.states).first())
            .map(|state| source.machine_state(*state))
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "Build selection has no checked value helper `{helper_name}`"
                ))
                .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(source_span)
            })?;
        let arg_span = table.insert_expression_handles([arguments[position]]);
        arguments[position] = emit_call(
            table,
            helper.symbol,
            crate::lowerer::name::lower_name(&helper.name),
            ExpressionHandle::invalid(),
            arg_span,
            Default::default(),
            Default::default(),
        );
    }
    let prepared = prepared_selection.map(|(preparation, selection)| {
        let arg_span = table.insert_expression_handles([arguments[0]]);
        let prepared = emit_call(
            table,
            preparation.symbol,
            crate::lowerer::name::lower_name(&preparation.name),
            receiver,
            arg_span,
            selection,
            Default::default(),
        );
        arguments[0] = prepared;
        (prepared, selection)
    });
    let commit_args = table.insert_expression_handles(arguments);
    let committed = emit_call(
        table,
        commit.symbol,
        crate::lowerer::name::lower_name(&commit.name),
        receiver,
        commit_args,
        committed_selection,
        acknowledgement,
    );
    if let Some((prepared, selection)) = prepared {
        table
            .retain_build_selection_inputs(
                prepared,
                BuildSelectionInputs {
                    request: selection,
                    lexical_owner,
                    phase: BuildSelectionPhase::Preparation,
                    inputs: Vec::new(),
                },
            )
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
                    .with_source_span(source_span)
            })?;
    }
    table
        .retain_build_selection_inputs(
            committed,
            BuildSelectionInputs {
                request: committed_selection,
                lexical_owner,
                phase: BuildSelectionPhase::Commit,
                inputs,
            },
        )
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(source_span)
        })?;
    table.attach_authored_selection_occurrences(committed, operand_selections);
    Ok(committed)
}
