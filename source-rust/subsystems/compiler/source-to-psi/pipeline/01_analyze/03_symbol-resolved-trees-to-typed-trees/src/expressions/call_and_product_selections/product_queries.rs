use crate::lowerer::name::lower_name;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_state::expression::{
    ExpressionHandle, ExpressionNode, TableCallExpression, TableNamePath,
};
use crate::source_symbols::is_build_protocol;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

/// A declaration that resolves within Build keeps ordinary reflection. For a
/// Product member, retain the complete authored static operand and the ledger
/// inputs that belong to that expression until its Product sources are mounted.
pub(crate) fn description_request(
    source: &SymbolResolvedTrees,
    typed: &mut crate::source_state::TypedTrees,
    table: &crate::source_resolved::expression::ExpressionTable,
    target: SymbolHandle,
    qualifier: Option<SymbolHandle>,
    operand: Option<crate::source_resolved::expression::ExpressionHandle>,
    span: source_text::SourceSpan,
) -> Result<Option<crate::expressions::product_selections::Request>, Diagnostic> {
    use crate::declaration_selection::{
        BuildOperation, BuildSelectionRequest, ProductDeclarationOperand, ProductDeclarationRequest,
    };
    use crate::source_symbols::JoinedPath;
    let Some(operation) = description_operation(source, target, qualifier, span) else {
        return Ok(None);
    };
    let Some(operand) = operand else {
        return Ok(None);
    };
    let crate::source_resolved::expression::ExpressionNode::Name(path) = table.expression(operand)
    else {
        return Ok(None);
    };
    let members = table.name_path_members(path.members);
    if members.is_empty()
        || path.symbol.is_valid()
        || path.head_symbol.is_valid()
        || path.reserved_result_of.is_valid()
    {
        return Ok(None);
    }
    let mut inputs = Vec::new();
    let mut member_path = members.joined_path();
    let application = if path.static_application.is_valid() {
        let selected = table
            .static_member(path.static_application)
            .ok_or_else(|| {
                Diagnostic::error("a declaration query lost its applied owner")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
                    .with_source_span(span)
            })?;
        if selected.symbol.is_valid()
            || !matches!(
                operation,
                BuildOperation::CaseDescription | BuildOperation::FieldDescription
            )
        {
            return Ok(None);
        }
        let occurrences = table
            .authored_selection_occurrences(operand)
            .collect::<Vec<_>>();
        let capture = crate::expressions::capture_product_operands::capture(
            source,
            typed,
            table.authored_expression_exposure(operand),
            &occurrences,
            selected,
            crate::expressions::capture_product_operands::Operand::ReflectedMember,
        )?;
        member_path =
            crate::source_state::product_operand::formation::selected_member_path(&capture.graph)
                .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                    .with_source_span(span)
            })?;
        inputs = capture.inputs;
        Some(std::sync::Arc::new(capture.graph))
    } else {
        None
    };
    let leading = source_text::SourceSpan::new(
        members[0].source_span().source_id,
        source_text::Span::new(
            members[0].source_span().span.start,
            members[members.len() - 1].source_span().span.end,
        ),
    );
    let source_span = application
        .as_ref()
        .map_or(leading, |graph| graph.authored_operand_span(leading));
    Ok(Some(crate::expressions::product_selections::Request {
        request: BuildSelectionRequest::Declaration(std::sync::Arc::new(
            ProductDeclarationRequest {
                source_span: span,
                operation,
                operands: vec![ProductDeclarationOperand {
                    path: member_path,
                    source_span,
                    application,
                }]
                .into_boxed_slice(),
            },
        )),
        inputs,
    }))
}

fn description_operation(
    source: &SymbolResolvedTrees,
    target: SymbolHandle,
    qualifier: Option<SymbolHandle>,
    span: source_text::SourceSpan,
) -> Option<crate::declaration_selection::BuildOperation> {
    use crate::declaration_selection::BuildOperation;
    use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
    if source.symbols.source_file(span)?.dependency_scope
        != source_provenance::DependencyScope::Build
    {
        return None;
    }
    let declaration = match source.symbols.get(target).kind {
        symbols::SymbolKind::State => source.symbols.get(target).parent,
        symbols::SymbolKind::Machine => target,
        _ => return None,
    };
    if qualifier.is_some_and(|qualifier| qualifier != source.symbols.symbol_module(declaration)) {
        return None;
    }
    match source.symbols.core_vocabulary(declaration)? {
        CoreVocabulary::Reflection(ReflectionDeclaration::Parameter) => {
            Some(BuildOperation::ParameterDescription)
        }
        CoreVocabulary::Reflection(ReflectionDeclaration::Field) => {
            Some(BuildOperation::FieldDescription)
        }
        CoreVocabulary::Reflection(ReflectionDeclaration::CaseOf) => {
            Some(BuildOperation::CaseDescription)
        }
        _ => None,
    }
}

pub(crate) struct ProductQueryOperation {
    pub namespace: SymbolHandle,
    pub target: SymbolHandle,
}

pub(crate) fn operation(
    source: &SymbolResolvedTrees,
    target: SymbolHandle,
    qualifier: Option<SymbolHandle>,
) -> Option<ProductQueryOperation> {
    // Static normalization removes a module qualifier, not the selected
    // declaration or authored occurrence. Use that declaration's real
    // owner so a query is rewritten at its caller, never executed in the
    // toolchain wrapper's package. A value receiver grants no such route.
    let declaration = match source.symbols.get(target).kind {
        symbols::SymbolKind::State => source.symbols.get(target).parent,
        symbols::SymbolKind::Machine => target,
        _ => return None,
    };
    let namespace = source.symbols.symbol_module(declaration);
    if qualifier.is_some_and(|qualifier| qualifier != namespace || !qualifier.is_valid())
        || !source.symbols.is_build_prelude_symbol(namespace)
        || source.symbols.get(namespace).kind != symbols::SymbolKind::Module
        || !source.symbols.is_build_prelude_symbol(declaration)
    {
        return None;
    }
    let name = source.symbols.name(declaration);
    let name = match (source.symbols.name(namespace), name) {
        ("BuildDeclarations", "entry" | "schema" | "provider") => name,
        ("ProductTypeSchema", "path") => "schema_path",
        ("ProductProviderRef", "path") => "provider_path",
        _ => return None,
    };
    let protocol = source.traits.iter().find(|definition| {
        definition.is_boundary
            && is_build_protocol(&source.symbols, definition.symbol, "BuildProductOperations")
    })?;
    source
        .trait_machine_signatures(protocol.machines)
        .iter()
        .find(|signature| signature.name.as_str() == name)
        .map(|signature| ProductQueryOperation {
            namespace: protocol.symbol,
            target: signature.symbol,
        })
}

pub(crate) fn lower(
    source: &SymbolResolvedTrees,
    target: &mut crate::source_state::TypedTrees,
    operation: ProductQueryOperation,
    arguments: Vec<ExpressionHandle>,
    span: source_text::SourceSpan,
    acknowledgement: language_core::CallOperationalAcknowledgement,
) -> Result<ExpressionHandle, Diagnostic> {
    let protocol = source
        .traits
        .iter()
        .find(|definition| definition.symbol == operation.namespace)
        .ok_or_else(|| {
            Diagnostic::error("Product query lost its toolchain protocol")
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(span)
        })?;
    let signature = source
        .trait_machine_signatures(protocol.machines)
        .iter()
        .find(|signature| signature.symbol == operation.target)
        .ok_or_else(|| {
            Diagnostic::error("Product query lost its exact operation")
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(span)
        })?;
    let table = &mut target.expression_table;
    let mut members = Default::default();
    let mut symbols = Default::default();
    table.push_name_path_member(&mut members, lower_name(&protocol.name));
    table.push_name_path_member_symbol(&mut symbols, protocol.symbol);
    let receiver = table.insert(ExpressionNode::Name(TableNamePath::new(
        members,
        symbols,
        protocol.symbol,
        protocol.symbol,
    )));
    let arguments = table.insert_expression_handles(arguments);
    let expression = table.insert(ExpressionNode::Call(Box::new(TableCallExpression {
        authored_operator: None,
        runtime_call: None,
        authored_call_selection: None,
        authored_call_binding: None,
        authored_machine_application: Default::default(),
        exact_coercion_target: Default::default(),
        requirement_application: Default::default(),
        receiver,
        target_symbol: operation.target,
        static_machine_parameter: Default::default(),
        callback_result_relation: Default::default(),
        target: lower_name(&signature.name),
        static_requirement_dispatch: None,
        machine_arguments: Box::default(),
        quotient_operation: None,
        private_layout_operation: None,
        installed_interrupt_operation: None,
        layout_query: None,
        native_code_layout: None,
        build_selection: Default::default(),
        arguments,
        evidence_arguments: Box::default(),
        operational_acknowledgement: acknowledgement,
    })));
    table.set_source_span(expression, span);
    Ok(expression)
}
