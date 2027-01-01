// Pre-extraction of written callback binders, callback plan candidates, and
// frontend storage/core-marker helpers.

use super::*;

pub(in crate::side_table_lowering) fn pre_extract_written_callback_binders(
    context: &context::SideTableContext<'_>,
) -> Vec<(MachineId, std::sync::Arc<[u32]>)> {
    use syntax_trees::item::TypeParameterKind;
    fn collect_callback_calls(
        syntax: &syntax_trees::SyntaxTrees,
        parameters: &[syntax_trees::item::TypeParameter],
        expr_handle: syntax_trees::expression::ExpressionHandle,
        out: &mut Vec<u32>,
    ) {
        use syntax_trees::expression::ExpressionNode;
        if !expr_handle.is_valid() {
            return;
        }
        match syntax.expressions.expression(expr_handle) {
            ExpressionNode::Call(call) => {
                if !call.receiver.is_valid()
                    && call.callee.is_valid()
                    && let ExpressionNode::Name { members, .. } =
                        syntax.expressions.expression(call.callee)
                    && let [ident] = syntax.expressions.identifier_path_members(*members)
                {
                    let name = ident.as_str(syntax);
                    if let Some(parameter_position) = parameters
                        .iter()
                        .position(|parameter| parameter.name.as_str(syntax) == name)
                    {
                        out.push(parameter_position as u32);
                    }
                }
                for &arg in syntax.expressions.expression_handles(call.arguments) {
                    collect_callback_calls(syntax, parameters, arg, out);
                }
            }
            ExpressionNode::Binary(bin) => {
                collect_callback_calls(syntax, parameters, bin.left, out);
                collect_callback_calls(syntax, parameters, bin.right, out);
            }
            ExpressionNode::Unary(un) => {
                collect_callback_calls(syntax, parameters, un.operand, out);
            }
            ExpressionNode::Block(block) => {
                for &stmt in syntax.statements.block_statements(block.statements) {
                    collect_callback_calls_stmt(syntax, parameters, stmt, out);
                }
                collect_callback_calls(syntax, parameters, block.tail, out);
            }
            ExpressionNode::Match(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::Cast(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Indexed(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {}
        }
    }
    fn collect_callback_calls_stmt(
        syntax: &syntax_trees::SyntaxTrees,
        parameters: &[syntax_trees::item::TypeParameter],
        stmt_handle: syntax_trees::statement::StatementHandle,
        out: &mut Vec<u32>,
    ) {
        use syntax_trees::statement::{StatementNode, TransitionGuardNode};
        match syntax.statements.statement(stmt_handle) {
            StatementNode::LocalData(local_handle) => {
                collect_callback_calls(
                    syntax,
                    parameters,
                    syntax.statements.local_data(*local_handle).initial_value,
                    out,
                );
            }
            StatementNode::Assignment(assign) => {
                collect_callback_calls(syntax, parameters, assign.value, out);
            }
            StatementNode::Call(call) => {
                collect_callback_calls(syntax, parameters, call.expression, out);
            }
            StatementNode::Expression(expr) => {
                collect_callback_calls(syntax, parameters, *expr, out);
            }
            StatementNode::Transition(transition_handle) => {
                let transition = syntax.statements.transition(*transition_handle);
                if let TransitionGuardNode::When(expr) = transition.guard {
                    collect_callback_calls(syntax, parameters, expr, out);
                }
                if let Some(expr) = syntax
                    .statements
                    .transition_target(transition.target)
                    .expression()
                {
                    collect_callback_calls(syntax, parameters, expr, out);
                }
            }
            StatementNode::Dispatch(dispatch_handle) => {
                let dispatch = syntax.statements.dispatch(*dispatch_handle);
                for &subj in syntax.statements.expression_handles(dispatch.subjects) {
                    collect_callback_calls(syntax, parameters, subj, out);
                }
                for arm in dispatch.arms.iter() {
                    if let Some(expr) = syntax.statements.transition_target(arm.target).expression()
                    {
                        collect_callback_calls(syntax, parameters, expr, out);
                    }
                }
            }
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::AuthoredAssembly(_) => {}
        }
    }

    let mut extracted = Vec::new();
    for plan in &context.machine_plans {
        if plan.state_index != 0 {
            continue;
        }
        let arguments = context.plan_type_args(plan);
        if arguments.is_empty() {
            continue;
        }
        let Some(declaration) = context.machine_decl(plan.source) else {
            continue;
        };
        let parameters = context.syntax.items.type_parameters(
            context.effective_machine_type_parameters(Some(plan.source), declaration),
        );
        let arg_offset = arguments.len().saturating_sub(parameters.len());
        let mut has_const_callback = false;
        let mut supported = true;
        for (index, parameter) in parameters.iter().enumerate() {
            match parameter.kind {
                TypeParameterKind::Type => {}
                TypeParameterKind::Const { .. } => {
                    let Some(&raw_arg) = arguments.get(arg_offset + index) else {
                        supported = false;
                        break;
                    };
                    if context.callback_machine(raw_arg, arguments).is_none() {
                        supported = false;
                        break;
                    }
                    has_const_callback = true;
                }
                _ => {
                    supported = false;
                    break;
                }
            }
        }
        if !supported || !has_const_callback {
            continue;
        }
        let mut written_binder_order = Vec::new();
        if let Some(state) = context.machine_state(plan.source, plan.state_index) {
            for &stmt in context.syntax.items.statements(state.statements) {
                collect_callback_calls_stmt(
                    context.syntax,
                    parameters,
                    stmt,
                    &mut written_binder_order,
                );
            }
        }
        if !written_binder_order.is_empty() {
            extracted.push((plan.machine_id, std::sync::Arc::from(written_binder_order)));
        }
    }
    extracted.sort_unstable_by_key(|(machine_id, _)| *machine_id);
    extracted
}

pub(in crate::side_table_lowering) fn pre_extract_callback_plan_candidates(
    context: &context::SideTableContext<'_>,
) -> Vec<CallbackPlan> {
    use syntax_trees::item::TypeParameterKind;
    context
        .machine_plans
        .iter()
        .filter(|plan| plan.state_index == 0)
        .filter_map(|plan| {
            let arguments = context.plan_type_args(plan);
            if arguments.is_empty() {
                return None;
            }
            let declaration = context.machine_decl(plan.source)?;
            let parameters = context.syntax.items.type_parameters(
                context.effective_machine_type_parameters(Some(plan.source), declaration),
            );
            let arg_offset = arguments.len().saturating_sub(parameters.len());
            let mut selected = Vec::with_capacity(parameters.len());
            for (index, parameter) in parameters.iter().enumerate() {
                match parameter.kind {
                    TypeParameterKind::Type => selected.push(None),
                    TypeParameterKind::Const { .. } => {
                        let callee = context
                            .callback_machine(*arguments.get(arg_offset + index)?, arguments)?;
                        selected.push(Some(callee));
                    }
                    _ => return None,
                }
            }
            if selected.iter().all(Option::is_none) {
                return None;
            }
            Some(CallbackPlan {
                owner_machine: plan.machine_id,
                parameters: std::sync::Arc::from(selected),
            })
        })
        .collect()
}

pub(in crate::side_table_lowering) fn storage_location_operand(
    context: &context::SideTableContext<'_>,
    handle: syntax_trees::expression::ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<(
    terminal_psi::StorageLocationQuery,
    syntax_trees::expression::ExpressionHandle,
)> {
    use language_core::data_layout_queries::DataLayoutQueryKind;
    use symbol_resolved_trees::side_table::{CallRouteKind, IntrinsicDeclaration};
    use syntax_trees::expression::ExpressionNode;
    use terminal_psi::StorageLocationQuery;

    let syntax = context.syntax;
    let [operand] = syntax.expressions.expression_handles(call.arguments) else {
        return None;
    };
    if call.receiver.is_valid()
        || !call.machine_arguments.is_empty()
        || !call.lifetime_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
        || (call.callee.is_valid()
            && matches!(
                syntax.expressions.expression(call.callee),
                ExpressionNode::Name {
                    application: Some(_),
                    ..
                }
            ))
    {
        return None;
    }
    let query = match context
        .resolved
        .call_route_for_expression(context.dense_index, handle)
        .map(|route| route.kind)
    {
        Some(CallRouteKind::DataLayout(DataLayoutQueryKind::Alignment)) => {
            StorageLocationQuery::Alignment
        }
        _ => {
            let symbol = context.effective_expression_symbol(None, handle)?;
            if context.resolved.intrinsic(symbol.raw()) != Some(IntrinsicDeclaration::Address) {
                return None;
            }
            StorageLocationQuery::Address
        }
    };
    Some((query, *operand))
}

/// Marker schemas have no methods. Bind them to the exact Core file authenticated
/// at admission so a locally declared service cannot inherit its permissions.
pub(in crate::side_table_lowering) fn core_marker_revision(
    sources: &source_symbol_table::source_inputs::SourceMap,
    source: source_text::SourceId,
    name: &str,
) -> Option<&'static [u8; 32]> {
    use language_core::bundled_files::CompilerLibraryFile;
    use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog};

    if sources.compiler_library_file(source) == Some(CompilerLibraryFile::Compiler)
        && name == "CompilerInvocation"
    {
        return Some(CompilerLibraryFile::Compiler.revision_digest());
    }
    let file = sources.bundled_core_file(source)?;
    if file == language_core::bundled_files::BundledFile::CoreProgramLaunch
        && name == "ProgramLaunch"
    {
        return file.core_revision_digest();
    }
    match CoreVocabularyCatalog::classify_bundled(file, name)? {
        CoreVocabulary::UnsafeService
        | CoreVocabulary::UnsafeAtom(_)
        | CoreVocabulary::FilesystemService(_)
        | CoreVocabulary::NetworkService(_)
        | CoreVocabulary::PresentationService(_)
        | CoreVocabulary::TimeService(_)
        | CoreVocabulary::NativeImageLoadService
        | CoreVocabulary::StandardInputService
        | CoreVocabulary::StandardOutputService
        | CoreVocabulary::StandardErrorService
        | CoreVocabulary::ProcessArgumentsService
        | CoreVocabulary::ProcessExitService
        | CoreVocabulary::WaitWakeService
        | CoreVocabulary::MachineControlService
        | CoreVocabulary::PortIoService
        | CoreVocabulary::InterruptControlService
        | CoreVocabulary::InterruptEntryService
        | CoreVocabulary::RootMemoryAccessService
        | CoreVocabulary::Secret(
            language_core::core_vocabulary::SecretVocabulary::Declassification,
        ) => file.core_revision_digest(),
        _ => None,
    }
}
