// Hosted process-exit primitive, callback plans, closed-reach applications, and specialization identities.

use super::*;

pub(in crate::side_table_lowering) fn attach_side_table_hosted_process_exit_primitive(
    detached: &self::context::DetachedSideTableContext,
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) {
    use application_identity::type_identity::encoding::{
        CoordinateTag, atom, bare, byte_atom, callable_declaration_path, compound,
    };
    use application_identity::type_identity::vocabulary::{Label, NameForm, OwnerForm, TypeForm};
    use language_core::bundled_files::core_revision;
    use semantic_vocabulary::{
        BoundaryRequirementKind, ExternalCompletionKind, IntegerSign, IntegerType, ScalarType,
    };
    use terminal_psi::{
        BoundaryCompletion, BoundaryMachineResult, CheckedBoundaryExecution,
        NominalDeclarationIdentity, ServiceDeclaration, TerminalCallableTermination,
    };

    let Ok(i32_type) = IntegerType::new(IntegerSign::Signed, 32) else {
        return;
    };
    let expected_scalar = [ScalarType::Integer(i32_type)];
    let Some(primitive_index) = module
        .interfaces
        .boundary_machines
        .iter()
        .position(|boundary| {
            boundary.kind == BoundaryRequirementKind::Machine
                && boundary.structural_parameters.is_empty()
                && boundary.completion
                    == BoundaryCompletion::External(ExternalCompletionKind::ProcessExit)
                && boundary.scalar_parameters == expected_scalar
                && matches!(boundary.result, BoundaryMachineResult::Structural(_))
                && identities.text(boundary.identity) == Some("ProcessExitPrimitive")
        })
    else {
        return;
    };
    let Some(canonical_index) = module
        .interfaces
        .boundary_machines
        .iter()
        .position(|boundary| {
            boundary.kind == BoundaryRequirementKind::Trait
                && boundary.structural_parameters.is_empty()
                && boundary.completion
                    == BoundaryCompletion::External(ExternalCompletionKind::ProcessExit)
                && boundary.scalar_parameters == expected_scalar
                && matches!(boundary.result, BoundaryMachineResult::Structural(_))
                && identities.text(boundary.identity) == Some("ProcessExit::exit_process")
        })
    else {
        return;
    };
    let canonical_id = module.interfaces.boundary_machines[canonical_index].id;
    let primitive_id = module.interfaces.boundary_machines[primitive_index].id;

    let service_identity = identities.intern("ProcessExit");
    let Some(service_id) = detached
        .lowered_requirements
        .iter()
        .find(|row| row.boundary == canonical_id)
        .map(|row| row.service)
    else {
        return;
    };
    if let Some(existing) = module
        .interfaces
        .services
        .iter_mut()
        .find(|service| service.id == service_id)
    {
        existing.identity = service_identity;
    } else {
        module.interfaces.services.push(ServiceDeclaration {
            id: service_id,
            identity: service_identity,
            parents: Vec::new(),
        });
        module
            .interfaces
            .services
            .sort_unstable_by_key(|row| row.id);
    }

    let exact_nominal = |digest: &[u8; 32], declaration: &str| {
        compound(
            NameForm::Nominal,
            [
                byte_atom(OwnerForm::ToolchainSource, digest),
                atom(Label::Path, declaration),
            ],
        )
    };
    let signature_nominal = |declaration| {
        compound(
            NameForm::Nominal,
            [bare(OwnerForm::Toolchain), atom(Label::Path, declaration)],
        )
    };
    let integer = numerics::integer_carrier::FixedInteger::signed(32).to_string();
    let argument = compound(TypeForm::Named, [atom(Label::Name, &integer)]);
    let parameter = compound(
        TypeForm::Named,
        [atom(
            Label::Name,
            &compound(NameForm::CompilerType, [atom(Label::Atom, &integer)]),
        )],
    );
    let result_type = compound(
        TypeForm::Named,
        [atom(Label::Name, &signature_nominal("Never"))],
    );
    let parameters = compound(
        CoordinateTag::Parameter,
        [
            atom(CoordinateTag::Mutable, "no"),
            atom(CoordinateTag::Const, "no"),
            argument,
        ],
    );
    let callable = |declaration| {
        compound(
            CoordinateTag::NamedCallable,
            [
                atom(CoordinateTag::Path, &signature_nominal(declaration)),
                atom(CoordinateTag::Parameters, &parameters),
                atom(CoordinateTag::ResultDispatch, ""),
            ],
        )
    };
    let primitive_name = "ProcessExitPrimitive";
    let requirement_name = "ProcessExit";
    let requirement_member_name = "ProcessExit::exit_process";
    let primitive_callable_text = callable(primitive_name);
    let requirement_callable_text = callable(requirement_member_name);
    let primitive_owner_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT_NATIVE,
        primitive_name,
    ));
    let primitive_entry_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT_NATIVE,
        "ProcessExitPrimitive::entry",
    ));
    let primitive_semantic_id = identities.intern(&format!(
        "toolchain::{}",
        callable_declaration_path(primitive_name, &primitive_callable_text)
    ));
    let primitive_callable_id = identities.intern(&primitive_callable_text);
    let requirement_owner_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT,
        requirement_name,
    ));
    let requirement_member_id = identities.intern(&exact_nominal(
        &core_revision::PROCESS_EXIT,
        requirement_member_name,
    ));
    let requirement_semantic_id = identities.intern(&format!(
        "toolchain::{}",
        callable_declaration_path(requirement_member_name, &requirement_callable_text)
    ));
    let requirement_callable_id = identities.intern(&requirement_callable_text);
    let parameter_id = identities.intern(&parameter);
    let result_id = identities.intern(&result_type);

    {
        let canonical = &mut module.interfaces.boundary_machines[canonical_index];
        canonical.owner = NominalDeclarationIdentity::new(requirement_owner_id);
        canonical.identity = requirement_callable_id;
        canonical.owning_service = Some(service_id);
        canonical.attachment = None;
        canonical.completion = BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
        canonical.unconditional_termination = true;
        canonical.fixed_service_reach = vec![service_id];
        canonical.published_service_ceiling = vec![service_id];
        canonical.published_synchronous_entries.clear();
        canonical.crash_routes.clear();
        if let Some(declaration) = canonical.declaration.as_mut() {
            declaration.execution = CheckedBoundaryExecution::Provider;
            declaration.source.machine = NominalDeclarationIdentity::new(requirement_owner_id);
            declaration.source.state = NominalDeclarationIdentity::new(requirement_member_id);
            declaration.source.semantic_declaration = requirement_semantic_id;
            declaration.source.callable = requirement_callable_id;
            declaration.source.parameter_types = vec![parameter_id];
            declaration.source.result_type = result_id;
            declaration.source.published_may_suspend = false;
            declaration.source.published_may_block = false;
        }
    }
    let canonical_result = module.interfaces.boundary_machines[canonical_index]
        .result
        .clone();
    {
        let primitive = &mut module.interfaces.boundary_machines[primitive_index];
        primitive.owner = NominalDeclarationIdentity::new(primitive_owner_id);
        primitive.identity = primitive_callable_id;
        primitive.owning_service = None;
        primitive.attachment = None;
        primitive.completion = BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
        primitive.unconditional_termination = true;
        primitive.result = canonical_result;
        primitive.fixed_service_reach = vec![service_id];
        primitive.published_service_ceiling = vec![service_id];
        primitive.published_synchronous_entries.clear();
        primitive.crash_routes.clear();
        if let Some(declaration) = primitive.declaration.as_mut() {
            declaration.execution = CheckedBoundaryExecution::HostedPrimitive {
                operation: language_core::sealed_intrinsics::HostedOperation::ProcessExit,
                requirement: canonical_id,
            };
            declaration.source.machine = NominalDeclarationIdentity::new(primitive_owner_id);
            declaration.source.state = NominalDeclarationIdentity::new(primitive_entry_id);
            declaration.source.semantic_declaration = primitive_semantic_id;
            declaration.source.callable = primitive_callable_id;
            declaration.source.parameter_types = vec![parameter_id];
            declaration.source.result_type = result_id;
            declaration.source.published_may_suspend = false;
            declaration.source.published_may_block = false;
        }
    }
    for envelope_entry in module
        .execution
        .callables
        .boundary_envelopes
        .iter_mut()
        .flatten()
    {
        if envelope_entry.boundary == primitive_id || envelope_entry.boundary == canonical_id {
            envelope_entry.envelope.service_reach = vec![service_id];
            envelope_entry.envelope.invocations.clear();
            envelope_entry.envelope.suspends = false;
            envelope_entry.envelope.blocks = false;
            envelope_entry.envelope.termination = TerminalCallableTermination::Terminates {
                premises: Vec::new(),
            };
        }
    }
}

/// Pre-extracts the source-order callback binder index list for each generic
/// machine carrying `const` callback binders while syntax body arenas are still
/// live (before Stage 05a releases `SyntaxTrees::expressions` / `statements`).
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
                owner: *plan,
                parameters: std::sync::Arc::from(selected),
            })
        })
        .collect()
}

pub(in crate::side_table_lowering) fn prepare_callback_plans(
    candidates: &[CallbackPlan],
    written_callback_binders: &[(MachineId, std::sync::Arc<[u32]>)],
    module: &mut terminal_psi::TerminalModule,
) -> std::collections::VecDeque<CallbackPlan> {
    candidates
        .iter()
        .filter_map(|candidate| {
            for maybe_callee in candidate.parameters.iter() {
                if let Some(callee) = *maybe_callee {
                    module.machine(callee)?.declaration.as_ref()?;
                }
            }
            let slot = module.machine_position(candidate.owner.machine_id)?;
            let machine = &mut module.machines[slot];
            machine.declaration.as_ref()?;
            // Find the exact binder index for each direct callback call: when
            // multiple binders select the same concrete machine (e.g. `Left = safe, Right = safe`
            // in `run_right` calling `Right(v)`), use the written callee order pre-extracted
            // before frontend body arenas were released.
            let written_binder_order: &[u32] = written_callback_binders
                .binary_search_by_key(&candidate.owner.machine_id, |(machine_id, _)| *machine_id)
                .ok()
                .map_or(&[], |index| written_callback_binders[index].1.as_ref());
            let mut binder_cursor = 0usize;
            for block in &mut machine.blocks {
                for operation in &mut block.operations {
                    if let Some(callee) = operation.kind.direct_callee()
                        && candidate.parameters.contains(&Some(callee))
                    {
                        let matched = written_binder_order.get(binder_cursor).copied().filter(
                            |&binder_index| {
                                candidate.parameters.get(binder_index as usize)
                                    == Some(&Some(callee))
                            },
                        );
                        if let Some(binder) = matched {
                            binder_cursor += 1;
                            operation.static_reach_binding = Some(binder);
                        }
                    }
                }
            }
            Some(CallbackPlan {
                owner: candidate.owner,
                parameters: std::sync::Arc::clone(&candidate.parameters),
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
    use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog};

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
