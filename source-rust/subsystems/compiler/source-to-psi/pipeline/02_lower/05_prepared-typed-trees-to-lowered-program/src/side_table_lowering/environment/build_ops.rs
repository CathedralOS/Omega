// Support for `side_table_lowering`: lowers designated `Build::*` statements
// and expressions (`Build::bind`, `Build::service`, `Build::enable_unsafe`,
// targeted selections, and product descriptions) into the two-step Build
// boundary protocol while validating operands fail-closed.

use language_core::build_operations::BuildOperation;
use language_core::build_protocol::SelectionProtocolOperation as Selection;
use symbol_resolved_trees::side_table::{BuildCall, CallRouteKind};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode, TableCallExpression};
use terminal_check_tables::Checked;
use terminal_check_tables::program::BuildRequestOperation;
use terminal_check_tables::program::{
    LoweredBuildApplication, LoweredBuildOperand, LoweredBuildType,
};
use terminal_check_tables::program::{LoweredBuildSelection, LoweredNativeLocator};
use typed_trees::side_table::TypeId;

use crate::body::{
    ArmGuard, CallTarget, DesignatedOperands, Expression, ExpressionKind, Statement, Target,
    ValueType,
};
use crate::{SourceOrigin, Unserved};

use super::bodies::{BodyLowerer, SideTableCallSite};
use super::context::SideTableRootBinding;

/// Called only for a member of the installed BuildRequestOperations trait.
pub(super) fn request_operation(name: &str) -> Option<BuildRequestOperation> {
    use BuildRequestOperation as Request;
    Some(match name {
        "extend_workspace" => Request::ExtendWorkspace,
        "copy_bytes" => Request::CopyBytes,
        "artifact_only" => Request::ArtifactOnly,
        "inherit_network" => Request::InheritNetwork,
        "delegate_programs" => Request::DelegateProgram,
        "remap_directory" => Request::RemapDirectory,
        "register_path_dependency" => Request::PathDependency,
        "register_bundled_dependency" => Request::BundledDependency,
        "register_git_dependency" => Request::GitDependency,
        "prepare_dependency" => Request::PrepareDependency,
        "validate_binding" => Request::ValidateBinding,
        "validate_dependency" => Request::ValidateDependency,
        "input_binding" => Request::InputBinding,
        "add_binding" => Request::AddBinding,
        "extend_reach" => Request::ExtendReach,
        "write_log" => Request::LogLine,
        "configure_test_fixture" => Request::ConfigureTestFixture,
        "configure_test_engine" => Request::ConfigureTestEngine,
        "configure_test_tag" => Request::ConfigureTestTag,
        _ => return None,
    })
}

fn binding_boundary(
    context: &super::context::SideTableContext<'_>,
    selected: Selection,
) -> Option<semantic_vocabulary::BoundaryMachineId> {
    use terminal_check_tables::program::BuildProtocolOperation;
    let mut boundaries = context
        .build_protocols
        .iter()
        .filter_map(|&(boundary, operation)| {
            (operation == BuildProtocolOperation::Selection(selected)).then_some(boundary)
        });
    let boundary = boundaries.next()?;
    boundaries.next().is_none().then_some(boundary)
}

pub(super) fn designated_call(
    context: &super::context::SideTableContext<'_>,
    handle: ExpressionHandle,
) -> Option<BuildCall> {
    match context
        .resolved
        .call_route_for_expression(context.dense_index, handle)?
        .kind
    {
        CallRouteKind::DesignatedBuild(operation) => Some(operation),
        _ => None,
    }
}

fn extract_build_operand_path(syntax: &SyntaxTrees, handle: ExpressionHandle) -> Option<String> {
    if !handle.is_valid() {
        return None;
    }
    match syntax.expressions.expression(handle) {
        ExpressionNode::Name { members, .. } => {
            let parts = syntax.expressions.identifier_path_members(*members);
            if parts.is_empty() {
                return None;
            }
            Some(
                parts
                    .iter()
                    .map(|ident| ident.as_str(syntax))
                    .collect::<Vec<_>>()
                    .join("::"),
            )
        }
        ExpressionNode::TypeExpression(type_ref) => {
            match syntax.type_references.type_reference(*type_ref) {
                syntax_trees::types::TypeReferenceNode::Named(ident) => {
                    Some(ident.as_str(syntax).to_owned())
                }
                syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } => {
                    Some(base_name.as_str(syntax).to_owned())
                }
                _ => None,
            }
        }
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            let base = extract_build_operand_path(syntax, member.receiver)?;
            let field = member.member.as_str(syntax);
            Some(format!("{base}::{field}"))
        }
        _ => None,
    }
}

/// Attempts to lower a designated `Build::*` statement call (`Build::bind`,
/// `Build::select`, `Build::exclude`, etc.) without lowering non-runtime
/// declaration-path operands as value expressions.
///
/// Returns `Ok(false)` if `expr_handle` is not a `Build::*` call, `Ok(true)` if
/// lowered, and `Err(...)` fail-closed on unsupported `Build::*` operations or
/// malformed operands.
pub(super) fn try_lower_designated_build_statement(
    lowerer: &mut BodyLowerer<'_, '_>,
    expression_handle: ExpressionHandle,
    is_tail: bool,
    out: &mut Vec<Statement>,
) -> Checked<bool> {
    let syntax = lowerer.context.syntax;
    let Some(call) = syntax.expressions.call_if_present(expression_handle) else {
        return Ok(false);
    };
    let Some(operation) = designated_call(&lowerer.context, expression_handle) else {
        return Ok(false);
    };
    let operation_name = call.target.as_str(syntax);
    let call_span = syntax.expressions.source_span(expression_handle);
    let call_origin = lowerer.origin_for_expression(expression_handle);
    let arguments: Vec<ExpressionHandle> = syntax
        .expressions
        .expression_handles(call.arguments)
        .to_vec();

    match operation {
        BuildCall::Bind => {
            if arguments.len() != 3 {
                return Err(Unserved::Call("Build::bind requires exactly 3 arguments")
                    .at_machine(lowerer.machine_id));
            }
            let Some(slot_path) = extract_build_operand_path(lowerer.context.syntax, arguments[1])
            else {
                return Err(Unserved::Call(
                    "Build::bind slot operand must name a target entry slot path",
                )
                .at_machine(lowerer.machine_id));
            };
            let is_local_value = matches!(
                lowerer.context.syntax.expressions.expression(arguments[2]),
                ExpressionNode::Name { members, .. }
                    if {
                        let parts = lowerer
                            .context
                            .syntax
                            .expressions
                            .identifier_path_members(*members);
                        parts.len() == 1
                            && lowerer
                                .scope
                                .lookup_name(parts[0].as_str(lowerer.context.syntax))
                                .is_some()
                    }
            );
            let (implementation_path, implementation_operand) = if is_local_value {
                (String::new(), arguments[2])
            } else if let Some(path) =
                extract_build_operand_path(lowerer.context.syntax, arguments[2])
            {
                (path, ExpressionHandle::default())
            } else {
                (String::new(), arguments[2])
            };
            emit_root_binding(
                lowerer,
                arguments[0],
                slot_path,
                implementation_path,
                implementation_operand,
                call_span,
                call_origin,
                out,
            )?;
            lowerer.collected_calls.push(SideTableCallSite {
                machine: lowerer.machine_id,
                path: std::sync::Arc::from(format!("Build::{operation_name}")),
                span: call_span,
            });
        }
        BuildCall::Service => {
            let Some(&builder_arg) = arguments.first() else {
                return Err(Unserved::Call(
                    "designated Build::* operation requires a builder argument",
                )
                .at_machine(lowerer.machine_id));
            };
            let _ = lowerer.lower_expression(builder_arg)?;
            lowerer.collected_calls.push(SideTableCallSite {
                machine: lowerer.machine_id,
                path: std::sync::Arc::from(format!("Build::{operation_name}")),
                span: call_span,
            });
            if is_tail {
                let result_type = lowerer
                    .context
                    .effective_expression_type(None, expression_handle)
                    .map(|raw_ty| lowerer.context.lower_type(lowerer.machine_id, raw_ty, &[]))
                    .transpose()?
                    .flatten();
                let target = if result_type.is_some() {
                    Target::Value(Expression::new(
                        ExpressionKind::Record {
                            fields: std::sync::Arc::from([]),
                            erased: std::sync::Arc::from([]),
                            mutable_omission: None,
                            package_witnesses: std::sync::Arc::from([]),
                        },
                        result_type,
                        call_origin,
                    ))
                } else {
                    Target::Unit
                };
                out.push(Statement::Arm {
                    guard: ArmGuard::Always,
                    target,
                    source: call_origin,
                });
            }
            return Ok(true);
        }
        BuildCall::ExcludeCrash | BuildCall::ExcludePhysicalAuthority => {
            let expression =
                lower_enum_exclusion(lowerer, operation, call, &arguments, call_span, call_origin)?;
            out.push(Statement::Evaluate {
                expression,
                discards_result: true,
            });
            lowerer.collected_calls.push(SideTableCallSite {
                machine: lowerer.machine_id,
                path: std::sync::Arc::from(format!("Build::{operation_name}")),
                span: call_span,
            });
        }
        BuildCall::EnableUnsafe => {
            let expression = lower_enable_unsafe_selection(
                lowerer,
                expression_handle,
                call,
                &arguments,
                call_span,
                call_origin,
            )?;
            out.push(Statement::Evaluate {
                expression,
                discards_result: true,
            });
            lowerer.collected_calls.push(SideTableCallSite {
                machine: lowerer.machine_id,
                path: std::sync::Arc::from(format!("Build::{operation_name}")),
                span: call_span,
            });
        }
        BuildCall::SelectProvider
        | BuildCall::ExcludeService
        | BuildCall::AuditService
        | BuildCall::SelectRepresentation
        | BuildCall::AcceptBoundary
        | BuildCall::BindNative
        | BuildCall::ExportNative
        | BuildCall::AwaitProvider
        | BuildCall::ExportProvider
        | BuildCall::ExportMathematics
        | BuildCall::RequireWireCompatibility => {
            let operation = operation.selection().expect("targeted Build selection");
            let expression =
                lower_targeted_selection(lowerer, expression_handle, call, operation, &arguments)?;
            out.push(Statement::Evaluate {
                expression,
                discards_result: true,
            });
            lowerer.collected_calls.push(SideTableCallSite {
                machine: lowerer.machine_id,
                path: std::sync::Arc::from(format!("Build::{operation_name}")),
                span: call_span,
            });
        }
        BuildCall::Unsupported => {
            return Err(
                Unserved::Call("unsupported Build::* operation in side-table lowering")
                    .at_machine(lowerer.machine_id),
            );
        }
    }

    if is_tail {
        out.push(Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Unit,
            source: call_origin,
        });
    }
    Ok(true)
}

fn make_boundary_call(
    boundary: semantic_vocabulary::BoundaryMachineId,
    arguments: Vec<Expression>,
    result: Option<ValueType>,
    designated: Option<DesignatedOperands>,
    source: SourceOrigin,
) -> Expression {
    Expression::new(
        ExpressionKind::Call {
            callee: CallTarget::Boundary {
                boundary,
                installed_interrupt: None,
            },
            required_contract: None,
            static_reach_binding: None,
            static_reach_arguments: std::sync::Arc::from([]),
            forwarded_binders: std::sync::Arc::from([]),
            proof_arguments: std::sync::Arc::from([]),
            arguments: std::sync::Arc::from(arguments),
            designated,
        },
        result,
        source,
    )
}

/// Lowers a `Build::bind(builder, slot, implementation)` (from either
/// `StatementNode::RootBinding` or an expression statement) into the two-step
/// `BuildBindingOperations::prepare` -> `BuildBindingOperations::bind`
/// boundary protocol when the Build prelude is present.
pub(super) fn emit_root_binding(
    lowerer: &mut BodyLowerer<'_, '_>,
    receiver_handle: ExpressionHandle,
    slot_path: String,
    implementation_path: String,
    implementation_operand: ExpressionHandle,
    call_span: source_text::SourceSpan,
    call_origin: SourceOrigin,
    out: &mut Vec<Statement>,
) -> Checked<()> {
    let delegated = implementation_operand.is_valid();
    lowerer
        .context
        .as_mut_or_defer(lowerer.machine_id)?
        .root_bindings
        .push(SideTableRootBinding {
            machine: lowerer.machine_id,
            slot_path: std::sync::Arc::from(slot_path.as_str()),
            implementation_path: std::sync::Arc::from(implementation_path.as_str()),
            span: call_span,
        });
    let builder_expression = if receiver_handle.is_valid() {
        Some(lowerer.selection_receiver(receiver_handle)?)
    } else {
        None
    };
    let operand_expression = if delegated {
        Some(lowerer.lower_expression(implementation_operand)?)
    } else {
        None
    };

    let prepare_boundary = binding_boundary(&lowerer.context, Selection::Prepare);
    let commit = if delegated {
        Selection::BindDescription
    } else {
        Selection::Bind
    };
    let commit_boundary = binding_boundary(&lowerer.context, commit);

    if let (Some(builder_expression), Some(prepare_boundary), Some(commit_boundary)) =
        (builder_expression, prepare_boundary, commit_boundary)
    {
        let selection_index =
            u32::try_from(lowerer.context.build_selections.len()).map_err(|_| {
                Unserved::Call("too many lowered Build selections").at_machine(lowerer.machine_id)
            })?;
        lowerer
            .context
            .as_mut_or_defer(lowerer.machine_id)?
            .build_selections
            .push(
                terminal_check_tables::program::LoweredBuildSelection::Entry {
                    source_span: call_span,
                    slot: slot_path.into_boxed_str(),
                    implementation: implementation_path.into_boxed_str(),
                    delegated,
                },
            );
        let designated = Some(DesignatedOperands {
            selecting: lowerer.machine_id,
            readiness: None,
            selection_index: Some(selection_index),
        });
        let prepare_sig_info = lowerer.context.boundaries.row(prepare_boundary).map(|row| {
            (
                row.signature.parameters.clone(),
                row.signature
                    .borrowed
                    .iter()
                    .map(|item| (item.position, item.access))
                    .collect::<Vec<_>>(),
            )
        });
        let adapted_builder = lowerer.adapt_call_argument(
            receiver_handle,
            builder_expression,
            0,
            prepare_sig_info.as_ref(),
        )?;
        let ticket_type = lowerer
            .context
            .boundaries
            .rows
            .get(prepare_boundary)
            .and_then(|boundary| boundary.signature.result);
        let prepare_call = make_boundary_call(
            prepare_boundary,
            vec![adapted_builder],
            ticket_type,
            designated,
            call_origin,
        );
        let mut commit_arguments = vec![prepare_call];
        if let Some(operand_expression) = operand_expression {
            commit_arguments.push(operand_expression);
        }
        let commit_call = make_boundary_call(
            commit_boundary,
            commit_arguments,
            None,
            designated,
            call_origin,
        );
        out.push(Statement::Evaluate {
            expression: commit_call,
            discards_result: true,
        });
    } else if let Some(operand_expression) = operand_expression {
        out.push(Statement::Evaluate {
            expression: operand_expression,
            discards_result: true,
        });
    }
    Ok(())
}

fn extract_service_argument_path(
    syntax: &SyntaxTrees,
    call: &TableCallExpression,
) -> Option<String> {
    let argument = call.machine_arguments.first()?;
    if !argument.path.is_empty() {
        return Some(
            argument
                .path
                .iter()
                .map(|ident| ident.as_str(syntax))
                .collect::<Vec<_>>()
                .join("::"),
        );
    }
    if argument.type_reference.is_valid() {
        match syntax
            .type_references
            .type_reference(argument.type_reference)
        {
            syntax_trees::types::TypeReferenceNode::Named(ident) => {
                return Some(ident.as_str(syntax).to_owned());
            }
            syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } => {
                return Some(base_name.as_str(syntax).to_owned());
            }
            syntax_trees::types::TypeReferenceNode::Reference { .. }
            | syntax_trees::types::TypeReferenceNode::Constrained { .. }
            | syntax_trees::types::TypeReferenceNode::FixedArray { .. }
            | syntax_trees::types::TypeReferenceNode::Slice { .. }
            | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
            | syntax_trees::types::TypeReferenceNode::Callable { .. }
            | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
            | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
            | syntax_trees::types::TypeReferenceNode::Unit => {}
        }
    }
    None
}

/// Lowers expression-position `Build::service::<Service>(builder)` into
/// `BuildBindingOperations::describe_service(BuildBindingOperations::prepare(builder))`
/// carrying `LoweredBuildSelection::DescribeService` when the Build prelude is present.
pub(super) fn try_lower_designated_build_expression(
    lowerer: &mut BodyLowerer<'_, '_>,
    expression_handle: ExpressionHandle,
    call: &TableCallExpression,
    result_type: Option<ValueType>,
    source: SourceOrigin,
) -> Checked<Option<Expression>> {
    let syntax = lowerer.context.syntax;
    if lowerer
        .context
        .dense_index
        .expression_slot(expression_handle)
        .and_then(|slot| lowerer.context.typed.build_method(slot))
        == Some(language_core::build_operations::BuildFacetMethod::Group)
    {
        if !syntax
            .expressions
            .expression_handles(call.arguments)
            .is_empty()
            || !call.receiver.is_valid()
        {
            return Err(
                Unserved::Call("invalid test registration receiver or arguments")
                    .at_machine(lowerer.machine_id),
            );
        }
        if !matches!(call.machine_arguments.len(), 1 | 2) {
            return Err(crate::reject(
                lowerer.machine_id,
                crate::SourceOrigin::of(syntax.expressions.source_span(expression_handle)),
                "test group registration requires one exact trait machine requirement and an optional adapter machine",
            ));
        }
        let expression = lower_targeted_selection(
            lowerer,
            expression_handle,
            call,
            BuildOperation::TestGroupRegistration,
            &[call.receiver],
        )?;
        lowerer.collected_calls.push(SideTableCallSite {
            machine: lowerer.machine_id,
            path: "BuildTests::group".into(),
            span: syntax.expressions.source_span(expression_handle),
        });
        return Ok(Some(expression));
    }
    if let Some(operation) = lowerer
        .context
        .resolved
        .build_operation_for_expression(lowerer.context.dense_index, expression_handle)
    {
        let missing = |message| Unserved::Call(message).at_machine(lowerer.machine_id);
        let &[operand] = syntax.expressions.expression_handles(call.arguments) else {
            return Err(missing("a Product description needs one declaration"));
        };
        let path = extract_build_operand_path(syntax, operand)
            .ok_or_else(|| missing("a Product description lost its declaration path"))?;
        let description_operand = if let ExpressionNode::Name {
            members,
            application: Some(app),
        } = syntax.expressions.expression(operand)
        {
            let synthetic = syntax_trees::expression::StaticMachineArgument {
                type_reference: syntax_trees::types::TypeReferenceHandle::invalid(),
                path: std::sync::Arc::from(syntax.expressions.identifier_path_members(*members)),
                application: Some(app.clone()),
                const_literal: None,
                evidence_projection: None,
            };
            declaration_operand(lowerer, &synthetic)
        } else {
            None
        };
        let (_, boundary) = lowerer
            .context
            .description_boundaries
            .iter()
            .find(|(selected, _)| *selected == operation)
            .copied()
            .ok_or_else(|| missing("missing installed Build description boundary"))?;
        let selecting_machine = lowerer
            .context
            .machine_decl(lowerer.source)
            .ok_or_else(|| missing("a Product description lost its selecting machine"))?
            .name
            .source_span();
        let source_span = syntax.expressions.source_span(expression_handle);
        let operand_span = syntax.expressions.source_span(operand);
        let selection_index = u32::try_from(lowerer.context.build_selections.len())
            .map_err(|_| missing("too many Build selections"))?;
        lowerer
            .context
            .as_mut_or_defer(lowerer.machine_id)?
            .build_selections
            .push(
                terminal_check_tables::program::LoweredBuildSelection::Description {
                    operation,
                    boundary,
                    source_span,
                    selecting_machine,
                    operand_span,
                    path: path.into_boxed_str(),
                    operand: description_operand,
                },
            );
        let recording = DesignatedOperands {
            selecting: lowerer.machine_id,
            readiness: None,
            selection_index: Some(selection_index),
        };
        return Ok(Some(make_boundary_call(
            boundary,
            Vec::new(),
            result_type,
            Some(recording),
            source,
        )));
    }
    if designated_call(&lowerer.context, expression_handle) != Some(BuildCall::Service) {
        return Ok(None);
    }
    let Some(prepare_boundary) = binding_boundary(&lowerer.context, Selection::Prepare) else {
        return Ok(None);
    };
    let Some(describe_boundary) = binding_boundary(&lowerer.context, Selection::DescribeService)
    else {
        return Ok(None);
    };
    let arguments: Vec<ExpressionHandle> = syntax
        .expressions
        .expression_handles(call.arguments)
        .to_vec();
    let Some(&builder_arg) = arguments.first() else {
        return Err(Unserved::Call("Build::service requires a builder argument")
            .at_machine(lowerer.machine_id));
    };
    let Some(service_path) = extract_service_argument_path(syntax, call) else {
        return Err(
            Unserved::Call("Build::service requires a service declaration type argument")
                .at_machine(lowerer.machine_id),
        );
    };
    let call_span = syntax.expressions.source_span(expression_handle);
    let builder_expression = lowerer.lower_expression(builder_arg)?;
    let selection_index = u32::try_from(lowerer.context.build_selections.len()).map_err(|_| {
        Unserved::Call("too many lowered Build selections").at_machine(lowerer.machine_id)
    })?;
    lowerer
        .context
        .as_mut_or_defer(lowerer.machine_id)?
        .build_selections
        .push(
            terminal_check_tables::program::LoweredBuildSelection::DescribeService {
                source_span: call_span,
                service_path: service_path.into_boxed_str(),
            },
        );
    let designated = Some(DesignatedOperands {
        selecting: lowerer.machine_id,
        readiness: None,
        selection_index: Some(selection_index),
    });
    let ticket_type = lowerer
        .context
        .boundaries
        .rows
        .get(prepare_boundary)
        .and_then(|boundary| boundary.signature.result);
    let describe_result = result_type.or_else(|| {
        lowerer
            .context
            .boundaries
            .rows
            .get(describe_boundary)
            .and_then(|boundary| boundary.signature.result)
    });
    let prepare_sig_info = lowerer.context.boundaries.row(prepare_boundary).map(|row| {
        (
            row.signature.parameters.clone(),
            row.signature
                .borrowed
                .iter()
                .map(|item| (item.position, item.access))
                .collect::<Vec<_>>(),
        )
    });
    let adapted_builder = lowerer.adapt_call_argument(
        builder_arg,
        builder_expression,
        0,
        prepare_sig_info.as_ref(),
    )?;
    let prepare_call = make_boundary_call(
        prepare_boundary,
        vec![adapted_builder],
        ticket_type,
        designated,
        source,
    );
    let describe_call = make_boundary_call(
        describe_boundary,
        vec![prepare_call],
        describe_result,
        designated,
        source,
    );
    lowerer.collected_calls.push(SideTableCallSite {
        machine: lowerer.machine_id,
        path: std::sync::Arc::from("Build::service"),
        span: call_span,
    });
    Ok(Some(describe_call))
}

fn designated_selection(
    lowerer: &mut BodyLowerer<'_, '_>,
    operation: BuildOperation,
    span: source_text::SourceSpan,
    operands: Vec<LoweredBuildOperand>,
    readiness_service: Option<semantic_vocabulary::ServiceId>,
    locator: Option<LoweredNativeLocator>,
) -> Checked<DesignatedOperands> {
    let machine = lowerer.machine_id;
    let selecting_machine = lowerer
        .context
        .machine_decl(lowerer.source)
        .ok_or_else(|| Unserved::Call("missing Build selection author").at_machine(machine))?
        .name
        .source_span();
    let native_author = if operation == BuildOperation::NativeBinding {
        let refused =
            || Unserved::Call("native formation lost its checked Build author").at_machine(machine);
        let author = selecting_machine;
        let occurrence = span;
        let files = lowerer.context.sources.ok_or_else(refused)?;
        let entry = lowerer.context.build_entry_span.ok_or_else(refused)?;
        let source = files.file_at(author).ok_or_else(refused)?;
        if author.source_id != occurrence.source_id
            || !files.source_is_selected(author.source_id)
            || !files.same_package(author, entry)
            || source.dependency_scope != source_provenance::DependencyScope::Build
            || source
                .source
                .get(occurrence.span.start..occurrence.span.end)
                .is_none()
        {
            return Err(refused());
        }
        let name = source
            .source
            .get(author.span.start..author.span.end)
            .ok_or_else(refused)?;
        let declaration_path = format!(
            "{}::{name}",
            source.logical_filename().map_err(|_| refused())?
        );
        let callable_identity = format!("{declaration_path}@{}", author.span.start);
        // Hash the file's content digest, occurrence byte range, and
        // package-relative callable identity instead of `SourceId`, which
        // is an invocation-local capture number.
        let digest = files.content_digest(author.source_id).ok_or_else(refused)?;
        let mut bytes = Vec::from(b"omega-native-binding-occurrence-v1");
        bytes.extend_from_slice(&digest);
        bytes.extend_from_slice(&(occurrence.span.start as u64).to_le_bytes());
        bytes.extend_from_slice(&(occurrence.span.end as u64).to_le_bytes());
        bytes.extend_from_slice(callable_identity.as_bytes());
        Some(std::sync::Arc::new(
            terminal_check_tables::program::LoweredNativeAuthor {
                author_package: source.package_identity,
                root_scope: files.same_package(author, entry),
                callable_identity: callable_identity.into_boxed_str(),
                declaration_path: declaration_path.into_boxed_str(),
                source_occurrence_digest: source_provenance::source_content_digest(&bytes),
                resolution_stratum: source.resolution_stratum,
            },
        ))
    } else {
        None
    };
    let index = u32::try_from(lowerer.context.build_selections.len())
        .map_err(|_| Unserved::Call("too many lowered Build selections").at_machine(machine))?;
    lowerer
        .context
        .as_mut_or_defer(machine)?
        .build_selections
        .push(LoweredBuildSelection::Declaration {
            source_span: span,
            operation,
            operands: operands.into(),
            readiness_service,
            native_author,
            selecting_machine,
            locator,
        });
    Ok(DesignatedOperands {
        selecting: machine,
        readiness: None,
        selection_index: Some(index),
    })
}

fn lower_typed_id_to_build_type(
    lowerer: &BodyLowerer<'_, '_>,
    type_id: TypeId,
    span: source_text::SourceSpan,
) -> Option<LoweredBuildType> {
    use typed_trees::side_table::{REFERENCE_ACCESS_MUTABLE, TypeKind};
    let primitive_name = match type_id {
        TypeId::UNIT => return Some(LoweredBuildType::Unit),
        TypeId::STR => Some("str"),
        TypeId::U8 => Some("u8"),
        TypeId::U16 => Some("u16"),
        TypeId::U32 => Some("u32"),
        TypeId::U64 => Some("u64"),
        TypeId::I8 => Some("i8"),
        TypeId::I16 => Some("i16"),
        TypeId::I32 => Some("i32"),
        TypeId::I64 => Some("i64"),
        TypeId::ADDRESS => Some("address"),
        TypeId::F32 => Some("f32"),
        TypeId::F64 => Some("f64"),
        _ => None,
    };
    if let Some(name) = primitive_name {
        return Some(LoweredBuildType::Named(Box::from(name), span));
    }
    let row = lowerer.context.typed.type_pool.row(type_id)?;
    match row.kind {
        TypeKind::Unit => Some(LoweredBuildType::Unit),
        TypeKind::Bool => Some(LoweredBuildType::Named(
            lowerer
                .context
                .typed
                .type_pool
                .scalar_name(type_id)?
                .into_boxed_str(),
            span,
        )),
        TypeKind::Data => {
            let item = lowerer.context.item_for_symbol(row.data_first)?;
            let syntax_trees::item::Item::Data(data) = lowerer.context.syntax.items.item(item)
            else {
                return None;
            };
            Some(LoweredBuildType::Named(
                Box::from(data.name.as_str(lowerer.context.syntax)),
                span,
            ))
        }
        TypeKind::GenericInstance => {
            let item = lowerer.context.item_for_symbol(row.data_first)?;
            let syntax_trees::item::Item::Data(data) = lowerer.context.syntax.items.item(item)
            else {
                return None;
            };
            let arguments = lowerer
                .context
                .typed
                .type_pool
                .arguments_slice(row.data_second, row.data_third)
                .iter()
                .map(|&raw| {
                    if let Some(const_id) =
                        prepared_source::side_table::decode_spec_const_value(raw)
                    {
                        return match lowerer.context.prepared.const_value(const_id)? {
                            prepared_source::side_table::PreparedConstValue::Uint(bits) => {
                                Some(LoweredBuildType::ConstUnsigned(bits))
                            }
                            prepared_source::side_table::PreparedConstValue::Int(bits)
                                if bits >= 0 =>
                            {
                                Some(LoweredBuildType::ConstUnsigned(bits as u64))
                            }
                            prepared_source::side_table::PreparedConstValue::Bool(flag) => {
                                Some(LoweredBuildType::ConstBool(flag))
                            }
                            _ => None,
                        };
                    }
                    let argument_type = TypeId::new(raw)?;
                    lower_typed_id_to_build_type(lowerer, argument_type, span)
                })
                .collect::<Option<std::sync::Arc<[_]>>>()?;
            Some(LoweredBuildType::Generic {
                name: (Box::from(data.name.as_str(lowerer.context.syntax)), span),
                lifetimes: std::sync::Arc::from([]),
                arguments,
            })
        }
        TypeKind::Reference => {
            let referee_type = TypeId::new(row.data_first)?;
            let referee =
                std::sync::Arc::new(lower_typed_id_to_build_type(lowerer, referee_type, span)?);
            let access = if row.data_second == REFERENCE_ACCESS_MUTABLE {
                language_core::ReferenceAccess::Mutable
            } else {
                language_core::ReferenceAccess::Shared
            };
            Some(LoweredBuildType::Reference {
                referee,
                access,
                lifetime: None,
            })
        }
        TypeKind::Slice => {
            let element_type = TypeId::new(row.data_first)?;
            Some(LoweredBuildType::Slice(std::sync::Arc::new(
                lower_typed_id_to_build_type(lowerer, element_type, span)?,
            )))
        }
        TypeKind::ConstInteger => lowerer
            .context
            .resolve_const_type_arg_u64(type_id)
            .map(LoweredBuildType::ConstUnsigned),
        _ => None,
    }
}

fn resolve_build_const_arg(lowerer: &BodyLowerer<'_, '_>, name: &str) -> Option<LoweredBuildType> {
    let syntax = lowerer.context.syntax;
    if let super::context::MachineSource::Item(item_handle) = lowerer.source
        && let syntax_trees::item::Item::Machine(machine_def) = syntax.items.item(item_handle)
    {
        for (ordinal, parameter) in syntax
            .items
            .type_parameters(machine_def.type_parameters)
            .iter()
            .enumerate()
        {
            if parameter.name.as_str(syntax) != name {
                continue;
            }
            match parameter.kind {
                syntax_trees::item::TypeParameterKind::Const { .. } => {
                    if let Some(&(_, value)) = lowerer
                        .context
                        .active_const_overrides
                        .iter()
                        .find(|&&(index, _)| index == ordinal)
                    {
                        return Some(LoweredBuildType::ConstUnsigned(value));
                    }
                    if let Some(&raw_arg) = lowerer.spec_type_args.get(ordinal) {
                        if let Some(const_id) =
                            prepared_source::side_table::decode_spec_const_value(raw_arg)
                        {
                            return match lowerer.context.prepared.const_value(const_id)? {
                                prepared_source::side_table::PreparedConstValue::Uint(bits) => {
                                    Some(LoweredBuildType::ConstUnsigned(bits))
                                }
                                prepared_source::side_table::PreparedConstValue::Int(bits)
                                    if bits >= 0 =>
                                {
                                    Some(LoweredBuildType::ConstUnsigned(bits as u64))
                                }
                                prepared_source::side_table::PreparedConstValue::Bool(flag) => {
                                    Some(LoweredBuildType::ConstBool(flag))
                                }
                                _ => None,
                            };
                        }
                        if let Some(arg_ty) = typed_trees::side_table::TypeId::new(raw_arg)
                            && let Some(value) = lowerer.context.resolve_const_type_arg_u64(arg_ty)
                        {
                            return Some(LoweredBuildType::ConstUnsigned(value));
                        }
                    }
                }
                syntax_trees::item::TypeParameterKind::Type => {
                    if let Some(&raw_arg) = lowerer.spec_type_args.get(ordinal)
                        && let Some(arg_ty) = typed_trees::side_table::TypeId::new(raw_arg)
                    {
                        return lower_typed_id_to_build_type(
                            lowerer,
                            arg_ty,
                            parameter.name.source_span(),
                        );
                    }
                }
                syntax_trees::item::TypeParameterKind::Implementation
                | syntax_trees::item::TypeParameterKind::Value { .. }
                | syntax_trees::item::TypeParameterKind::Proof { .. }
                | syntax_trees::item::TypeParameterKind::Machine { .. }
                | syntax_trees::item::TypeParameterKind::Proposition { .. }
                | syntax_trees::item::TypeParameterKind::SomeType => {}
            }
        }
    }
    None
}

fn resolve_build_const_override(lowerer: &BodyLowerer<'_, '_>, name: &str) -> Option<u64> {
    match resolve_build_const_arg(lowerer, name)? {
        LoweredBuildType::ConstUnsigned(value) => Some(value),
        _ => None,
    }
}

fn lower_build_type(
    lowerer: &BodyLowerer<'_, '_>,
    handle: syntax_trees::types::TypeReferenceHandle,
) -> Option<LoweredBuildType> {
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};
    let syntax = lowerer.context.syntax;
    let name_pair = |identifier: &syntax_trees::identifier::Identifier| {
        (
            Box::from(identifier.as_str(syntax)),
            identifier.source_span(),
        )
    };
    match syntax.type_references.type_reference(handle) {
        TypeReferenceNode::Unit => Some(LoweredBuildType::Unit),
        TypeReferenceNode::Named(identifier) => {
            let text = identifier.as_str(syntax);
            if let Some(value) = resolve_build_const_arg(lowerer, text) {
                Some(value)
            } else {
                Some(LoweredBuildType::Named(
                    Box::from(text),
                    identifier.source_span(),
                ))
            }
        }
        TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments,
            arguments,
        } => {
            let lowered_arguments = syntax
                .type_references
                .type_reference_handles(*arguments)
                .iter()
                .map(|&child| lower_build_type(lowerer, child))
                .collect::<Option<std::sync::Arc<[_]>>>()?;
            Some(LoweredBuildType::Generic {
                name: name_pair(base_name),
                lifetimes: lifetime_arguments.iter().map(name_pair).collect(),
                arguments: lowered_arguments,
            })
        }
        TypeReferenceNode::Reference {
            referee,
            access,
            lifetime,
        } => Some(LoweredBuildType::Reference {
            referee: std::sync::Arc::new(lower_build_type(lowerer, *referee)?),
            access: *access,
            lifetime: lifetime.as_ref().map(name_pair),
        }),
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let element = std::sync::Arc::new(lower_build_type(lowerer, *element_type)?);
            let resolved_length = match length {
                FixedArrayLength::Literal(count) => *count,
                FixedArrayLength::ConstParameter(identifier) => usize::try_from(
                    resolve_build_const_override(lowerer, identifier.as_str(syntax))?,
                )
                .ok()?,
                FixedArrayLength::Expression(expr_ref) => {
                    match lower_build_type(lowerer, *expr_ref)? {
                        LoweredBuildType::ConstUnsigned(count) => usize::try_from(count).ok()?,
                        _ => return None,
                    }
                }
                FixedArrayLength::ConstCall(_) => return None,
            };
            Some(LoweredBuildType::Array {
                element,
                length: resolved_length,
            })
        }
        TypeReferenceNode::Slice { element_type } => Some(LoweredBuildType::Slice(
            std::sync::Arc::new(lower_build_type(lowerer, *element_type)?),
        )),
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let base = std::sync::Arc::new(lower_build_type(lowerer, *base_type)?);
            let lowered_constraints = syntax
                .type_references
                .constraints(*constraints)
                .iter()
                .map(|constraint| {
                    let arguments = syntax
                        .type_references
                        .type_reference_handles(constraint.arguments)
                        .iter()
                        .map(|&child| lower_build_type(lowerer, child))
                        .collect::<Option<std::sync::Arc<[_]>>>()?;
                    Some(terminal_check_tables::program::LoweredBuildConstraint {
                        name: name_pair(&constraint.name),
                        arguments,
                    })
                })
                .collect::<Option<std::sync::Arc<[_]>>>()?;
            Some(LoweredBuildType::Constrained {
                base,
                constraints: lowered_constraints,
            })
        }
        TypeReferenceNode::ConstExpression(expr_handle) => {
            let value = lowerer
                .context
                .evaluate_const_u64_expression(*expr_handle, false, 0)?;
            Some(LoweredBuildType::ConstUnsigned(value))
        }
        _ => None,
    }
}

fn declaration_operand(
    lowerer: &BodyLowerer<'_, '_>,
    argument: &syntax_trees::expression::StaticMachineArgument,
) -> Option<LoweredBuildOperand> {
    let syntax = lowerer.context.syntax;
    if argument.evidence_projection.is_some() {
        return None;
    }
    if let Some(const_literal) = &argument.const_literal {
        let value = const_literal.value_u64()?;
        let const_unsigned_type = const_literal
            .landing()
            .map(|landing| Box::from(landing.landed_type.name()));
        return Some(LoweredBuildOperand {
            path: std::sync::Arc::from([]),
            application: None,
            structural_type: None,
            const_unsigned: Some((value, source_text::SourceSpan::default())),
            const_unsigned_type,
        });
    }
    let name_pair = |identifier: &syntax_trees::identifier::Identifier| {
        (
            Box::from(identifier.as_str(syntax)),
            identifier.source_span(),
        )
    };
    let path_slice = if !argument.path.is_empty() {
        if argument.path.len() == 1
            && argument.application.is_none()
            && let Some(const_arg) =
                resolve_build_const_arg(lowerer, argument.path[0].as_str(syntax))
        {
            return Some(match const_arg {
                LoweredBuildType::ConstUnsigned(value) => LoweredBuildOperand {
                    path: std::sync::Arc::from([]),
                    application: None,
                    structural_type: None,
                    const_unsigned: Some((value, argument.path[0].source_span())),
                    const_unsigned_type: None,
                },
                other => LoweredBuildOperand {
                    path: std::sync::Arc::from([]),
                    application: None,
                    structural_type: Some(std::sync::Arc::new(other)),
                    const_unsigned: None,
                    const_unsigned_type: None,
                },
            });
        }
        Some(argument.path.as_ref())
    } else if argument.type_reference.is_valid() {
        match syntax
            .type_references
            .type_reference(argument.type_reference)
        {
            syntax_trees::types::TypeReferenceNode::Named(identifier) => {
                if argument.application.is_none()
                    && let Some(const_arg) =
                        resolve_build_const_arg(lowerer, identifier.as_str(syntax))
                {
                    return Some(match const_arg {
                        LoweredBuildType::ConstUnsigned(value) => LoweredBuildOperand {
                            path: std::sync::Arc::from([]),
                            application: None,
                            structural_type: None,
                            const_unsigned: Some((value, identifier.source_span())),
                            const_unsigned_type: None,
                        },
                        other => LoweredBuildOperand {
                            path: std::sync::Arc::from([]),
                            application: None,
                            structural_type: Some(std::sync::Arc::new(other)),
                            const_unsigned: None,
                            const_unsigned_type: None,
                        },
                    });
                }
                Some(std::slice::from_ref(identifier))
            }
            _ => {
                let lowered_type = lower_build_type(lowerer, argument.type_reference)?;
                return Some(LoweredBuildOperand {
                    path: std::sync::Arc::from([]),
                    application: None,
                    structural_type: Some(std::sync::Arc::new(lowered_type)),
                    const_unsigned: None,
                    const_unsigned_type: None,
                });
            }
        }
    } else {
        None
    };
    let path: std::sync::Arc<[(Box<str>, source_text::SourceSpan)]> =
        path_slice?.iter().map(name_pair).collect();
    let application = if let Some(application) = &argument.application {
        let arguments = application
            .arguments
            .iter()
            .map(|child| declaration_operand(lowerer, child))
            .collect::<Option<std::sync::Arc<[_]>>>()?;
        let member = if application.member.is_valid() {
            Some(declaration_operand(
                lowerer,
                syntax.expressions.static_member(application.member)?,
            )?)
        } else {
            None
        };
        Some(std::sync::Arc::new(LoweredBuildApplication {
            lifetimes: application
                .lifetime_arguments
                .iter()
                .map(name_pair)
                .collect(),
            arguments,
            member,
        }))
    } else {
        None
    };
    let structural_type = if !path.is_empty() {
        let combined_name = path
            .iter()
            .map(|(text, _)| text.as_ref())
            .collect::<Vec<_>>()
            .join("::")
            .into_boxed_str();
        let mut combined_span = path[0].1;
        if let Some((_, last_span)) = path.last() {
            combined_span.span.end = last_span.span.end;
        }
        match &application {
            None => Some(std::sync::Arc::new(LoweredBuildType::Named(
                combined_name,
                combined_span,
            ))),
            Some(app) if app.member.is_none() => app
                .arguments
                .iter()
                .map(|arg| {
                    if let Some(ty) = &arg.structural_type {
                        Some((**ty).clone())
                    } else if let Some((value, _)) = arg.const_unsigned {
                        Some(LoweredBuildType::ConstUnsigned(value))
                    } else {
                        None
                    }
                })
                .collect::<Option<std::sync::Arc<[_]>>>()
                .map(|arguments| {
                    std::sync::Arc::new(LoweredBuildType::Generic {
                        name: (combined_name, combined_span),
                        lifetimes: app.lifetimes.clone(),
                        arguments,
                    })
                }),
            Some(_) => None,
        }
    } else {
        None
    };
    Some(LoweredBuildOperand {
        path,
        application,
        structural_type,
        const_unsigned: None,
        const_unsigned_type: None,
    })
}
fn native_locator(
    context: &super::context::SideTableContext<'_>,
    operation: BuildOperation,
    carrier: TypeId,
) -> Option<LoweredNativeLocator> {
    use typed_trees::side_table::TypeKind;
    let pool = &context.typed.type_pool;
    let row = pool.row(carrier)?;
    if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
        return None;
    }
    let syntax_trees::item::Item::Data(data) = context
        .syntax
        .items
        .item(context.item_for_symbol(row.data_first)?)
    else {
        return None;
    };
    if !context
        .resolved
        .external_binding_sources
        .contains(&data.name.source_span().source_id)
    {
        return None;
    }
    let widths = || {
        if row.kind != TypeKind::GenericInstance {
            return None;
        }
        let arguments: &[u32; 3] = pool
            .arguments_slice(row.data_second, row.data_third)
            .try_into()
            .ok()?;
        let [first, second, third] =
            arguments.map(|argument| context.resolve_raw_const_arg_u64(argument));
        Some([first?, second?, third?])
    };
    match (operation, data.name.as_str(context.syntax)) {
        (BuildOperation::NativeBinding, "FunctionFieldBinding") => {
            Some(LoweredNativeLocator::FunctionFieldBinding)
        }
        (BuildOperation::NativeBinding, "ForeignBinding") => {
            widths().map(LoweredNativeLocator::ForeignBinding)
        }
        (BuildOperation::NativeExport, "ForeignExport") => {
            widths().map(LoweredNativeLocator::ForeignExport)
        }
        _ => None,
    }
}

// Instantiate the installed generic protocol with the checked argument type.
// A user trait with the same spelling cannot issue a selection.
fn specialized_protocol(
    lowerer: &mut BodyLowerer<'_, '_>,
    operation: Selection,
    carrier: TypeId,
) -> Option<semantic_vocabulary::BoundaryMachineId> {
    let Ok(context) = lowerer.context.as_mut_or_defer(lowerer.machine_id) else {
        return None;
    };
    let owner = language_core::build_protocol::SELECTION_PROTOCOL;
    let method = operation.requirement_name();
    let syntax = context.syntax;
    let mut signatures =
        context
            .resolved
            .build_prelude_members
            .iter()
            .filter_map(|&(handle, _)| {
                let signature = syntax.items.state_signature(handle);
                if signature.name.as_str(syntax) != method || signature.type_parameters.len() != 1 {
                    return None;
                }
                let item = context.trait_for_state_signature(handle)?;
                let syntax_trees::item::Item::Trait(definition) = syntax.root_item(item) else {
                    return None;
                };
                if definition.name.as_str(syntax) != owner {
                    return None;
                }
                Some((
                    handle,
                    context.resolved.item_symbol(context.dense_index, item)?,
                ))
            });
    let (handle, symbol) = signatures.next()?;
    if signatures.next().is_some() {
        return None;
    }
    let type_args = vec![carrier.raw()];
    if let Some(row) = context.specialized_boundary_methods.iter().find(|row| {
        row.requirement.signature == handle && row.type_args.as_ref() == type_args.as_slice()
    }) {
        return Some(row.boundary_id);
    }
    let previous = context.boundary_method.replace(handle);
    let boundary = super::declarations::register_boundary_trait_method(
        context,
        lowerer.machine_id,
        owner,
        method,
        handle,
        super::declarations::BoundaryTraitMethodOptions {
            type_args: &type_args,
            ..super::declarations::BoundaryTraitMethodOptions::default()
        },
    );
    context.boundary_method = previous;
    let boundary_id = boundary?;
    context
        .specialized_boundary_methods
        .push(super::context::SpecializedBoundaryMethod {
            requirement: super::BoundaryRequirement {
                owner: symbol,
                signature: handle,
            },
            boundary_id,
            type_args: std::sync::Arc::from(type_args),
            type_arg_refs: std::sync::Arc::from([]),
            type_arg_domains: std::sync::Arc::from([]),
            const_overrides: std::sync::Arc::from([]),
        });
    Some(boundary_id)
}

pub(super) fn exclusion_encoder(
    context: &super::context::SideTableContext<'_>,
    operation: BuildCall,
) -> Option<(
    terminal_check_tables::program::LoweredExclusionVocabulary,
    u32,
)> {
    use terminal_check_tables::program::LoweredExclusionVocabulary;
    let (vocabulary, helper) = match operation {
        BuildCall::ExcludeCrash => (
            LoweredExclusionVocabulary::CrashCause,
            "build_exclusion_crash_code",
        ),
        BuildCall::ExcludePhysicalAuthority => (
            LoweredExclusionVocabulary::PhysicalAuthorityClass,
            "build_exclusion_physical_code",
        ),
        _ => return None,
    };
    let syntax = context.syntax;
    let resolved = context.resolved;
    let mut encoders = syntax.root_item_handles().iter().filter_map(|&handle| {
        let syntax_trees::item::Item::Machine(declaration) = syntax.root_item(handle) else {
            return None;
        };
        (resolved
            .prelude_sources
            .contains(&declaration.name.source_span().source_id)
            && declaration.name.as_str(syntax) == helper)
            .then_some(handle)
    });
    let symbol = encoders
        .next()
        .filter(|_| encoders.next().is_none())
        .and_then(|handle| resolved.item_symbol(context.dense_index, handle))?;
    Some((vocabulary, symbol.raw()))
}

fn lower_enum_exclusion(
    lowerer: &mut BodyLowerer<'_, '_>,
    operation: BuildCall,
    call: &TableCallExpression,
    arguments: &[ExpressionHandle],
    call_span: source_text::SourceSpan,
    call_origin: SourceOrigin,
) -> Checked<Expression> {
    let machine = lowerer.machine_id;
    let invalid = |detail| crate::reject(machine, call_origin, detail);
    let [builder, value] = arguments else {
        return Err(invalid(
            "Build exclusion requires the activation and one enum value",
        ));
    };
    if !call.machine_arguments.is_empty() {
        return Err(invalid("Build enum exclusion takes no static operands"));
    }
    let (vocabulary, symbol) = exclusion_encoder(&lowerer.context, operation)
        .ok_or_else(|| invalid("missing or ambiguous installed Build exclusion encoder"))?;
    let encoder = lowerer
        .context
        .machine_for_symbol(symbol)
        .ok_or_else(|| invalid("Build exclusion encoder was not prepared"))?;
    let builder_expression = lowerer.selection_receiver(*builder)?;
    let argument = lowerer.lower_expression(*value)?;
    let signature = lowerer
        .signatures
        .get(encoder)
        .ok_or_else(|| invalid("missing Build exclusion encoder signature"))?;
    if argument.result.is_none() || signature.parameters.as_ref() != argument.result.as_slice() {
        return Err(invalid("expected the installed Build exclusion enum"));
    }
    let code = Expression::new(
        ExpressionKind::Call {
            callee: CallTarget::Machine(encoder),
            required_contract: None,
            static_reach_binding: None,
            static_reach_arguments: std::sync::Arc::from([]),
            forwarded_binders: std::sync::Arc::from([]),
            proof_arguments: std::sync::Arc::from([]),
            arguments: std::sync::Arc::from([argument]),
            designated: None,
        },
        signature.result,
        call_origin,
    );
    let selecting_machine = lowerer
        .context
        .machine_decl(lowerer.source)
        .ok_or_else(|| invalid("missing Build exclusion author"))?
        .name
        .source_span();
    lower_simple_selection(
        lowerer,
        *builder,
        builder_expression,
        call_origin,
        LoweredBuildSelection::Exclusion {
            source_span: call_span,
            selecting_machine,
            vocabulary,
        },
        Selection::Exclude,
        Some(code),
    )
}

fn lower_enable_unsafe_selection(
    lowerer: &mut BodyLowerer<'_, '_>,
    _handle: ExpressionHandle,
    call: &TableCallExpression,
    arguments: &[ExpressionHandle],
    call_span: source_text::SourceSpan,
    call_origin: SourceOrigin,
) -> Checked<Expression> {
    let syntax = lowerer.context.syntax;
    let [builder] = arguments else {
        return Err(
            Unserved::Call("Build::enable_unsafe requires a builder argument")
                .at_machine(lowerer.machine_id),
        );
    };
    let service_path = extract_service_argument_path(syntax, call).ok_or_else(|| {
        Unserved::Call("Build::enable_unsafe requires a specific Unsafe service type argument")
            .at_machine(lowerer.machine_id)
    })?;
    let Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::UnsafeAtom(atom)) = call
        .machine_arguments
        .first()
        .and_then(|argument| {
            lowerer
                .context
                .resolved
                .static_argument_symbol(lowerer.context.dense_index, argument)
        })
        .and_then(|symbol| lowerer.context.resolved.intrinsic(symbol.raw()))
    else {
        return Err(crate::reject(
            lowerer.machine_id,
            call_origin,
            format!(
                "Build::enable_unsafe requires a specific Unsafe atom declared by core (`RawMemoryRead`, `RawMemoryWrite`, `BorrowMutabilityUpgrade`, or `ForeignCodeExecution`), not `{service_path}`"
            ),
        ));
    };
    let builder_expression = lowerer.selection_receiver(*builder)?;
    lower_simple_selection(
        lowerer,
        *builder,
        builder_expression,
        call_origin,
        LoweredBuildSelection::EnableUnsafe {
            source_span: call_span,
            atom,
        },
        Selection::EnableUnsafe,
        None,
    )
}

fn lower_simple_selection(
    lowerer: &mut BodyLowerer<'_, '_>,
    builder: ExpressionHandle,
    builder_expression: Expression,
    call_origin: SourceOrigin,
    selection: LoweredBuildSelection,
    action: Selection,
    argument: Option<Expression>,
) -> Checked<Expression> {
    let prepare_boundary =
        binding_boundary(&lowerer.context, Selection::Prepare).ok_or_else(|| {
            Unserved::Call("missing BuildBindingOperations::prepare boundary")
                .at_machine(lowerer.machine_id)
        })?;
    let commit_boundary = binding_boundary(&lowerer.context, action).ok_or_else(|| {
        Unserved::Call("missing Build selection commit boundary").at_machine(lowerer.machine_id)
    })?;
    let selection_index = u32::try_from(lowerer.context.build_selections.len()).map_err(|_| {
        Unserved::Call("too many lowered Build selections").at_machine(lowerer.machine_id)
    })?;
    lowerer
        .context
        .as_mut_or_defer(lowerer.machine_id)?
        .build_selections
        .push(selection);
    let designated = Some(DesignatedOperands {
        selecting: lowerer.machine_id,
        readiness: None,
        selection_index: Some(selection_index),
    });
    let prepare_sig_info = lowerer.context.boundaries.row(prepare_boundary).map(|row| {
        (
            row.signature.parameters.clone(),
            row.signature
                .borrowed
                .iter()
                .map(|item| (item.position, item.access))
                .collect::<Vec<_>>(),
        )
    });
    let adapted_builder =
        lowerer.adapt_call_argument(builder, builder_expression, 0, prepare_sig_info.as_ref())?;
    let ticket_type = lowerer
        .context
        .boundaries
        .rows
        .get(prepare_boundary)
        .and_then(|boundary| boundary.signature.result);
    let prepare_call = make_boundary_call(
        prepare_boundary,
        vec![adapted_builder],
        ticket_type,
        designated,
        call_origin,
    );
    Ok(make_boundary_call(
        commit_boundary,
        std::iter::once(prepare_call).chain(argument).collect(),
        None,
        designated,
        call_origin,
    ))
}

fn lower_targeted_selection(
    lowerer: &mut BodyLowerer<'_, '_>,
    handle: ExpressionHandle,
    call: &TableCallExpression,
    operation: BuildOperation,
    arguments: &[ExpressionHandle],
) -> Checked<Expression> {
    use semantic_vocabulary::{IntegerValue, ScalarType, source_selections::ProductTarget};
    let machine = lowerer.machine_id;
    let syntax = lowerer.context.syntax;
    let span = syntax.expressions.source_span(handle);
    let invalid = |detail| {
        let mut error = Unserved::Call(detail).at_machine(machine);
        error.source_span = Some(span);
        error
    };
    let origin = lowerer.origin_for_expression(handle);
    let operands = call
        .machine_arguments
        .iter()
        .map(|argument| declaration_operand(lowerer, argument))
        .collect::<Option<Vec<_>>>()
        .ok_or_else(|| invalid("Build selection needs closed declaration operands"))?;
    if !operation.product_operand_count_valid(operands.len()) {
        return Err(invalid("wrong number of Build declaration operands"));
    }
    if operation == BuildOperation::MathematicsExport {
        let [operand] = operands.as_slice() else {
            return Err(invalid(
                "Build::export_mathematics requires one mathematical declaration operand",
            ));
        };
        if operand.path.is_empty()
            || operand.application.is_some()
            || operand.const_unsigned.is_some()
        {
            return Err(invalid(
                "Build::export_mathematics operand must name one unapplied mathematical declaration",
            ));
        }
    }
    let [builder, options @ ..] = arguments else {
        return Err(invalid("Build selection requires a builder"));
    };
    let (target, rest) = if let [candidate, rest @ ..] = options
        && let Some(target) = extract_build_operand_path(syntax, *candidate)
            .and_then(|name| ProductTarget::from_canonical_name(&name))
    {
        (Some(target), rest)
    } else {
        (None, options)
    };
    let builder_value = if operation == BuildOperation::TestGroupRegistration {
        lowerer.lower_expression(*builder)?
    } else {
        lowerer.selection_receiver(*builder)?
    };
    let (selection, value, locator) = match (operation, target, rest) {
        (BuildOperation::TestGroupRegistration, None, []) => {
            (Selection::RegisterTestGroup, None, None)
        }
        (BuildOperation::ProviderReadiness, None, []) => (Selection::AwaitProvider, None, None),
        (
            BuildOperation::ProviderSelection
            | BuildOperation::ProviderExport
            | BuildOperation::RepresentationSelection
            | BuildOperation::ServiceExclusion
            | BuildOperation::ServiceAudit
            | BuildOperation::BoundaryAcceptance
            | BuildOperation::MathematicsExport
            | BuildOperation::WireCompatibilityRequest,
            None,
            [],
        ) => (Selection::Select, None, None),
        (BuildOperation::ProviderSelection | BuildOperation::ProviderExport, Some(_), []) => (
            Selection::SelectProvider,
            Some((
                TypeId::BOOL,
                Expression::new(
                    ExpressionKind::Boolean(false),
                    Some(ValueType::plain(ScalarType::UnsizedBoolean)),
                    origin,
                ),
            )),
            None,
        ),
        (BuildOperation::ProviderSelection, _, [option]) => {
            let carrier = lowerer
                .context
                .effective_expression_type(None, *option)
                .ok_or_else(|| invalid("missing provider selection type"))?;
            let row = lowerer
                .context
                .typed
                .type_pool
                .row(carrier)
                .ok_or_else(|| invalid("missing provider selection declaration"))?;
            use language_core::build_operations::BuildFacet;
            use symbol_resolved_trees::side_table::IntrinsicDeclaration;
            use typed_trees::side_table::TypeKind;
            let composition = row.kind == TypeKind::Data
                && lowerer.context.resolved.intrinsic(row.data_first)
                    == Some(IntrinsicDeclaration::CompositionMode);
            let group = target.is_some()
                && lowerer.context.reference_access(carrier)
                    == Some(language_core::ReferenceAccess::Mutable)
                && TypeId::new(row.data_first)
                    .and_then(|referent| lowerer.context.typed.type_pool.row(referent))
                    .is_some_and(|settings| {
                        settings.kind == TypeKind::Data
                            && lowerer.context.resolved.intrinsic(settings.data_first)
                                == Some(IntrinsicDeclaration::BuildFacet(
                                    BuildFacet::TestGroupSettings,
                                ))
                    });
            if !composition && !group {
                return Err(invalid(
                    "provider selection needs a Build composition mode or test group",
                ));
            }
            let selection = if target.is_some() {
                Selection::SelectProvider
            } else {
                Selection::SelectProviderOption
            };
            (
                selection,
                Some((carrier, lowerer.lower_expression(*option)?)),
                None,
            )
        }
        (BuildOperation::NativeBinding | BuildOperation::NativeExport, Some(_), [argument]) => {
            let carrier = lowerer
                .context
                .effective_expression_type(None, *argument)
                .ok_or_else(|| invalid("missing native locator type"))?;
            let locator =
                native_locator(&lowerer.context, operation, carrier).ok_or_else(|| {
                    invalid("native selection requires a matching closed bundled locator")
                })?;
            let selection = if operation == BuildOperation::NativeBinding {
                Selection::BindNative
            } else {
                Selection::ExportNative
            };
            (
                selection,
                Some((carrier, lowerer.lower_expression(*argument)?)),
                Some(locator),
            )
        }
        _ => return Err(invalid("invalid targeted Build selection arguments")),
    };
    let commit = match value.as_ref() {
        Some((carrier, _)) => specialized_protocol(lowerer, selection, *carrier),
        None => binding_boundary(&lowerer.context, selection),
    }
    .ok_or_else(|| invalid("missing Build binding boundary"))?;
    let preparation = if selection == Selection::RegisterTestGroup {
        Selection::PrepareTests
    } else {
        Selection::Prepare
    };
    let prepare = binding_boundary(&lowerer.context, preparation)
        .ok_or_else(|| invalid("missing Build binding preparation"))?;
    let readiness_service = if operation == BuildOperation::ProviderReadiness {
        let [subject, _] = &call.machine_arguments[..] else {
            return Err(invalid(
                "provider readiness requires a service and a backing",
            ));
        };
        let machine_id = lowerer.machine_id;
        let context = &mut lowerer.context;
        let symbol = context
            .resolved
            .static_argument_symbol(context.dense_index, subject)
            .ok_or_else(|| invalid("provider readiness requires a resolved service"))?;
        let item = context
            .item_for_symbol(symbol.raw())
            .ok_or_else(|| invalid("provider readiness lost its service declaration"))?;
        if !matches!(context.syntax.items.item(item), syntax_trees::item::Item::Trait(definition) if definition.is_boundary)
        {
            return Err(invalid("provider readiness requires a boundary trait"));
        }
        Some(
            context
                .intern_service_key(machine_id, super::context::ServiceKey::Declaration(symbol))?,
        )
    } else {
        None
    };
    let designated = Some(designated_selection(
        lowerer,
        operation,
        span,
        operands,
        readiness_service,
        locator,
    )?);
    let signature = &lowerer
        .context
        .boundaries
        .row(prepare)
        .ok_or_else(|| invalid("missing Build preparation boundary"))?
        .signature;
    let ticket_type = signature
        .result
        .ok_or_else(|| invalid("missing Build ticket type"))?;
    let parameters = (
        signature.parameters.clone(),
        signature
            .borrowed
            .iter()
            .map(|item| (item.position, item.access))
            .collect(),
    );
    let adapted = lowerer.adapt_call_argument(*builder, builder_value, 0, Some(&parameters))?;
    let ticket = make_boundary_call(
        prepare,
        vec![adapted],
        Some(ticket_type),
        designated,
        origin,
    );
    let mut inputs = vec![ticket];
    if let Some(target) = target {
        inputs.push(Expression::new(
            ExpressionKind::Integer(IntegerValue::Unsigned(target.code().into())),
            Some(ticket_type),
            origin,
        ));
    }
    let signature = &lowerer
        .context
        .boundaries
        .row(commit)
        .ok_or_else(|| invalid("missing Build selection signature"))?
        .signature;
    let result = signature.result;
    if let Some((_, value)) = value {
        let position = inputs.len();
        let value = if signature
            .borrowed
            .iter()
            .any(|item| item.position == position)
        {
            let [argument] = rest else {
                return Err(invalid("missing borrowed Build selection argument"));
            };
            let parameters = (
                signature.parameters.clone(),
                signature
                    .borrowed
                    .iter()
                    .map(|item| (item.position, item.access))
                    .collect(),
            );
            lowerer.adapt_call_argument(*argument, value, position, Some(&parameters))?
        } else {
            value
        };
        inputs.push(value);
    }
    let mut expression = make_boundary_call(commit, inputs, result, designated, origin);
    crate::lower::operational::retain(&mut expression, call.operational_acknowledgement, true);
    Ok(expression)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn require_wire_compatibility_maps_to_targeted_selection_protocol() {
        let operation = BuildCall::RequireWireCompatibility
            .selection()
            .expect("Build::require_wire_compatibility must map to a targeted BuildOperation");
        assert_eq!(operation, BuildOperation::WireCompatibilityRequest);
        // Spec requires 4 nominal operands (Edge, Lineage, Local, Peer) + at least 1 fact.
        assert!(!operation.product_operand_count_valid(0));
        assert!(!operation.product_operand_count_valid(4));
        assert!(operation.product_operand_count_valid(5));
        assert!(operation.product_operand_count_valid(9));
    }
}
