//! Designated `Build::*` operation lowering for Stage 05 additive side-table
//! lowering (`Build::bind`, `Build::select`, `Build::exclude`, etc.).
//!
//! Keeps designated Build operations isolated from ordinary runtime call
//! lowering in `bodies.rs`, validating arity, builder operands, and path
//! operands fail-closed before recording `SideTableRootBinding` and
//! `SideTableCallSite` entries.

use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{ExpressionHandle, ExpressionNode, TableCallExpression};
use terminal_check_tables::program::BuildRequestOperation;
use terminal_check_tables::{Checked, Construct};

use crate::body::{ArmGuard, Expression, ExpressionKind, Statement, Target};
use crate::{Unserved, refuse};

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

pub(super) fn is_designated_build_call(syntax: &SyntaxTrees, call: &TableCallExpression) -> bool {
    designated_statement_operation(syntax, call).is_some()
}

fn try_lower_build_facet_statement(
    lowerer: &mut BodyLowerer<'_, '_>,
    expr_handle: ExpressionHandle,
    call: &TableCallExpression,
    is_tail: bool,
    out: &mut Vec<Statement>,
) -> Checked<Option<bool>> {
    if !call.receiver.is_valid() || call.target_is_static {
        return Ok(None);
    }
    let syntax = lowerer.context.syntax;
    let method_name = call.target.as_str(syntax);
    let expected_facet = match method_name {
        "group" => "BuildTests",
        "write_line" => "BuildLog",
        "enable" | "emit_report" => "Optimizations",
        _ => return Ok(None),
    };
    let is_expected_facet = lowerer
        .context
        .effective_expression_type(None, call.receiver)
        .and_then(|mut ty| {
            let pool = &lowerer.context.typed.type_pool;
            while let Some(row) = pool.row(ty) {
                match row.kind {
                    typed_trees::side_table::TypeKind::Reference => {
                        ty = typed_trees::side_table::TypeId::new(row.data_first)?;
                    }
                    typed_trees::side_table::TypeKind::Data
                    | typed_trees::side_table::TypeKind::GenericInstance => {
                        return Some(row.data_first);
                    }
                    _ => return None,
                }
            }
            None
        })
        .is_some_and(|data_sym| {
            syntax.root_item_handles().iter().any(|&item_handle| {
                let syntax_trees::item::Item::Data(data) = syntax.root_item(item_handle) else {
                    return false;
                };
                data.name.as_str(syntax) == expected_facet
                    && lowerer
                        .context
                        .resolved
                        .item_symbol(lowerer.context.dense_index, item_handle)
                        .is_some_and(|sym| sym.raw() == data_sym)
            })
        });
    if !is_expected_facet {
        return Ok(None);
    }
    let _ = lowerer.lower_expression(call.receiver)?;
    let arguments: Vec<ExpressionHandle> = syntax
        .expressions
        .expression_handles(call.arguments)
        .to_vec();
    if expected_facet == "BuildTests"
        && (!arguments.is_empty() || !matches!(call.machine_arguments.len(), 1 | 2))
    {
        return Err(refuse(
            lowerer.machine_id,
            Construct::Machine,
            Unserved::Call(
                "BuildTests::group requires 1 or 2 type arguments and 0 value arguments",
            ),
        ));
    }
    for arg in arguments {
        let _ = lowerer.lower_expression(arg)?;
    }
    let call_span = syntax.expressions.source_span(expr_handle);
    let call_origin = lowerer.origin_for_expression(expr_handle);
    lowerer.collected_calls.push(SideTableCallSite {
        machine: lowerer.machine_id,
        path: format!("{expected_facet}::{method_name}"),
        span: call_span,
    });
    if is_tail {
        out.push(Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Unit,
            source: call_origin,
        });
    }
    Ok(Some(true))
}

fn designated_statement_operation<'a>(
    syntax: &'a SyntaxTrees,
    call: &'a TableCallExpression,
) -> Option<&'a str> {
    // Registration is executable even when its receipt is discarded. Keep
    // every argument reachable and lower the same call as a bound receipt.
    extract_build_operation_name(syntax, call).filter(|name| *name != "dependency")
}

fn extract_build_operation_name<'a>(
    syntax: &'a SyntaxTrees,
    call: &'a TableCallExpression,
) -> Option<&'a str> {
    if call.target_is_static && call.receiver.is_valid() {
        let receiver_leaf = match syntax.expressions.expression(call.receiver) {
            ExpressionNode::Name { members, .. } => syntax
                .expressions
                .identifier_path_members(*members)
                .last()
                .map(|ident| ident.as_str(syntax)),
            ExpressionNode::TypeExpression(type_ref) => {
                match syntax.type_references.type_reference(*type_ref) {
                    syntax_trees::types::TypeReferenceNode::Named(ident) => {
                        Some(ident.as_str(syntax))
                    }
                    syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } => {
                        Some(base_name.as_str(syntax))
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some(raw) = receiver_leaf {
            let leaf = raw.rsplit("::").next().unwrap_or(raw);
            if leaf == "Build" {
                return Some(call.target.as_str(syntax));
            }
        }
    }
    if call.callee.is_valid()
        && let ExpressionNode::Name { members, .. } = syntax.expressions.expression(call.callee)
    {
        let parts = syntax.expressions.identifier_path_members(*members);
        if parts.len() >= 2 {
            let head = parts[parts.len() - 2].as_str(syntax);
            let head_leaf = head.rsplit("::").next().unwrap_or(head);
            if head_leaf == "Build" {
                return Some(parts[parts.len() - 1].as_str(syntax));
            }
        }
    }
    None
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
        ExpressionNode::Member(member) => {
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
    expr_handle: ExpressionHandle,
    is_tail: bool,
    out: &mut Vec<Statement>,
) -> Checked<bool> {
    let syntax = lowerer.context.syntax;
    let ExpressionNode::Call(call) = syntax.expressions.expression(expr_handle) else {
        return Ok(false);
    };
    let Some(operation_name) = designated_statement_operation(syntax, call) else {
        if let Some(handled) =
            try_lower_build_facet_statement(lowerer, expr_handle, call, is_tail, out)?
        {
            return Ok(handled);
        }
        return Ok(false);
    };
    let operation_name = operation_name.to_owned();
    let call_span = syntax.expressions.source_span(expr_handle);
    let call_origin = lowerer.origin_for_expression(expr_handle);
    let arguments: Vec<ExpressionHandle> = syntax
        .expressions
        .expression_handles(call.arguments)
        .to_vec();

    match operation_name.as_str() {
        "bind" => {
            if arguments.len() != 3 {
                return Err(refuse(
                    lowerer.machine_id,
                    Construct::Machine,
                    Unserved::Call("Build::bind requires exactly 3 arguments"),
                ));
            }
            // Validate that the builder receiver resolves cleanly in the active scope.
            let _ = lowerer.lower_expression(arguments[0])?;
            let Some(slot_path) = extract_build_operand_path(lowerer.context.syntax, arguments[1])
            else {
                return Err(refuse(
                    lowerer.machine_id,
                    Construct::Machine,
                    Unserved::Call("Build::bind slot operand must name a target entry slot path"),
                ));
            };
            let Some(implementation_path) =
                extract_build_operand_path(lowerer.context.syntax, arguments[2])
            else {
                return Err(refuse(
                    lowerer.machine_id,
                    Construct::Machine,
                    Unserved::Call(
                        "Build::bind implementation operand must name a declaration path",
                    ),
                ));
            };
            lowerer.context.root_bindings.push(SideTableRootBinding {
                machine: lowerer.machine_id,
                slot_path,
                implementation_path,
                span: call_span,
            });
            lowerer.collected_calls.push(SideTableCallSite {
                machine: lowerer.machine_id,
                path: format!("Build::{operation_name}"),
                span: call_span,
            });
        }
        "service" => {
            let Some(&builder_arg) = arguments.first() else {
                return Err(refuse(
                    lowerer.machine_id,
                    Construct::Machine,
                    Unserved::Call("designated Build::* operation requires a builder argument"),
                ));
            };
            let _ = lowerer.lower_expression(builder_arg)?;
            lowerer.collected_calls.push(SideTableCallSite {
                machine: lowerer.machine_id,
                path: format!("Build::{operation_name}"),
                span: call_span,
            });
            if is_tail {
                let result_type = lowerer
                    .context
                    .effective_expression_type(None, expr_handle)
                    .map(|raw_ty| lowerer.context.lower_type(lowerer.machine_id, raw_ty, &[]))
                    .transpose()?
                    .flatten();
                let target = if result_type.is_some() {
                    Target::Value(Expression {
                        call_context: None,
                        kind: ExpressionKind::Record {
                            fields: Vec::new(),
                            erased: Vec::new(),
                            mutable_omission: None,
                            package_witnesses: Vec::new(),
                        },
                        result: result_type,
                        source: call_origin,
                    })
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
        "select"
        | "select_provider"
        | "select_representation"
        | "accept_boundary"
        | "exclude"
        | "exclude_service"
        | "exclude_crash"
        | "exclude_authority"
        | "enable_unsafe"
        | "bind_native"
        | "export_native"
        | "require_wire_compatibility"
        | "audit_service"
        | "describe_service"
        | "validate"
        | "complete_artifact"
        | "fail_artifact"
        | "require_artifact"
        | "application" => {
            let Some(&builder_arg) = arguments.first() else {
                return Err(refuse(
                    lowerer.machine_id,
                    Construct::Machine,
                    Unserved::Call("designated Build::* operation requires a builder argument"),
                ));
            };
            let _ = lowerer.lower_expression(builder_arg)?;
            lowerer.collected_calls.push(SideTableCallSite {
                machine: lowerer.machine_id,
                path: format!("Build::{operation_name}"),
                span: call_span,
            });
        }
        _ => {
            return Err(refuse(
                lowerer.machine_id,
                Construct::Machine,
                Unserved::Call("unsupported Build::* operation in side-table lowering"),
            ));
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
