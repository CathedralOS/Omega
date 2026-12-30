// Retains fail-closed issuance routes and AccessPolicy plans for public domains.
use super::declarations::{
    declaration_nominal_identity, declaration_nominal_identity_with_sources,
    nominal_identity_from_parts, selected_file_at, selected_owned_file_at, single_identifier_name,
    unavailable, unique_root_item_for_symbol,
};
use diagnostics::Diagnostic;
use language_core::ReferenceAccess;
use review_evidence::record::{
    PackageReviewDomainAccessCaller, PackageReviewDomainAccessCallerRule,
    PackageReviewDomainAccessExposure, PackageReviewDomainAccessPlan,
    PackageReviewDomainAccessRegion, PackageReviewDomainEstablishmentRoute as ReviewedIssuer,
    PackageReviewDomainExternalRead, PackageReviewDomainFieldObservation,
    PackageReviewDomainObservationDemand, PackageReviewNominalIdentity,
};
use semantic_vocabulary::SourceLocator;
use source_compiler::{
    compile_product::PackageDeclarations, representations::source_inputs::SourceMap,
};
use syntax_trees::{
    expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument},
    identifier::Identifier,
    item::{ConformanceMember, DomainDefinition, Item},
    statement::{StatementHandle, StatementNode, TransitionTargetNode},
    types::TypeReferenceNode,
};

const LAYOUT_MODULE: &[&str] = &["language", "core", "memory", "layout"];
const ACCESS_MODULE: &[&str] = &["language", "core", "memory", "access"];
const REFLECT_MODULE: &[&str] = &["language", "core", "types", "reflect"];

fn consumer_only_access_plan(
    policy: PackageReviewNominalIdentity,
    consumers: Vec<Vec<PackageReviewDomainAccessCaller>>,
    auto_cleanup: Option<PackageReviewDomainAccessCaller>,
) -> PackageReviewDomainAccessPlan {
    PackageReviewDomainAccessPlan {
        policy,
        readers: Vec::new(),
        writers: Vec::new(),
        consumers,
        auto_cleanup,
        observations: Vec::new(),
    }
}

fn resolve_counted_callable_routes(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    count_arg: &StaticMachineArgument,
    list_arg: &StaticMachineArgument,
    require_non_empty: bool,
    domain_err: &impl Fn() -> Vec<Diagnostic>,
) -> Result<Vec<ReviewedIssuer>, Vec<Diagnostic>> {
    let expected = count_arg
        .const_literal
        .as_ref()
        .and_then(|literal| literal.value_u64())
        .ok_or_else(domain_err)?;
    let list_expression = argument_value(declarations, list_arg).ok_or_else(domain_err)?;
    let ExpressionNode::ArrayLiteral(elements) = declarations
        .syntax
        .ast
        .expressions
        .expression(list_expression)
    else {
        return Err(domain_err());
    };
    let handles = declarations
        .syntax
        .ast
        .expressions
        .expression_handles(*elements);
    if (require_non_empty && expected == 0) || expected != handles.len() as u64 {
        return Err(domain_err());
    }
    let mut resolved = Vec::with_capacity(handles.len());
    for &handle in handles {
        resolved.push(resolve_callable_route(declarations, files, handle)?);
    }
    Ok(resolved)
}

fn find_unique_access_policy_plan_state<'a>(
    declarations: &'a PackageDeclarations,
    files: &SourceMap,
    alias: &Identifier,
) -> Option<(&'a Identifier, &'a syntax_trees::item::State)> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let policy_symbol = syntax
        .resolved
        .static_conformance_symbol(alias.source_span())?;
    let handle = declarations.unique_item_for_symbol(policy_symbol)?;
    let Item::Conformance(witness) = ast.root_item(handle) else {
        return None;
    };
    let policy_alias = witness.alias.as_ref()?;
    if !files.source_is_selected(policy_alias.source_span().source_id)
        || !library_member(
            declarations,
            files,
            std::slice::from_ref(&witness.trait_name),
            LAYOUT_MODULE,
            "AccessPolicy",
        )
    {
        return None;
    }
    let mut plan_machines = ast
        .items
        .conformance_members(witness.members)
        .iter()
        .filter_map(|member| match member {
            ConformanceMember::Machine(machine) if machine.name.as_str(ast) == "plan" => {
                Some(machine)
            }
            ConformanceMember::Machine(_)
            | ConformanceMember::TraitDefault { .. }
            | ConformanceMember::Synthesized(_)
            | ConformanceMember::Selection { .. } => None,
        });
    let plan_machine = plan_machines.next()?;
    if plan_machines.next().is_some() {
        return None;
    }
    let [state_handle] = ast.items.state_handles(plan_machine.states) else {
        return None;
    };
    Some((policy_alias, ast.items.state(*state_handle)))
}

pub(super) fn issuance_and_access(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    domain_path: &str,
    definition: &DomainDefinition,
) -> Result<
    (
        Option<Vec<ReviewedIssuer>>,
        Option<PackageReviewDomainAccessPlan>,
    ),
    Vec<Diagnostic>,
> {
    let Some(policy) = definition.access_policy.as_deref() else {
        return Ok((None, None));
    };
    let domain_err = || unavailable(format!("the public domain contract of {domain_path}"));
    if let Some(application) = policy.application.as_ref() {
        if application.member.is_valid() || !application.lifetime_arguments.is_empty() {
            return Err(domain_err());
        }
        let routes = match application.arguments.as_ref() {
            [route]
                if library_member(declarations, files, &policy.path, LAYOUT_MODULE, "IssuedBy") =>
            {
                let expr = argument_value(declarations, route).ok_or_else(domain_err)?;
                vec![resolve_callable_route(declarations, files, expr)?]
            }
            [count, list]
                if library_member(
                    declarations,
                    files,
                    &policy.path,
                    LAYOUT_MODULE,
                    "IssuedByAny",
                ) =>
            {
                resolve_counted_callable_routes(
                    declarations,
                    files,
                    count,
                    list,
                    true,
                    &domain_err,
                )?
            }
            [route]
                if library_member(
                    declarations,
                    files,
                    &policy.path,
                    LAYOUT_MODULE,
                    "ConsumedBy",
                ) =>
            {
                let expr = argument_value(declarations, route).ok_or_else(domain_err)?;
                let caller = PackageReviewDomainAccessCaller {
                    route: resolve_callable_route(declarations, files, expr)?,
                    application: None,
                };
                let policy_identity =
                    resolve_core_layout_policy(declarations, files, "ConsumedBy")?;
                return Ok((
                    None,
                    Some(consumer_only_access_plan(
                        policy_identity,
                        vec![vec![caller]],
                        None,
                    )),
                ));
            }
            [route]
                if library_member(
                    declarations,
                    files,
                    &policy.path,
                    LAYOUT_MODULE,
                    "DroppedBy",
                ) =>
            {
                let expr = argument_value(declarations, route).ok_or_else(domain_err)?;
                let caller = PackageReviewDomainAccessCaller {
                    route: resolve_callable_route(declarations, files, expr)?,
                    application: None,
                };
                let policy_identity = resolve_core_layout_policy(declarations, files, "DroppedBy")?;
                return Ok((
                    None,
                    Some(consumer_only_access_plan(
                        policy_identity,
                        vec![vec![caller.clone()]],
                        Some(caller),
                    )),
                ));
            }
            [count, list]
                if library_member(
                    declarations,
                    files,
                    &policy.path,
                    LAYOUT_MODULE,
                    "ConsumedByAny",
                ) =>
            {
                let mut callers: Vec<_> = resolve_counted_callable_routes(
                    declarations,
                    files,
                    count,
                    list,
                    false,
                    &domain_err,
                )?
                .into_iter()
                .map(|route| PackageReviewDomainAccessCaller {
                    route,
                    application: None,
                })
                .collect();
                callers.sort();
                callers.dedup();
                let policy_identity =
                    resolve_core_layout_policy(declarations, files, "ConsumedByAny")?;
                return Ok((
                    None,
                    Some(consumer_only_access_plan(
                        policy_identity,
                        vec![callers],
                        None,
                    )),
                ));
            }
            _ => return Err(domain_err()),
        };
        let mut routes = routes;
        routes.sort();
        routes.dedup();
        return Ok((Some(routes), None));
    }

    let [alias] = policy.path.as_ref() else {
        return Err(domain_err());
    };
    review_named_access_policy(declarations, files, domain_path, alias)
}

pub(super) fn data_auto_cleanup_symbol(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    policy: &StaticMachineArgument,
) -> Result<Option<u32>, Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    let unavailable_error = || unavailable("the resolved cleanup machine");
    let extract_callable = |expr: ExpressionHandle| -> Result<u32, Vec<Diagnostic>> {
        let Some([target]) = call_arguments(declarations, files, expr, REFLECT_MODULE, "callable")
        else {
            return Err(unavailable_error());
        };
        declarations
            .syntax
            .resolved
            .expression_symbol(&declarations.syntax.dense_index, *target)
            .map(|sym| sym.raw())
            .ok_or_else(unavailable_error)
    };
    if let Some(application) = policy.application.as_ref() {
        if application.member.is_valid() || !application.lifetime_arguments.is_empty() {
            return Err(unavailable_error());
        }
        return match application.arguments.as_ref() {
            [cleanup]
                if library_member(
                    declarations,
                    files,
                    &policy.path,
                    LAYOUT_MODULE,
                    "DroppedBy",
                ) =>
            {
                let expr = argument_value(declarations, cleanup).ok_or_else(unavailable_error)?;
                Ok(Some(extract_callable(expr)?))
            }
            [_] if library_member(declarations, files, &policy.path, LAYOUT_MODULE, "IssuedBy")
                || library_member(
                    declarations,
                    files,
                    &policy.path,
                    LAYOUT_MODULE,
                    "ConsumedBy",
                ) =>
            {
                Ok(None)
            }
            [_, _]
                if library_member(
                    declarations,
                    files,
                    &policy.path,
                    LAYOUT_MODULE,
                    "IssuedByAny",
                ) || library_member(
                    declarations,
                    files,
                    &policy.path,
                    LAYOUT_MODULE,
                    "ConsumedByAny",
                ) =>
            {
                Ok(None)
            }
            _ => Err(unavailable_error()),
        };
    }
    let [alias] = policy.path.as_ref() else {
        return Err(unavailable_error());
    };
    let (_policy_alias, plan_state) =
        find_unique_access_policy_plan_state(declarations, files, alias)
            .ok_or_else(unavailable_error)?;
    let statements = ast.items.statements(plan_state.statements);
    let mut found: Option<u32> = None;
    for &statement in statements {
        if let StatementNode::Call(call_stmt) = ast.statements.statement(statement)
            && let Some([_target, cleanup_expr]) = call_arguments(
                declarations,
                files,
                call_stmt.expression,
                ACCESS_MODULE,
                "auto_cleanup",
            )
        {
            if found.is_some() {
                return Err(unavailable_error());
            }
            found = Some(extract_callable(*cleanup_expr)?);
        }
    }
    Ok(found)
}

fn argument_value(
    declarations: &PackageDeclarations,
    argument: &StaticMachineArgument,
) -> Option<ExpressionHandle> {
    if !argument.type_reference.is_valid() {
        return None;
    }
    if let TypeReferenceNode::ConstExpression(value) = declarations
        .syntax
        .ast
        .type_references
        .type_reference(argument.type_reference)
    {
        Some(*value)
    } else {
        None
    }
}

pub(super) fn library_member(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    path: &[Identifier],
    module: &[&str],
    member: &str,
) -> bool {
    let ast = &declarations.syntax.ast;
    let (alias, selected) = match path {
        [alias, selected] => {
            let spelling = alias.as_str(ast);
            let qualifier = SourceLocator::alias_component(spelling).unwrap_or(spelling);
            (qualifier, selected.as_str(ast))
        }
        [qualified] => {
            let Some(locator) = qualified.locator(ast) else {
                return false;
            };
            if let Some(alias) = locator.alias {
                (alias, locator.declaration)
            } else if let Some(pair) = locator.direct_member() {
                pair
            } else {
                return false;
            }
        }
        _ => return false,
    };
    selected == member
        && ast.root_items().any(|item| {
            let Item::Use(import) = item else {
                return false;
            };
            if import.span.source_id != path[0].source_span().source_id
                || import.alias.as_str(ast) != alias
            {
                return false;
            }
            let expected = match import.root.as_ref() {
                Some(root) if root.as_str(ast) == "omega" => module,
                None if files
                    .get(import.span.source_id)
                    .is_some_and(|file| file.origin.is_toolchain()) =>
                {
                    let Some(relative) = module.strip_prefix(&["language", "core"]) else {
                        return false;
                    };
                    relative
                }
                _ => return false,
            };
            ast.items
                .identifier_path_members(import.components)
                .iter()
                .map(|part| part.as_str(ast))
                .eq(expected.iter().copied())
        })
}

fn resolve_core_layout_policy(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    policy_name: &str,
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    for &item_handle in declarations.named_conformance_items() {
        let Item::Conformance(witness) = ast.root_item(item_handle) else {
            continue;
        };
        let Some(alias) = witness.alias.as_ref() else {
            continue;
        };
        if alias.as_str(ast) != policy_name {
            continue;
        }
        let span = alias.source_span();
        if selected_file_at(files, span).is_some_and(|file| file.origin.is_toolchain()) {
            return nominal_for_span(files, span, policy_name);
        }
    }
    Err(unavailable(format!(
        "the core access policy declaration {policy_name}"
    )))
}

fn nominal_for_span(
    files: &SourceMap,
    span: source_text::SourceSpan,
    suffix: &str,
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    let file = selected_owned_file_at(files, span)
        .ok_or_else(|| unavailable("the domain policy declaration owner"))?;
    declaration_nominal_identity(files, file, suffix)
}

fn resolve_callable_route(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
) -> Result<ReviewedIssuer, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let incomplete = || unavailable("a checked domain issuance route");
    let ExpressionNode::Call(call) = ast.expressions.expression(handle) else {
        return Err(incomplete());
    };
    if call.receiver.is_valid()
        || !call.callee.is_valid()
        || !call.machine_arguments.is_empty()
        || !call.lifetime_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
    {
        return Err(incomplete());
    }
    let ExpressionNode::Name { members, .. } = ast.expressions.expression(call.callee) else {
        return Err(incomplete());
    };
    if !library_member(
        declarations,
        files,
        ast.expressions.identifier_path_members(*members),
        REFLECT_MODULE,
        "callable",
    ) {
        return Err(incomplete());
    }
    let [target] = ast.expressions.expression_handles(call.arguments) else {
        return Err(incomplete());
    };
    let ExpressionNode::Name {
        members: target_members,
        application: None,
    } = ast.expressions.expression(*target)
    else {
        return Err(incomplete());
    };
    if ast
        .expressions
        .identifier_path_members(*target_members)
        .is_empty()
    {
        return Err(incomplete());
    }
    // Resolve issuer routes solely from Stage 02's canonical side-table handles;
    // fail closed instead of re-deriving authored paths by string-matching AST roots.
    let symbol = syntax
        .resolved
        .expression_symbol(&syntax.dense_index, *target)
        .ok_or_else(incomplete)?;
    if let Some((trait_symbol, ordinal)) = syntax.resolved.trait_method(symbol) {
        let trait_handle = declarations
            .unique_item_for_symbol(trait_symbol)
            .ok_or_else(incomplete)?;
        let Item::Trait(trait_def) = ast.root_item(trait_handle) else {
            return Err(incomplete());
        };
        let &signature_handle = ast
            .items
            .state_signatures(trait_def.machines)
            .get(ordinal as usize)
            .ok_or_else(incomplete)?;
        let req = ast.items.state_signature(signature_handle);
        let owner = trait_def.name.as_str(ast);
        let member_name = req.name.as_str(ast);
        let trait_identity = nominal_for_span(files, trait_def.name.source_span(), owner)?;
        let requirement_identity = nominal_for_span(
            files,
            req.name.source_span(),
            &format!("{owner}::{member_name}"),
        )?;
        return Ok(if trait_def.is_boundary {
            ReviewedIssuer::BoundaryRequirement {
                trait_identity,
                requirement_identity,
            }
        } else {
            ReviewedIssuer::CheckedRequirement {
                trait_identity,
                requirement_identity,
            }
        });
    }
    if let Some(item_handle) = declarations.unique_item_for_symbol(symbol)
        && let Item::Machine(machine) = ast.root_item(item_handle)
    {
        let machine_identity =
            nominal_for_span(files, machine.name.source_span(), machine.name.as_str(ast))?;
        return Ok(ReviewedIssuer::ExactMachine { machine_identity });
    }
    Err(incomplete())
}

fn review_named_access_policy(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    domain_path: &str,
    alias: &Identifier,
) -> Result<
    (
        Option<Vec<ReviewedIssuer>>,
        Option<PackageReviewDomainAccessPlan>,
    ),
    Vec<Diagnostic>,
> {
    let ast = &declarations.syntax.ast;
    let domain_err = || unavailable(format!("the public domain contract of {domain_path}"));
    let alias_name = alias.as_str(ast);
    let (policy_alias, state) =
        find_unique_access_policy_plan_state(declarations, files, alias).ok_or_else(domain_err)?;
    let policy_identity = nominal_for_span(files, policy_alias.source_span(), alias_name)?;
    let [param_handle] = ast.items.state_parameters(state.parameters) else {
        return Err(domain_err());
    };
    let schema_parameter = ast.items.state_parameter(*param_handle).name.as_str(ast);
    let statements = ast.items.statements(state.statements);

    let mut readers: Vec<PackageReviewDomainAccessCallerRule> = Vec::new();
    let mut writers: Vec<PackageReviewDomainAccessCallerRule> = Vec::new();
    let mut consumers: Vec<Vec<PackageReviewDomainAccessCaller>> = Vec::new();
    let mut auto_cleanup: Option<PackageReviewDomainAccessCaller> = None;
    let mut observations: Vec<PackageReviewDomainFieldObservation> = Vec::new();

    let init_expression = match statements {
        [result] => result_expression(ast, *result).ok_or_else(domain_err)?,
        [binding, rules @ .., result] => {
            let StatementNode::LocalData(local_handle) = ast.statements.statement(*binding) else {
                return Err(domain_err());
            };
            let local = ast.statements.local_data(*local_handle);
            let plan_name = local.name.as_str(ast);
            let final_expression = result_expression(ast, *result).ok_or_else(domain_err)?;
            if !is_local_name(ast, final_expression, plan_name) {
                return Err(domain_err());
            }
            if !rules.is_empty() && !local.is_mutable {
                return Err(domain_err());
            }
            let parse_plan_member_name = |handle: ExpressionHandle, expected_member: &str| {
                let ExpressionNode::Member(member_handle) = ast.expressions.expression(handle)
                else {
                    return false;
                };
                let member = ast.expressions.member(*member_handle);
                member.qualifier.is_none()
                    && member.position.is_none()
                    && member.case_variant.is_none()
                    && member.member.as_str(ast) == expected_member
                    && is_local_name(ast, member.receiver, plan_name)
            };
            let parse_usize_literal = |handle: ExpressionHandle| {
                let ExpressionNode::Integer(literal) = ast.expressions.expression(handle) else {
                    return None;
                };
                literal
                    .value_bignum()
                    .and_then(|value| value.to_string().parse::<usize>().ok())
            };
            let mut explicit_field_count: Option<usize> = None;
            for &statement in rules {
                if let StatementNode::Assignment(assign) = ast.statements.statement(statement) {
                    if let ExpressionNode::Indexed(indexed) =
                        ast.expressions.expression(assign.target)
                    {
                        if !parse_plan_member_name(indexed.collection, "fields") {
                            return Err(domain_err());
                        }
                        let index = parse_usize_literal(indexed.index).ok_or_else(domain_err)?;
                        if index != observations.len() {
                            return Err(domain_err());
                        }
                        let (case_name, field_name, demand) =
                            parse_access_field_entry(declarations, files, assign.value)
                                .ok_or_else(domain_err)?;
                        observations.push(PackageReviewDomainFieldObservation {
                            case_name,
                            field_name,
                            demand,
                        });
                        continue;
                    }
                    if parse_plan_member_name(assign.target, "field_count") {
                        explicit_field_count =
                            Some(parse_usize_literal(assign.value).ok_or_else(domain_err)?);
                        continue;
                    }
                    return Err(domain_err());
                }
                let StatementNode::Call(call_stmt) = ast.statements.statement(statement) else {
                    return Err(domain_err());
                };
                let require_plan_borrow = |target: ExpressionHandle| {
                    if !is_borrow_local(ast, target, ReferenceAccess::Mutable, plan_name) {
                        return Err(domain_err());
                    }
                    Ok(())
                };
                if let Some(args) = call_arguments(
                    declarations,
                    files,
                    call_stmt.expression,
                    ACCESS_MODULE,
                    "observe",
                ) {
                    let [target, key, access_expr] = args else {
                        return Err(domain_err());
                    };
                    require_plan_borrow(*target)?;
                    let (case_name, field_name) =
                        reflect_field(declarations, files, *key).ok_or_else(domain_err)?;
                    let demand = parse_field_access(declarations, files, *access_expr)
                        .ok_or_else(domain_err)?;
                    observations.push(PackageReviewDomainFieldObservation {
                        case_name,
                        field_name,
                        demand,
                    });
                } else if let Some((is_writer, args)) = call_arguments(
                    declarations,
                    files,
                    call_stmt.expression,
                    ACCESS_MODULE,
                    "allow_readers",
                )
                .map(|args| (false, args))
                .or_else(|| {
                    call_arguments(
                        declarations,
                        files,
                        call_stmt.expression,
                        ACCESS_MODULE,
                        "allow_writers",
                    )
                    .map(|args| (true, args))
                }) {
                    let [target, region_expr, callers_expr] = args else {
                        return Err(domain_err());
                    };
                    require_plan_borrow(*target)?;
                    let region = parse_region(declarations, files, *region_expr, schema_parameter)
                        .ok_or_else(domain_err)?;
                    let callers = parse_callers(declarations, files, *callers_expr)?;
                    let rule = PackageReviewDomainAccessCallerRule { region, callers };
                    if is_writer {
                        writers.push(rule);
                    } else {
                        readers.push(rule);
                    }
                } else if let Some(args) = call_arguments(
                    declarations,
                    files,
                    call_stmt.expression,
                    ACCESS_MODULE,
                    "allow_consumers",
                ) {
                    let [target, callers_expr] = args else {
                        return Err(domain_err());
                    };
                    require_plan_borrow(*target)?;
                    consumers.push(parse_callers(declarations, files, *callers_expr)?);
                } else if let Some(args) = call_arguments(
                    declarations,
                    files,
                    call_stmt.expression,
                    ACCESS_MODULE,
                    "auto_cleanup",
                ) {
                    let [target, cleanup_expr] = args else {
                        return Err(domain_err());
                    };
                    require_plan_borrow(*target)?;
                    if auto_cleanup.is_some() {
                        return Err(domain_err());
                    }
                    let route = resolve_callable_route(declarations, files, *cleanup_expr)?;
                    auto_cleanup = Some(PackageReviewDomainAccessCaller {
                        route,
                        application: None,
                    });
                } else {
                    return Err(domain_err());
                }
            }
            if let Some(count) = explicit_field_count
                && count != observations.len()
            {
                return Err(domain_err());
            }
            local.initial_value
        }
        _ => return Err(domain_err()),
    };

    let Some([schema_arg, issuance_arg]) = call_arguments(
        declarations,
        files,
        init_expression,
        ACCESS_MODULE,
        "new_plan",
    ) else {
        return Err(domain_err());
    };
    if !is_borrow_local(ast, *schema_arg, ReferenceAccess::Shared, schema_parameter) {
        return Err(domain_err());
    }
    let issuance = parse_issuance(declarations, files, *issuance_arg)?;

    readers.sort();
    readers.dedup();
    writers.sort();
    writers.dedup();
    consumers.sort();
    consumers.dedup();
    if let Some(cleanup) = &auto_cleanup
        && (consumers.is_empty() || !consumers.iter().all(|row| row.contains(cleanup)))
    {
        return Err(domain_err());
    }
    observations.sort();
    observations.dedup();

    let access_plan = (!readers.is_empty()
        || !writers.is_empty()
        || !consumers.is_empty()
        || auto_cleanup.is_some()
        || !observations.is_empty())
    .then_some(PackageReviewDomainAccessPlan {
        policy: policy_identity,
        readers,
        writers,
        consumers,
        auto_cleanup,
        observations,
    });
    Ok((issuance, access_plan))
}

fn result_expression(
    ast: &syntax_trees::SyntaxTrees,
    statement: StatementHandle,
) -> Option<ExpressionHandle> {
    match ast.statements.statement(statement) {
        StatementNode::Expression(expr) => Some(*expr),
        StatementNode::Call(call) => Some(call.expression),
        StatementNode::Transition(transition_handle) => {
            let transition = ast.statements.transition(*transition_handle);
            match ast.statements.transition_target(transition.target) {
                TransitionTargetNode::Value(value) => Some(*value),
                TransitionTargetNode::Named(_) | TransitionTargetNode::Terminal => None,
            }
        }
        StatementNode::Assembly(_)
        | StatementNode::RootBinding(_)
        | StatementNode::AssemblyFact(_)
        | StatementNode::Assignment(_)
        | StatementNode::ProofOutputBindingStatement(_)
        | StatementNode::LocalData(_)
        | StatementNode::Dispatch(_)
        | StatementNode::AuthoredAssembly(_) => None,
    }
}

fn is_local_name(
    ast: &syntax_trees::SyntaxTrees,
    handle: ExpressionHandle,
    expected: &str,
) -> bool {
    single_identifier_name(ast, handle) == Some(expected)
}

fn is_borrow_local(
    ast: &syntax_trees::SyntaxTrees,
    handle: ExpressionHandle,
    access: ReferenceAccess,
    expected: &str,
) -> bool {
    matches!(
        ast.expressions.expression(handle),
        ExpressionNode::Borrow(borrow) if borrow.access == access && is_local_name(ast, borrow.target, expected)
    )
}

fn call_arguments<'a>(
    declarations: &'a PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
    module: &[&str],
    member: &str,
) -> Option<&'a [ExpressionHandle]> {
    let ast = &declarations.syntax.ast;
    let ExpressionNode::Call(call) = ast.expressions.expression(handle) else {
        return None;
    };
    if call.receiver.is_valid()
        || !call.callee.is_valid()
        || !call.lifetime_arguments.is_empty()
        || !call.machine_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
    {
        return None;
    }
    let ExpressionNode::Name { members, .. } = ast.expressions.expression(call.callee) else {
        return None;
    };
    library_member(
        declarations,
        files,
        ast.expressions.identifier_path_members(*members),
        module,
        member,
    )
    .then(|| ast.expressions.expression_handles(call.arguments))
}

fn parse_issuance(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
) -> Result<Option<Vec<ReviewedIssuer>>, Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    let incomplete = || unavailable("domain issuance authority");
    if let ExpressionNode::Name {
        members,
        application: None,
    } = ast.expressions.expression(handle)
        && is_layout_variant(
            declarations,
            files,
            ast.expressions.identifier_path_members(*members),
            "Issuance",
            "Unrestricted",
        )
    {
        return Ok(None);
    }
    if let ExpressionNode::StructLiteral(ctor_handle) = ast.expressions.expression(handle) {
        let ctor = ast.expressions.struct_literal(*ctor_handle);
        if !ctor.zero_omitted_fields
            && is_layout_variant(
                declarations,
                files,
                std::slice::from_ref(&ctor.constructor_name),
                "Issuance",
                "Only",
            )
        {
            let [field] = ast.expressions.struct_fields(ctor.fields) else {
                return Err(incomplete());
            };
            if field.name.as_str(ast) != "routes" {
                return Err(incomplete());
            }
            let ExpressionNode::ArrayLiteral(elements) = ast.expressions.expression(field.value)
            else {
                return Err(incomplete());
            };
            let handles = ast.expressions.expression_handles(*elements);
            let mut routes = Vec::with_capacity(handles.len());
            for &route in handles {
                routes.push(resolve_callable_route(declarations, files, route)?);
            }
            routes.sort();
            routes.dedup();
            return Ok(Some(routes));
        }
    }
    Err(incomplete())
}

fn is_layout_variant(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    path: &[Identifier],
    owner: &str,
    variant: &str,
) -> bool {
    let ast = &declarations.syntax.ast;
    if let Some((last, base)) = path.split_last()
        && !base.is_empty()
        && last.as_str(ast) == variant
        && library_member(declarations, files, base, LAYOUT_MODULE, owner)
    {
        return true;
    }
    let expected = format!("{owner}::{variant}");
    library_member(declarations, files, path, LAYOUT_MODULE, &expected)
}

fn reflect_field(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
) -> Option<(Option<String>, String)> {
    let ast = &declarations.syntax.ast;
    let [arg] = call_arguments(declarations, files, handle, REFLECT_MODULE, "field")? else {
        return None;
    };
    let ExpressionNode::Name {
        members,
        application: None,
    } = ast.expressions.expression(*arg)
    else {
        return None;
    };
    let path = ast.expressions.identifier_path_members(*members);
    match path {
        [_, field] => Some((None, field.as_str(ast).to_owned())),
        [_, case_name, field] => Some((
            Some(case_name.as_str(ast).to_owned()),
            field.as_str(ast).to_owned(),
        )),
        [single] => {
            let text = single.as_str(ast);
            let parts: Vec<&str> = text.split("::").collect();
            match parts.as_slice() {
                [_, field] => Some((None, (*field).to_owned())),
                [_, case_name, field] => Some((Some((*case_name).to_owned()), (*field).to_owned())),
                _ => None,
            }
        }
        _ => None,
    }
}

fn parse_region(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
    schema_parameter: &str,
) -> Option<PackageReviewDomainAccessRegion> {
    let ast = &declarations.syntax.ast;
    if is_local_name(ast, handle, schema_parameter) {
        return Some(PackageReviewDomainAccessRegion::Subject);
    }
    if let ExpressionNode::StructLiteral(ctor_handle) = ast.expressions.expression(handle) {
        let ctor = ast.expressions.struct_literal(*ctor_handle);
        if !ctor.zero_omitted_fields
            && is_layout_variant(
                declarations,
                files,
                std::slice::from_ref(&ctor.constructor_name),
                "AccessRegion",
                "Subject",
            )
            && let [field] = ast.expressions.struct_fields(ctor.fields)
            && field.name.as_str(ast) == "schema"
            && is_local_name(ast, field.value, schema_parameter)
        {
            return Some(PackageReviewDomainAccessRegion::Subject);
        }
    }
    let (case_name, field_name) = reflect_field(declarations, files, handle)?;
    Some(PackageReviewDomainAccessRegion::Field {
        case_name,
        field_name,
    })
}

fn parse_callers(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
) -> Result<Vec<PackageReviewDomainAccessCaller>, Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    let ExpressionNode::ArrayLiteral(elements) = ast.expressions.expression(handle) else {
        return Err(unavailable("an access caller rule's resolved target"));
    };
    let handles = ast.expressions.expression_handles(*elements);
    let mut callers = Vec::with_capacity(handles.len());
    for &caller in handles {
        let route = resolve_callable_route(declarations, files, caller)?;
        callers.push(PackageReviewDomainAccessCaller {
            route,
            application: None,
        });
    }
    callers.sort();
    callers.dedup();
    Ok(callers)
}

fn bool_literal(ast: &syntax_trees::SyntaxTrees, handle: ExpressionHandle) -> Option<bool> {
    if let ExpressionNode::Boolean(value) = ast.expressions.expression(handle) {
        Some(*value)
    } else {
        None
    }
}

fn parse_exposure(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
) -> Option<PackageReviewDomainAccessExposure> {
    let ast = &declarations.syntax.ast;
    let ExpressionNode::Name {
        members,
        application: None,
    } = ast.expressions.expression(handle)
    else {
        return None;
    };
    let path = ast.expressions.identifier_path_members(*members);
    if is_layout_variant(declarations, files, path, "Exposure", "Exported") {
        Some(PackageReviewDomainAccessExposure::Exported)
    } else if is_layout_variant(declarations, files, path, "Exposure", "BindingPrivate") {
        Some(PackageReviewDomainAccessExposure::BindingPrivate)
    } else {
        None
    }
}

fn parse_external_read(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
) -> Option<PackageReviewDomainExternalRead> {
    let ast = &declarations.syntax.ast;
    let ExpressionNode::Name {
        members,
        application: None,
    } = ast.expressions.expression(handle)
    else {
        return None;
    };
    let path = ast.expressions.identifier_path_members(*members);
    if is_layout_variant(declarations, files, path, "ExternalRead", "None") {
        Some(PackageReviewDomainExternalRead::None)
    } else if is_layout_variant(declarations, files, path, "ExternalRead", "Read") {
        Some(PackageReviewDomainExternalRead::Read)
    } else if is_layout_variant(declarations, files, path, "ExternalRead", "Take") {
        Some(PackageReviewDomainExternalRead::Take)
    } else {
        None
    }
}

fn field_by_name(
    ast: &syntax_trees::SyntaxTrees,
    fields: &[syntax_trees::expression::TableStructLiteralField],
    name: &str,
) -> Option<ExpressionHandle> {
    let mut found = fields
        .iter()
        .filter_map(|field| (field.name.as_str(ast) == name).then_some(field.value));
    let first = found.next()?;
    if found.next().is_some() {
        return None;
    }
    Some(first)
}

fn parse_field_access(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
) -> Option<Option<PackageReviewDomainObservationDemand>> {
    let ast = &declarations.syntax.ast;
    if let ExpressionNode::Name {
        members,
        application: None,
    } = ast.expressions.expression(handle)
        && is_layout_variant(
            declarations,
            files,
            ast.expressions.identifier_path_members(*members),
            "FieldAccess",
            "Inaccessible",
        )
    {
        return Some(None);
    }
    let ExpressionNode::StructLiteral(ctor_handle) = ast.expressions.expression(handle) else {
        return None;
    };
    let ctor = ast.expressions.struct_literal(*ctor_handle);
    if ctor.zero_omitted_fields {
        return None;
    }
    let path = std::slice::from_ref(&ctor.constructor_name);
    let fields = ast.expressions.struct_fields(ctor.fields);
    if is_layout_variant(declarations, files, path, "FieldAccess", "Stable") {
        if fields.len() != 5 {
            return None;
        }
        Some(Some(PackageReviewDomainObservationDemand::Stable {
            read: bool_literal(ast, field_by_name(ast, fields, "read")?)?,
            take: bool_literal(ast, field_by_name(ast, fields, "take")?)?,
            write: bool_literal(ast, field_by_name(ast, fields, "write")?)?,
            swap: bool_literal(ast, field_by_name(ast, fields, "swap")?)?,
            exposure: parse_exposure(declarations, files, field_by_name(ast, fields, "exposure")?)?,
        }))
    } else if is_layout_variant(declarations, files, path, "FieldAccess", "External") {
        if fields.len() != 3 {
            return None;
        }
        Some(Some(PackageReviewDomainObservationDemand::External {
            read: parse_external_read(declarations, files, field_by_name(ast, fields, "read")?)?,
            write: bool_literal(ast, field_by_name(ast, fields, "write")?)?,
            exposure: parse_exposure(declarations, files, field_by_name(ast, fields, "exposure")?)?,
        }))
    } else if is_layout_variant(declarations, files, path, "FieldAccess", "Atomic") {
        if fields.len() != 13 {
            return None;
        }
        Some(Some(PackageReviewDomainObservationDemand::Atomic {
            load: bool_literal(ast, field_by_name(ast, fields, "load")?)?,
            store: bool_literal(ast, field_by_name(ast, fields, "store")?)?,
            fetch_add: bool_literal(ast, field_by_name(ast, fields, "fetch_add")?)?,
            fetch_sub: bool_literal(ast, field_by_name(ast, fields, "fetch_sub")?)?,
            fetch_xor: bool_literal(ast, field_by_name(ast, fields, "fetch_xor")?)?,
            fetch_or: bool_literal(ast, field_by_name(ast, fields, "fetch_or")?)?,
            fetch_and: bool_literal(ast, field_by_name(ast, fields, "fetch_and")?)?,
            swap: bool_literal(ast, field_by_name(ast, fields, "swap")?)?,
            compare_exchange: bool_literal(ast, field_by_name(ast, fields, "compare_exchange")?)?,
            compare_exchange_once: bool_literal(
                ast,
                field_by_name(ast, fields, "compare_exchange_once")?,
            )?,
            try_exchange: bool_literal(ast, field_by_name(ast, fields, "try_exchange")?)?,
            try_exchange_once: bool_literal(ast, field_by_name(ast, fields, "try_exchange_once")?)?,
            exposure: parse_exposure(declarations, files, field_by_name(ast, fields, "exposure")?)?,
        }))
    } else {
        None
    }
}

fn parse_access_field_entry(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
) -> Option<(
    Option<String>,
    String,
    Option<PackageReviewDomainObservationDemand>,
)> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let parse_record = |record_handle: ExpressionHandle,
                        param_binding: Option<(&str, ExpressionHandle)>| {
        let ExpressionNode::StructLiteral(ctor_handle) = ast.expressions.expression(record_handle)
        else {
            return None;
        };
        let ctor = ast.expressions.struct_literal(*ctor_handle);
        if ctor.zero_omitted_fields {
            return None;
        }
        let fields = ast.expressions.struct_fields(ctor.fields);
        if fields.len() != 2 {
            return None;
        }
        let field_val = field_by_name(ast, fields, "field")?;
        let access_val = field_by_name(ast, fields, "access")?;
        let resolved_field_val = match param_binding {
            Some((param_name, arg)) if is_local_name(ast, field_val, param_name) => arg,
            _ => field_val,
        };
        let (case_name, field_name) = reflect_field(declarations, files, resolved_field_val)?;
        let demand = parse_field_access(declarations, files, access_val)?;
        Some((case_name, field_name, demand))
    };

    if let Some(entry) = parse_record(handle, None) {
        return Some(entry);
    }
    let ExpressionNode::Call(call) = ast.expressions.expression(handle) else {
        return None;
    };
    if call.receiver.is_valid()
        || !call.lifetime_arguments.is_empty()
        || !call.machine_arguments.is_empty()
        || !call.evidence_arguments.is_empty()
    {
        return None;
    }
    let [arg] = ast.expressions.expression_handles(call.arguments) else {
        return None;
    };
    let symbol = syntax
        .resolved
        .expression_symbol(&syntax.dense_index, handle)
        .or_else(|| {
            syntax
                .resolved
                .expression_symbol(&syntax.dense_index, call.callee)
        })?;
    let owner = unique_root_item_for_symbol(declarations, symbol.raw())?;
    let Item::Machine(helper) = ast.root_item(owner) else {
        return None;
    };
    let [state_handle] = ast.items.state_handles(helper.states) else {
        return None;
    };
    let state = ast.items.state(*state_handle);
    let [param_handle] = ast.items.state_parameters(state.parameters) else {
        return None;
    };
    let param_name = ast.items.state_parameter(*param_handle).name.as_str(ast);
    let [stmt] = ast.items.statements(state.statements) else {
        return None;
    };
    let body_expression = result_expression(ast, *stmt)?;
    parse_record(body_expression, Some((param_name, *arg)))
}

pub(super) fn populate_domain_uses(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    package: semantic_vocabulary::PackageKeyIdentity,
    domains: &mut [review_evidence::record::PackagePolicyDomainShape],
    callables: &[review_evidence::record::PackagePolicyCallable],
) -> Result<(), Vec<Diagnostic>> {
    use review_evidence::record::{
        PackagePolicyCallable, PackagePolicyCallableRole, PackageReviewDomainUse,
        PackageReviewDomainUsePosition, PackageReviewNominalIdentity,
    };
    use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
    use syntax_trees::item::{CapabilityContract, DataMember, Item, ItemHandle, ProofFact};
    use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

    if domains.is_empty() {
        return Ok(());
    }
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;

    let mut domain_index: Vec<(u32, usize)> = Vec::new();
    let mut domain_handles: Vec<(u32, ItemHandle)> = Vec::new();
    let mut alias_expansions: Vec<(u32, TypeReferenceHandle)> = Vec::new();
    for &handle in ast.root_item_handles() {
        let Some(symbol) = syntax.resolved.item_symbol(&syntax.dense_index, handle) else {
            continue;
        };
        let raw = symbol.raw();
        match ast.root_item(handle) {
            Item::Domain(definition) => {
                domain_handles.push((raw, handle));
                if !definition.is_public {
                    continue;
                }
                let Some(file) = selected_file_at(files, definition.name.source_span())
                    .filter(|file| file.package_identity == Some(package))
                else {
                    continue;
                };
                let Ok(path) = super::declaration_review::declarations::domain_path(
                    declarations,
                    files,
                    file,
                    definition,
                ) else {
                    continue;
                };
                let identity = nominal_identity_from_parts(file, &path, exact_toolchain_sources)?;
                if let Ok(index) = domains.binary_search_by(|row| row.identity.cmp(&identity)) {
                    domain_index.push((raw, index));
                }
            }
            Item::TypeAlias(alias) => {
                alias_expansions.push((raw, alias.expansion));
            }
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_) => {}
        }
    }
    if domain_index.is_empty() {
        return Ok(());
    }
    domain_index.sort_unstable_by_key(|&(symbol, _)| symbol);
    domain_handles.sort_unstable_by_key(|&(symbol, _)| symbol);
    alias_expansions.sort_unstable_by_key(|&(symbol, _)| symbol);

    let lookup_domain = |symbol: u32| -> Option<usize> {
        build_consent::sorted_slice::lookup_sorted_by_key(&domain_index, &symbol, |&(entry, _)| {
            entry
        })
        .map(|position| domain_index[position].1)
    };
    let lookup_domain_handle = |symbol: u32| -> Option<ItemHandle> {
        build_consent::sorted_slice::lookup_sorted_by_key(
            &domain_handles,
            &symbol,
            |&(entry, _)| entry,
        )
        .map(|position| domain_handles[position].1)
    };
    let lookup_alias = |symbol: u32| -> Option<TypeReferenceHandle> {
        build_consent::sorted_slice::lookup_sorted_by_key(
            &alias_expansions,
            &symbol,
            |&(entry, _)| entry,
        )
        .map(|position| alias_expansions[position].1)
    };

    let expand_domain_symbol = |initial: u32, found: &mut Vec<u32>| {
        let mut pending = vec![initial];
        let mut seen = Vec::new();
        while let Some(symbol) = pending.pop() {
            if seen.contains(&symbol) {
                continue;
            }
            seen.push(symbol);
            if let Some(handle) = lookup_domain_handle(symbol)
                && let Item::Domain(definition) = ast.root_item(handle)
                && let Some(alias_def) = &definition.alias
                && let Some(owner_file) = files.file_at(definition.name.source_span())
            {
                for constituent in &alias_def.constituents {
                    let parts = ast.items.identifier_path_members(*constituent);
                    let Some(leaf) = parts.last() else {
                        continue;
                    };
                    let leaf_name = leaf.as_str(ast);
                    let full_path = parts
                        .iter()
                        .map(|part| part.as_str(ast))
                        .collect::<Vec<_>>()
                        .join("::");
                    for &candidate in declarations.domain_items() {
                        let Item::Domain(other) = ast.root_item(candidate) else {
                            continue;
                        };
                        let other_name = other.name.as_str(ast);
                        if (other_name == full_path || other_name == leaf_name)
                            && files
                                .file_at(other.name.source_span())
                                .is_some_and(|file| file.source_id == owner_file.source_id)
                            && let Some(other_sym) =
                                syntax.resolved.item_symbol(&syntax.dense_index, candidate)
                        {
                            pending.push(other_sym.raw());
                        }
                    }
                }
            } else {
                found.push(symbol);
            }
        }
    };

    let collect_type_domains = |root_reference: TypeReferenceHandle, found: &mut Vec<u32>| {
        let mut stack = vec![root_reference];
        let mut seen_aliases: Vec<u32> = Vec::new();
        while let Some(reference) = stack.pop() {
            if !reference.is_valid() {
                continue;
            }
            match ast.type_references.type_reference(reference) {
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => {
                    let count = ast.type_references.constraints(*constraints).len();
                    for ordinal in 0..count {
                        if let Some(symbol) = syntax.resolved.constraint_domain(
                            &syntax.dense_index,
                            reference,
                            ordinal,
                        ) {
                            expand_domain_symbol(symbol.raw(), found);
                        }
                    }
                    stack.push(*base_type);
                }
                TypeReferenceNode::Named(_) => {
                    if let Some(symbol) =
                        syntax.resolved.type_symbol(&syntax.dense_index, reference)
                        && let Some(expansion) = lookup_alias(symbol.raw())
                        && !seen_aliases.contains(&symbol.raw())
                    {
                        seen_aliases.push(symbol.raw());
                        stack.push(expansion);
                    }
                }
                TypeReferenceNode::Generic { arguments, .. } => {
                    if let Some(symbol) =
                        syntax.resolved.type_symbol(&syntax.dense_index, reference)
                        && let Some(expansion) = lookup_alias(symbol.raw())
                        && !seen_aliases.contains(&symbol.raw())
                    {
                        seen_aliases.push(symbol.raw());
                        stack.push(expansion);
                    }
                    for &arg in ast.type_references.type_reference_handles(*arguments) {
                        stack.push(arg);
                    }
                }
                TypeReferenceNode::Reference { referee, .. } => {
                    stack.push(*referee);
                }
                TypeReferenceNode::Slice { element_type }
                | TypeReferenceNode::FixedArray { element_type, .. } => {
                    stack.push(*element_type);
                }
                TypeReferenceNode::Callable { signature } => {
                    let state_signature = ast.items.state_signature(*signature);
                    for &param_handle in ast.items.state_parameters(state_signature.parameters) {
                        stack.push(ast.items.state_parameter(param_handle).type_reference);
                    }
                    stack.push(state_signature.return_type);
                }
                TypeReferenceNode::Unit
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_) => {}
            }
        }
    };

    let collect_expr_domains = |root_expr: ExpressionHandle, found: &mut Vec<u32>| {
        let mut stack = vec![root_expr];
        while let Some(handle) = stack.pop() {
            if !handle.is_valid() {
                continue;
            }
            match ast.expressions.expression(handle) {
                ExpressionNode::Membership(membership_handle) => {
                    let membership = ast.expressions.membership(*membership_handle);
                    let members = ast.expressions.identifier_path_members(membership.domain);
                    if let Some(leaf) = members.last() {
                        let span = leaf.source_span();
                        for &(position, symbol) in &syntax.resolved.proof_memberships {
                            if position == span {
                                expand_domain_symbol(symbol.raw(), found);
                            }
                        }
                    }
                    if let Some(symbol) = syntax
                        .resolved
                        .expression_symbol(&syntax.dense_index, handle)
                    {
                        expand_domain_symbol(symbol.raw(), found);
                    }
                    stack.push(membership.value);
                }
                ExpressionNode::Binary(binary) => {
                    stack.push(binary.left);
                    stack.push(binary.right);
                }
                ExpressionNode::Unary(unary) => {
                    stack.push(unary.operand);
                }
                ExpressionNode::Call(call) => {
                    stack.push(call.callee);
                    for &arg in ast.expressions.expression_handles(call.arguments) {
                        stack.push(arg);
                    }
                }
                ExpressionNode::Member(member_handle) => {
                    stack.push(ast.expressions.member(*member_handle).receiver);
                }
                ExpressionNode::Indexed(indexed) => {
                    stack.push(indexed.collection);
                    stack.push(indexed.index);
                }
                ExpressionNode::Borrow(borrow) => {
                    stack.push(borrow.target);
                }
                ExpressionNode::Cast(cast_handle) => {
                    let cast = ast.expressions.cast(*cast_handle);
                    stack.push(cast.value);
                    collect_type_domains(cast.target_type, found);
                }
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => {}
            }
        }
    };

    let collect_fact_domains = |fact: &ProofFact, found: &mut Vec<u32>| match fact {
        ProofFact::Membership(membership) => {
            let members = ast.items.identifier_path_members(membership.domain);
            if let Some(leaf) = members.last() {
                let span = leaf.source_span();
                for &(position, symbol) in &syntax.resolved.proof_memberships {
                    if position == span {
                        expand_domain_symbol(symbol.raw(), found);
                    }
                }
            }
            collect_expr_domains(membership.value, found);
        }
        ProofFact::Expression(handle) => {
            collect_expr_domains(*handle, found);
        }
    };

    let has_non_none_service_reach = |span: arena::HandleSpan<TypeReferenceHandle>| -> bool {
        ast.type_references
            .type_reference_handles(span)
            .iter()
            .any(|&reference| {
                !matches!(
                    ast.type_references.type_reference(reference),
                    TypeReferenceNode::Named(name) if name.as_str(ast) == "none"
                )
            })
    };

    let mut boundary_or_service_callables: Vec<&PackageReviewNominalIdentity> = callables
        .iter()
        .filter(|callable| {
            callable.role() == PackagePolicyCallableRole::Boundary
                || callable.exposed_services().next().is_some()
        })
        .map(PackagePolicyCallable::identity)
        .collect();
    boundary_or_service_callables.sort_unstable();
    boundary_or_service_callables.dedup();

    enum DomainUseSource<'a> {
        Type(TypeReferenceHandle),
        Fact(&'a ProofFact),
    }
    let mut found = Vec::new();
    let mut record_use = |source: DomainUseSource<'_>,
                          owner: &PackageReviewNominalIdentity,
                          position: PackageReviewDomainUsePosition,
                          at_boundary_or_service: bool| {
        found.clear();
        match source {
            DomainUseSource::Type(type_ref) => collect_type_domains(type_ref, &mut found),
            DomainUseSource::Fact(fact) => collect_fact_domains(fact, &mut found),
        }
        for &symbol in &found {
            if let Some(index) = lookup_domain(symbol) {
                domains[index].uses.push(PackageReviewDomainUse {
                    owner: owner.clone(),
                    position,
                    at_boundary_or_service,
                });
            }
        }
    };
    let record_callable_uses = |parameters,
                                return_type: TypeReferenceHandle,
                                contract_spans: &[&[CapabilityContract]],
                                owner: &PackageReviewNominalIdentity,
                                at_boundary_or_service: bool,
                                record_use: &mut dyn FnMut(
        DomainUseSource<'_>,
        &PackageReviewNominalIdentity,
        PackageReviewDomainUsePosition,
        bool,
    )| {
        for &param_handle in ast.items.state_parameters(parameters) {
            let parameter = ast.items.state_parameter(param_handle);
            record_use(
                DomainUseSource::Type(parameter.type_reference),
                owner,
                PackageReviewDomainUsePosition::Parameter,
                at_boundary_or_service,
            );
        }
        record_use(
            DomainUseSource::Type(return_type),
            owner,
            PackageReviewDomainUsePosition::Result,
            at_boundary_or_service,
        );
        for clauses in contract_spans {
            for clause in *clauses {
                for fact in ast.items.proof_facts(clause.facts) {
                    record_use(
                        DomainUseSource::Fact(fact),
                        owner,
                        PackageReviewDomainUsePosition::Predicate,
                        at_boundary_or_service,
                    );
                }
            }
        }
    };

    for &handle in ast.root_item_handles() {
        match ast.root_item(handle) {
            Item::Machine(machine) => {
                let Some(file) = selected_file_at(files, machine.name.source_span())
                    .filter(|file| file.package_identity == Some(package))
                else {
                    continue;
                };
                let owner = declaration_nominal_identity_with_sources(
                    file,
                    machine.name.as_str(ast),
                    exact_toolchain_sources,
                )?;
                let at_boundary_or_service = machine.boundary
                    || has_non_none_service_reach(machine.service_reaches)
                    || boundary_or_service_callables.binary_search(&&owner).is_ok();
                if let Some(&state_handle) = ast.items.state_handles(machine.states).first() {
                    let state = ast.items.state(state_handle);
                    record_callable_uses(
                        state.parameters,
                        state.return_type,
                        &[
                            ast.items.capability_contracts(machine.contracts),
                            ast.items.capability_contracts(state.contracts),
                        ],
                        &owner,
                        at_boundary_or_service,
                        &mut record_use,
                    );
                }
            }
            Item::Trait(trait_def) => {
                let Some(file) = selected_file_at(files, trait_def.name.source_span())
                    .filter(|file| file.package_identity == Some(package))
                else {
                    continue;
                };
                let trait_name = trait_def.name.as_str(ast);
                for &sig_handle in ast.items.state_signatures(trait_def.machines) {
                    let signature = ast.items.state_signature(sig_handle);
                    let owner = declaration_nominal_identity_with_sources(
                        file,
                        &format!("{trait_name}::{}", signature.name.as_str(ast)),
                        exact_toolchain_sources,
                    )?;
                    let at_boundary_or_service = trait_def.is_boundary
                        || signature.service_reach_is_installation_bound
                        || has_non_none_service_reach(signature.service_reaches)
                        || boundary_or_service_callables.binary_search(&&owner).is_ok();
                    record_callable_uses(
                        signature.parameters,
                        signature.return_type,
                        &[ast.items.capability_contracts(signature.contracts)],
                        &owner,
                        at_boundary_or_service,
                        &mut record_use,
                    );
                }
            }
            Item::Data(data) => {
                let Some(file) = selected_file_at(files, data.name.source_span())
                    .filter(|file| file.package_identity == Some(package))
                else {
                    continue;
                };
                let owner = declaration_nominal_identity_with_sources(
                    file,
                    data.name.as_str(ast),
                    exact_toolchain_sources,
                )?;
                for member in ast.items.data_members(data.members) {
                    match member {
                        DataMember::Field(field) => {
                            record_use(
                                DomainUseSource::Type(field.type_reference),
                                &owner,
                                PackageReviewDomainUsePosition::Field,
                                false,
                            );
                        }
                        DataMember::Variant(variant) => {
                            for field in ast.items.data_payload_fields(variant.payload) {
                                record_use(
                                    DomainUseSource::Type(field.type_reference),
                                    &owner,
                                    PackageReviewDomainUsePosition::Field,
                                    false,
                                );
                            }
                        }
                        DataMember::Retired(_) => {}
                    }
                }
            }
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::TypeAlias(_) => {}
        }
    }

    for domain in domains.iter_mut() {
        domain.uses.sort();
        domain.uses.dedup();
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_compiler::representations::source_inputs::SourceMap;
    use std::path::PathBuf;
    use syntax_trees::expression::ExpressionNode;

    fn test_source_map() -> (
        SourceMap,
        Vec<source_compiler::representations::source_symbols::SourceScopedTopLevelBinding>,
    ) {
        use source_admission::{SourceOrigin, SourceResolutionStratum};
        use source_compiler::representations::source_symbols::SourceScopedTopLevelBinding;

        const CORE_OPTION: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../source/library/core/types/option.omg"
        ));
        const CORE_INTEGER: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../source/library/core/numeric/integer.omg"
        ));
        const CORE_NUMERIC_POLICY: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../source/library/core/numeric/numeric_policy.omg"
        ));
        const CORE_REFLECT: &str = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../source/library/core/types/reflect.omg"
        ));

        let mut files = SourceMap::default();
        let option_id = files
            .add_checked_instance(
                PathBuf::from("core/types/option.omg"),
                CORE_OPTION,
                PathBuf::from("core"),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let integer_id = files
            .add_checked_instance(
                PathBuf::from("core/numeric/integer.omg"),
                CORE_INTEGER,
                PathBuf::from("core"),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let numeric_policy_id = files
            .add_checked_instance(
                PathBuf::from("core/numeric/numeric_policy.omg"),
                CORE_NUMERIC_POLICY,
                PathBuf::from("core"),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let reflect_id = files
            .add_checked_instance(
                PathBuf::from("core/types/reflect.omg"),
                CORE_REFLECT,
                PathBuf::from("core"),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let layout_id = files
            .add_checked_instance(
                PathBuf::from("core/memory/layout.omg"),
                "use types/reflect.omg as reflect;\n\
                 public data AccessPlan [copy] { tag: u8; }\n\
                 public trait AccessPolicy { machine plan(schema: u64) -> AccessPlan; }\n",
                PathBuf::from("core"),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let pkg = semantic_vocabulary::PackageKeyIdentity::from_digest([0x42; 32])
            .expect("package identity");
        let app_id = files
            .add_checked_instance(
                PathBuf::from("app/app.omg"),
                "use {omega}/language/core/types/reflect.omg as reflect;\n\
                 use {omega}/language/core/memory/layout.omg as layout;\n\
                 public data Handle [copy] { raw: u64; }\n\
                 public trait Filesystem { machine open_dir() -> u64; }\n\
                 public machine make_handle() -> u64 { 1u64 }\n\
                 public domain Handle::Open access HandlePolicy;\n\
                 HandlePolicy satisfies |layout|::AccessPolicy {\n\
                     machine plan(schema: u64) -> |layout|::AccessPlan {\n\
                         let _a: |reflect|::CallableInfo = |reflect|::callable(Filesystem::open_dir);\n\
                         let _b: |reflect|::CallableInfo = |reflect|::callable(make_handle);\n\
                         |layout|::AccessPlan { tag: 0u8 }\n\
                     }\n\
                 }\n",
                PathBuf::from("app"),
                Some(pkg),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let imports = vec![
            SourceScopedTopLevelBinding::file_import(numeric_policy_id, integer_id, "integer"),
            SourceScopedTopLevelBinding::file_import(reflect_id, option_id, "option"),
            SourceScopedTopLevelBinding::file_import(
                reflect_id,
                numeric_policy_id,
                "numeric_policy",
            ),
            SourceScopedTopLevelBinding::file_import(layout_id, reflect_id, "reflect"),
            SourceScopedTopLevelBinding::file_import(app_id, reflect_id, "reflect"),
            SourceScopedTopLevelBinding::file_import(app_id, layout_id, "layout"),
        ];
        (files, imports)
    }

    #[test]
    fn callable_route_and_named_policy_use_resolved_handles_and_fail_closed_without_them() {
        let (files, imports) = test_source_map();
        let mut declarations = PackageDeclarations::from_test_source_map(&files, imports);

        let domain_alias = declarations
            .domain_items()
            .iter()
            .find_map(|&handle| {
                let Item::Domain(def) = declarations.syntax.ast.root_item(handle) else {
                    return None;
                };
                def.access_policy
                    .as_deref()
                    .and_then(|policy| policy.path.first().cloned())
            })
            .expect("domain access policy alias");

        // Positive twin: named AccessPolicy resolves via Stage 02 static conformance handle.
        let (_policy_alias, plan_state) =
            find_unique_access_policy_plan_state(&declarations, &files, &domain_alias)
                .expect("named access policy resolves via Stage 02 static conformance handle");

        let mut trait_call_expr = None;
        let mut machine_call_expr = None;
        for &stmt in declarations
            .syntax
            .ast
            .items
            .statements(plan_state.statements)
        {
            if let StatementNode::LocalData(local_handle) =
                declarations.syntax.ast.statements.statement(stmt)
            {
                let init = declarations
                    .syntax
                    .ast
                    .statements
                    .local_data(*local_handle)
                    .initial_value;
                if let ExpressionNode::Call(call) =
                    declarations.syntax.ast.expressions.expression(init)
                    && let [arg] = declarations
                        .syntax
                        .ast
                        .expressions
                        .expression_handles(call.arguments)
                    && let ExpressionNode::Name { members, .. } =
                        declarations.syntax.ast.expressions.expression(*arg)
                {
                    let parts = declarations
                        .syntax
                        .ast
                        .expressions
                        .identifier_path_members(*members);
                    if parts.len() == 2 && parts[0].as_str(&declarations.syntax.ast) == "Filesystem"
                    {
                        trait_call_expr = Some((init, *arg));
                    } else if parts.len() == 1
                        && parts[0].as_str(&declarations.syntax.ast) == "make_handle"
                    {
                        machine_call_expr = Some((init, *arg));
                    }
                }
            }
        }
        let (trait_call, trait_target) = trait_call_expr.expect("trait callable expression");
        let (machine_call, machine_target) =
            machine_call_expr.expect("machine callable expression");

        // Positive twins: canonical Stage 02 handles resolve both Trait::requirement and Machine.
        let trait_route = resolve_callable_route(&declarations, &files, trait_call)
            .expect("trait requirement route resolves via Stage 02 symbol");
        assert!(matches!(
            trait_route,
            ReviewedIssuer::CheckedRequirement { .. }
        ));
        let machine_route = resolve_callable_route(&declarations, &files, machine_call)
            .expect("machine route resolves via Stage 02 symbol");
        assert!(matches!(machine_route, ReviewedIssuer::ExactMachine { .. }));

        // Fail-closed negative twins: clearing Stage 02 expression symbols MUST refuse both
        // routes even though matching `Filesystem::open_dir` and `make_handle` exist in the AST.
        declarations.clear_expression_symbol_for_test(trait_target);
        declarations.clear_expression_symbol_for_test(machine_target);
        assert!(
            resolve_callable_route(&declarations, &files, trait_call).is_err(),
            "missing Stage 02 expression symbol for Trait::requirement must fail closed"
        );
        assert!(
            resolve_callable_route(&declarations, &files, machine_call).is_err(),
            "missing Stage 02 expression symbol for Machine must fail closed"
        );

        // Fail-closed negative twin for named AccessPolicy: clearing Stage 02 static
        // conformance descriptors MUST fail closed even though `HandlePolicy` exists.
        declarations.clear_static_descriptors_for_test();
        assert!(
            find_unique_access_policy_plan_state(&declarations, &files, &domain_alias).is_none(),
            "missing Stage 02 static conformance descriptor for AccessPolicy must fail closed"
        );
    }
}
