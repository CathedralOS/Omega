// Retains fail-closed issuance routes and AccessPolicy plans for public domains.
use super::declarations::{nominal_identity_from_parts, unavailable};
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
                let expected = count
                    .const_literal
                    .as_ref()
                    .and_then(|literal| literal.value_u64())
                    .ok_or_else(domain_err)?;
                let list_expr = argument_value(declarations, list).ok_or_else(domain_err)?;
                let ExpressionNode::ArrayLiteral(elements) =
                    declarations.syntax.ast.expressions.expression(list_expr)
                else {
                    return Err(domain_err());
                };
                let handles = declarations
                    .syntax
                    .ast
                    .expressions
                    .expression_handles(*elements);
                if expected == 0 || expected != handles.len() as u64 {
                    return Err(domain_err());
                }
                let mut resolved = Vec::with_capacity(handles.len());
                for &handle in handles {
                    resolved.push(resolve_callable_route(declarations, files, handle)?);
                }
                resolved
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

fn argument_value(
    declarations: &PackageDeclarations,
    argument: &StaticMachineArgument,
) -> Option<ExpressionHandle> {
    if !argument.type_reference.is_valid() {
        return None;
    }
    match declarations
        .syntax
        .ast
        .type_references
        .type_reference(argument.type_reference)
    {
        TypeReferenceNode::ConstExpression(value) => Some(*value),
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::Named(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => None,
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

fn nominal_for_span(
    files: &SourceMap,
    span: source_text::SourceSpan,
    suffix: &str,
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    let file = files
        .file_at(span)
        .filter(|file| {
            files.source_is_selected(file.source_id)
                && (file.origin.is_toolchain() || file.package_identity.is_some())
        })
        .ok_or_else(|| unavailable("the domain policy declaration owner"))?;
    let path = format!(
        "{}::{suffix}",
        file.logical_filename().map_err(unavailable)?
    );
    nominal_identity_from_parts(
        file,
        &path,
        files.toolchain_source_identities().map_err(unavailable)?,
    )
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
    let target_path = ast.expressions.identifier_path_members(*target_members);
    let source = target_path
        .first()
        .ok_or_else(incomplete)?
        .source_span()
        .source_id;

    // First try direct resolution via resolved side-table expression symbol.
    if let Some(symbol) = syntax
        .resolved
        .expression_symbol(&syntax.dense_index, *target)
    {
        for &item_handle in ast.root_item_handles() {
            if syntax
                .resolved
                .item_symbol(&syntax.dense_index, item_handle)
                == Some(symbol)
                && let Item::Machine(machine) = ast.root_item(item_handle)
            {
                let machine_identity =
                    nominal_for_span(files, machine.name.source_span(), machine.name.as_str(ast))?;
                return Ok(ReviewedIssuer::ExactMachine { machine_identity });
            }
        }
    }

    // Fallback: match the authored path (Trait::requirement or machine) in the same package/source.
    let (owner_name, member_name) = match target_path {
        [single] => {
            if let Some(locator) = single.locator(ast) {
                if let Some((owner, member)) = locator.direct_member() {
                    (Some(owner), member)
                } else {
                    (None, locator.declaration)
                }
            } else {
                (None, single.as_str(ast))
            }
        }
        [owner, member] => (Some(owner.as_str(ast)), member.as_str(ast)),
        _ => return Err(incomplete()),
    };

    let caller_file = files.get(source).ok_or_else(incomplete)?;
    let same_package = |span: source_text::SourceSpan| {
        files.get(span.source_id).is_some_and(|file| {
            files.source_is_selected(file.source_id)
                && file.package_identity == caller_file.package_identity
                && file.origin == caller_file.origin
        })
    };

    if let Some(owner) = owner_name {
        let mut found = Vec::new();
        for &item_handle in ast.root_item_handles() {
            let Item::Trait(trait_def) = ast.root_item(item_handle) else {
                continue;
            };
            if trait_def.name.as_str(ast) != owner || !same_package(trait_def.name.source_span()) {
                continue;
            }
            for &signature_handle in ast.items.state_signatures(trait_def.machines) {
                let req = ast.items.state_signature(signature_handle);
                if req.name.as_str(ast) == member_name {
                    let trait_identity =
                        nominal_for_span(files, trait_def.name.source_span(), owner)?;
                    let requirement_identity = nominal_for_span(
                        files,
                        req.name.source_span(),
                        &format!("{owner}::{member_name}"),
                    )?;
                    found.push(if trait_def.is_boundary {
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
            }
        }
        if found.len() == 1 {
            return Ok(found.pop().expect("single route"));
        }
        return Err(incomplete());
    }

    let mut found = Vec::new();
    for &item_handle in ast.root_item_handles() {
        let Item::Machine(machine) = ast.root_item(item_handle) else {
            continue;
        };
        if machine.name.as_str(ast) == member_name && same_package(machine.name.source_span()) {
            let machine_identity =
                nominal_for_span(files, machine.name.source_span(), member_name)?;
            found.push(ReviewedIssuer::ExactMachine { machine_identity });
        }
    }
    if found.len() == 1 {
        return Ok(found.pop().expect("single machine route"));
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
    let caller_source = alias.source_span().source_id;
    let caller_file = files.get(caller_source).ok_or_else(domain_err)?;

    let mut matches = ast
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Conformance(witness) = ast.root_item(handle) else {
                return None;
            };
            let witness_alias = witness.alias.as_ref()?;
            if witness_alias.as_str(ast) != alias_name {
                return None;
            }
            let witness_file = files.get(witness_alias.source_span().source_id)?;
            if !files.source_is_selected(witness_file.source_id)
                || witness_file.package_identity != caller_file.package_identity
                || witness_file.origin != caller_file.origin
            {
                return None;
            }
            if !library_member(
                declarations,
                files,
                std::slice::from_ref(&witness.trait_name),
                LAYOUT_MODULE,
                "AccessPolicy",
            ) {
                return None;
            }
            Some((witness_alias, witness))
        });
    let (Some((policy_alias, witness)), None) = (matches.next(), matches.next()) else {
        return Err(domain_err());
    };
    let policy_identity = nominal_for_span(files, policy_alias.source_span(), alias_name)?;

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
    let (Some(plan_machine), None) = (plan_machines.next(), plan_machines.next()) else {
        return Err(domain_err());
    };
    let [state_handle] = ast.items.state_handles(plan_machine.states) else {
        return Err(domain_err());
    };
    let state = ast.items.state(*state_handle);
    let [param_handle] = ast.items.state_parameters(state.parameters) else {
        return Err(domain_err());
    };
    let schema_param = ast.items.state_parameter(*param_handle).name.as_str(ast);
    let statements = ast.items.statements(state.statements);

    let mut readers: Vec<PackageReviewDomainAccessCallerRule> = Vec::new();
    let mut writers: Vec<PackageReviewDomainAccessCallerRule> = Vec::new();
    let mut observations: Vec<PackageReviewDomainFieldObservation> = Vec::new();

    let init_expr = match statements {
        [result] => result_expression(ast, *result).ok_or_else(domain_err)?,
        [binding, rules @ .., result] => {
            let StatementNode::LocalData(local) = ast.statements.statement(*binding) else {
                return Err(domain_err());
            };
            let plan_name = local.name.as_str(ast);
            let final_expr = result_expression(ast, *result).ok_or_else(domain_err)?;
            if !is_local_name(ast, final_expr, plan_name) {
                return Err(domain_err());
            }
            if !rules.is_empty() && !local.is_mutable {
                return Err(domain_err());
            }
            let mut explicit_field_count: Option<usize> = None;
            for &statement in rules {
                if let StatementNode::Assignment(assign) = ast.statements.statement(statement) {
                    match ast.expressions.expression(assign.target) {
                        ExpressionNode::Indexed(indexed) => {
                            let ExpressionNode::Member(member) =
                                ast.expressions.expression(indexed.collection)
                            else {
                                return Err(domain_err());
                            };
                            if member.qualifier.is_some()
                                || member.position.is_some()
                                || member.case_variant.is_some()
                                || member.member.as_str(ast) != "fields"
                                || !is_local_name(ast, member.receiver, plan_name)
                            {
                                return Err(domain_err());
                            }
                            let ExpressionNode::Integer(index_lit) =
                                ast.expressions.expression(indexed.index)
                            else {
                                return Err(domain_err());
                            };
                            let index = index_lit
                                .value_bignum()
                                .and_then(|v| v.to_string().parse::<usize>().ok())
                                .ok_or_else(domain_err)?;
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
                        ExpressionNode::Member(member) => {
                            if member.qualifier.is_some()
                                || member.position.is_some()
                                || member.case_variant.is_some()
                                || member.member.as_str(ast) != "field_count"
                                || !is_local_name(ast, member.receiver, plan_name)
                            {
                                return Err(domain_err());
                            }
                            let ExpressionNode::Integer(count_lit) =
                                ast.expressions.expression(assign.value)
                            else {
                                return Err(domain_err());
                            };
                            let count = count_lit
                                .value_bignum()
                                .and_then(|v| v.to_string().parse::<usize>().ok())
                                .ok_or_else(domain_err)?;
                            explicit_field_count = Some(count);
                            continue;
                        }
                        ExpressionNode::Match(_)
                        | ExpressionNode::Block(_)
                        | ExpressionNode::SavedSubject(_)
                        | ExpressionNode::ArrayLiteral(_)
                        | ExpressionNode::Atomic(_)
                        | ExpressionNode::Binary(_)
                        | ExpressionNode::Boolean(_)
                        | ExpressionNode::Cast(_)
                        | ExpressionNode::Call(_)
                        | ExpressionNode::Float(_)
                        | ExpressionNode::UndeterminedNaN(_)
                        | ExpressionNode::Integer(_)
                        | ExpressionNode::Membership(_)
                        | ExpressionNode::Borrow(_)
                        | ExpressionNode::Name { .. }
                        | ExpressionNode::Range(_)
                        | ExpressionNode::RequirementBinding(_)
                        | ExpressionNode::StructLiteral(_)
                        | ExpressionNode::String(_)
                        | ExpressionNode::Unary(_)
                        | ExpressionNode::TypeExpression(_)
                        | ExpressionNode::ZeroValue(_) => return Err(domain_err()),
                    }
                }
                let StatementNode::Call(call_stmt) = ast.statements.statement(statement) else {
                    return Err(domain_err());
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
                    if !is_borrow_local(ast, *target, ReferenceAccess::Mutable, plan_name) {
                        return Err(domain_err());
                    }
                    let (case_name, field_name) =
                        reflect_field(declarations, files, *key).ok_or_else(domain_err)?;
                    let demand = parse_field_access(declarations, files, *access_expr)
                        .ok_or_else(domain_err)?;
                    observations.push(PackageReviewDomainFieldObservation {
                        case_name,
                        field_name,
                        demand,
                    });
                } else if let Some(args) = call_arguments(
                    declarations,
                    files,
                    call_stmt.expression,
                    ACCESS_MODULE,
                    "allow_readers",
                ) {
                    let [target, region_expr, callers_expr] = args else {
                        return Err(domain_err());
                    };
                    if !is_borrow_local(ast, *target, ReferenceAccess::Mutable, plan_name) {
                        return Err(domain_err());
                    }
                    let region = parse_region(declarations, files, *region_expr, schema_param)
                        .ok_or_else(domain_err)?;
                    let callers = parse_callers(declarations, files, *callers_expr)?;
                    readers.push(PackageReviewDomainAccessCallerRule { region, callers });
                } else if let Some(args) = call_arguments(
                    declarations,
                    files,
                    call_stmt.expression,
                    ACCESS_MODULE,
                    "allow_writers",
                ) {
                    let [target, region_expr, callers_expr] = args else {
                        return Err(domain_err());
                    };
                    if !is_borrow_local(ast, *target, ReferenceAccess::Mutable, plan_name) {
                        return Err(domain_err());
                    }
                    let region = parse_region(declarations, files, *region_expr, schema_param)
                        .ok_or_else(domain_err)?;
                    let callers = parse_callers(declarations, files, *callers_expr)?;
                    writers.push(PackageReviewDomainAccessCallerRule { region, callers });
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

    let Some([schema_arg, issuance_arg]) =
        call_arguments(declarations, files, init_expr, ACCESS_MODULE, "new_plan")
    else {
        return Err(domain_err());
    };
    if !is_borrow_local(ast, *schema_arg, ReferenceAccess::Shared, schema_param) {
        return Err(domain_err());
    }
    let issuance = parse_issuance(declarations, files, *issuance_arg)?;

    readers.sort();
    readers.dedup();
    writers.sort();
    writers.dedup();
    observations.sort();
    observations.dedup();

    let access_plan = (!readers.is_empty() || !writers.is_empty() || !observations.is_empty())
        .then_some(PackageReviewDomainAccessPlan {
            policy: policy_identity,
            readers,
            writers,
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
        StatementNode::Transition(transition) => {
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
    matches!(
        ast.expressions.expression(handle),
        ExpressionNode::Name { members, application: None }
            if matches!(ast.expressions.identifier_path_members(*members), [name] if name.as_str(ast) == expected)
    )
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
    match ast.expressions.expression(handle) {
        ExpressionNode::Name {
            members,
            application: None,
        } if is_layout_variant(
            declarations,
            files,
            ast.expressions.identifier_path_members(*members),
            "Issuance",
            "Unrestricted",
        ) =>
        {
            Ok(None)
        }
        ExpressionNode::StructLiteral(ctor)
            if !ctor.zero_omitted_fields
                && is_layout_variant(
                    declarations,
                    files,
                    std::slice::from_ref(&ctor.constructor_name),
                    "Issuance",
                    "Only",
                ) =>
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
            Ok(Some(routes))
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Call(_)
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
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => Err(incomplete()),
    }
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
    schema_param: &str,
) -> Option<PackageReviewDomainAccessRegion> {
    let ast = &declarations.syntax.ast;
    if is_local_name(ast, handle, schema_param) {
        return Some(PackageReviewDomainAccessRegion::Subject);
    }
    if let ExpressionNode::StructLiteral(ctor) = ast.expressions.expression(handle)
        && !ctor.zero_omitted_fields
        && is_layout_variant(
            declarations,
            files,
            std::slice::from_ref(&ctor.constructor_name),
            "AccessRegion",
            "Subject",
        )
        && let [field] = ast.expressions.struct_fields(ctor.fields)
        && field.name.as_str(ast) == "schema"
        && is_local_name(ast, field.value, schema_param)
    {
        return Some(PackageReviewDomainAccessRegion::Subject);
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
    match ast.expressions.expression(handle) {
        ExpressionNode::Boolean(value) => Some(*value),
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Call(_)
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
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => None,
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
    match (found.next(), found.next()) {
        (Some(value), None) => Some(value),
        _ => None,
    }
}

fn parse_field_access(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    handle: ExpressionHandle,
) -> Option<Option<PackageReviewDomainObservationDemand>> {
    let ast = &declarations.syntax.ast;
    match ast.expressions.expression(handle) {
        ExpressionNode::Name {
            members,
            application: None,
        } if is_layout_variant(
            declarations,
            files,
            ast.expressions.identifier_path_members(*members),
            "FieldAccess",
            "Inaccessible",
        ) =>
        {
            Some(None)
        }
        ExpressionNode::StructLiteral(ctor) if !ctor.zero_omitted_fields => {
            let path = std::slice::from_ref(&ctor.constructor_name);
            let fields = ast.expressions.struct_fields(ctor.fields);
            if is_layout_variant(declarations, files, path, "FieldAccess", "Stable") {
                if fields.len() != 5 {
                    return None;
                }
                let read = bool_literal(ast, field_by_name(ast, fields, "read")?)?;
                let take = bool_literal(ast, field_by_name(ast, fields, "take")?)?;
                let write = bool_literal(ast, field_by_name(ast, fields, "write")?)?;
                let swap = bool_literal(ast, field_by_name(ast, fields, "swap")?)?;
                let exposure =
                    parse_exposure(declarations, files, field_by_name(ast, fields, "exposure")?)?;
                Some(Some(PackageReviewDomainObservationDemand::Stable {
                    read,
                    take,
                    write,
                    swap,
                    exposure,
                }))
            } else if is_layout_variant(declarations, files, path, "FieldAccess", "External") {
                if fields.len() != 3 {
                    return None;
                }
                let read =
                    parse_external_read(declarations, files, field_by_name(ast, fields, "read")?)?;
                let write = bool_literal(ast, field_by_name(ast, fields, "write")?)?;
                let exposure =
                    parse_exposure(declarations, files, field_by_name(ast, fields, "exposure")?)?;
                Some(Some(PackageReviewDomainObservationDemand::External {
                    read,
                    write,
                    exposure,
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
                    compare_exchange: bool_literal(
                        ast,
                        field_by_name(ast, fields, "compare_exchange")?,
                    )?,
                    compare_exchange_once: bool_literal(
                        ast,
                        field_by_name(ast, fields, "compare_exchange_once")?,
                    )?,
                    try_exchange: bool_literal(ast, field_by_name(ast, fields, "try_exchange")?)?,
                    try_exchange_once: bool_literal(
                        ast,
                        field_by_name(ast, fields, "try_exchange_once")?,
                    )?,
                    exposure: parse_exposure(
                        declarations,
                        files,
                        field_by_name(ast, fields, "exposure")?,
                    )?,
                }))
            } else {
                None
            }
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Call(_)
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
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => None,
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
        let ExpressionNode::StructLiteral(ctor) = ast.expressions.expression(record_handle) else {
            return None;
        };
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
    let mut owners = ast
        .root_item_handles()
        .iter()
        .copied()
        .filter(|&item| syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(symbol));
    let (Some(owner), None) = (owners.next(), owners.next()) else {
        return None;
    };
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
    let body_expr = result_expression(ast, *stmt)?;
    parse_record(body_expr, Some((param_name, *arg)))
}
