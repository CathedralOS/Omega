// Support for `side_table_lowering`: lowers domain access policies, issuer
// routes, and boundary conformance grants while keeping issuance routes
// independent of carrier predicates.
use super::context::{MachineSource, SideTableContext};
use crate::Unserved;
use crate::body::{DomainInstance, ValueType};
use semantic_vocabulary::{MachineId, Proposition, SemanticDomainId};
use syntax_trees::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};
use syntax_trees::item::{DomainDefinition, Item};
use syntax_trees::types::TypeReferenceNode;
use terminal_check_tables::Checked;

pub(crate) struct IssuedDomain {
    pub instance: DomainInstance,
    pub name: std::sync::Arc<str>,
    pub carrier: ValueType,
    pub routes: Vec<Issuer>, // Authorized issuers when `restricted` is true; empty if unrestricted.
    pub restricted: bool, // False when policy is `Unrestricted` (e.g. content-projection-only domain).
    pub readers: Vec<AccessRule>,
    pub writers: Vec<AccessRule>,
    pub consumers: Vec<Vec<Issuer>>,
    pub auto_cleanup: Option<Issuer>,
    pub observations: Vec<AccessObservation>,
    pub predicate: Proposition, // Carrier invariant; `Truth` alone never authorizes a restricted issuance.
    pub content: Option<super::contracts::content::Definition>,
}

pub(crate) struct AccessRule {
    pub region: PolicyRegion,
    pub callers: Vec<Issuer>,
}

pub(crate) struct AccessObservation {
    pub region: PolicyRegion,
    pub demand: Option<(
        access_vocabulary::ObservationDemand,
        access_vocabulary::AccessExposure,
    )>,
}

pub(crate) use prepared_source::view_policies::PolicyRegion;
pub(super) type AccessPolicyPlan =
    prepared_source::view_policies::AccessPolicyPlan<ExpressionHandle>;
pub(super) type Issuance = prepared_source::view_policies::Issuance<ExpressionHandle>;

#[derive(Clone)]
pub(crate) struct Issuer {
    pub name: std::sync::Arc<str>,
    pub declaration: Option<std::sync::Arc<str>>,
    pub exact_path: Option<std::sync::Arc<str>>, // Canonical source-anchored path matching `PlannedDeclaration::declaration_path`.
    pub revision_source: Option<Vec<u8>>, // Canonical consumed-unit bytes for toolchain-owned callers.
    pub kind: RouteKind,
    pub bodies: Vec<MachineId>, // Entry-state (`state_index == 0`) machines implementing this route.
    pub schema: Option<(std::sync::Arc<str>, Vec<u8>)>, // `(trait_name, v5_schema_bytes)` for non-boundary requirements.
}

#[derive(Clone)]
pub(crate) enum RouteKind {
    Exact,
    Boundary {
        applications: Vec<std::sync::Arc<str>>,
    },
    Requirement {
        boundary: bool,
    },
}

pub(super) fn unsupported(machine: MachineId) -> terminal_check_tables::Refusal {
    Unserved::Contract("runtime contract membership governed by an access policy")
        .at_machine(machine)
}

pub(super) fn library_member(
    context: &SideTableContext<'_>,
    path: &[syntax_trees::identifier::Identifier],
    module: &[&str],
    member: &str,
) -> bool {
    library_member_in_resolved(context.syntax, context.resolved, path, module, member)
}

pub(super) use symbol_resolved_trees::schema::library_member_in_resolved;

fn argument_value(
    context: &SideTableContext<'_>,
    argument: &StaticMachineArgument,
) -> Option<ExpressionHandle> {
    if !argument.type_reference.is_valid() {
        return None;
    }
    match context
        .syntax
        .type_references
        .type_reference(argument.type_reference)
    {
        TypeReferenceNode::ConstExpression(value) => Some(*value),
        _ => None,
    }
}

pub(super) fn policy_plan(
    context: &SideTableContext<'_>,
    policy: &StaticMachineArgument,
) -> Option<AccessPolicyPlan> {
    let Some(application) = policy.application.as_ref() else {
        return super::views::policy_plan(context, policy);
    };
    if application.member.is_valid() || !application.lifetime_arguments.is_empty() {
        return None;
    }
    let layout = &["language", "core", "memory", "layout"];
    let parse_array = |count: &StaticMachineArgument,
                       list: &StaticMachineArgument|
     -> Option<Vec<ExpressionHandle>> {
        let count = count.const_literal.as_ref()?.value_u64()?;
        let expressions = &context.syntax.expressions;
        let ExpressionNode::ArrayLiteral(elements) =
            expressions.expression(argument_value(context, list)?)
        else {
            return None;
        };
        let values = expressions.expression_handles(*elements);
        (count == values.len() as u64).then(|| values.to_vec())
    };
    match application.arguments.as_ref() {
        [route] if library_member(context, &policy.path, layout, "IssuedBy") => {
            Some(AccessPolicyPlan {
                issuance: Issuance::Only(vec![argument_value(context, route)?]),
                readers: Vec::new(),
                writers: Vec::new(),
                consumers: Vec::new(),
                auto_cleanup: None,
                observations: Vec::new(),
            })
        }
        [count, list] if library_member(context, &policy.path, layout, "IssuedByAny") => {
            Some(AccessPolicyPlan {
                issuance: Issuance::Only(parse_array(count, list)?),
                readers: Vec::new(),
                writers: Vec::new(),
                consumers: Vec::new(),
                auto_cleanup: None,
                observations: Vec::new(),
            })
        }
        [route] if library_member(context, &policy.path, layout, "ConsumedBy") => {
            Some(AccessPolicyPlan {
                issuance: Issuance::Unrestricted,
                readers: Vec::new(),
                writers: Vec::new(),
                consumers: vec![vec![argument_value(context, route)?]],
                auto_cleanup: None,
                observations: Vec::new(),
            })
        }
        [count, list] if library_member(context, &policy.path, layout, "ConsumedByAny") => {
            Some(AccessPolicyPlan {
                issuance: Issuance::Unrestricted,
                readers: Vec::new(),
                writers: Vec::new(),
                consumers: vec![parse_array(count, list)?],
                auto_cleanup: None,
                observations: Vec::new(),
            })
        }
        [cleanup] if library_member(context, &policy.path, layout, "DroppedBy") => {
            let cleanup = argument_value(context, cleanup)?;
            Some(AccessPolicyPlan {
                issuance: Issuance::Unrestricted,
                readers: Vec::new(),
                writers: Vec::new(),
                consumers: vec![vec![cleanup]],
                auto_cleanup: Some(cleanup),
                observations: Vec::new(),
            })
        }
        _ => None,
    }
}

pub(super) fn callable_symbol(
    context: &SideTableContext<'_>,
    route: ExpressionHandle,
) -> Option<(symbol_resolved_trees::SymbolId, source_text::SourceSpan)> {
    let syntax = context.syntax;
    let expressions = &syntax.expressions;
    let ExpressionNode::Call(call) = expressions.expression(route) else {
        return None;
    };
    if !call.callee.is_valid()
        || !call.machine_arguments.is_empty()
        || !call.lifetime_arguments.is_empty()
    {
        return None;
    }
    let ExpressionNode::Name { members, .. } = expressions.expression(call.callee) else {
        return None;
    };
    if !library_member(
        context,
        expressions.identifier_path_members(*members),
        &["language", "core", "types", "reflect"],
        "callable",
    ) {
        return None;
    }
    let [target] = expressions.expression_handles(call.arguments) else {
        return None;
    };
    let ExpressionNode::Name {
        members,
        application: None,
    } = expressions.expression(*target)
    else {
        return None;
    };
    let path = expressions.identifier_path_members(*members);
    let span = path.last()?.source_span();
    let symbol = context
        .resolved
        .expression_symbol(context.dense_index, *target)?;
    Some((symbol, span))
}

pub(super) fn scalar_application(
    context: &SideTableContext<'_>,
    arguments: &[u32],
) -> Option<Vec<String>> {
    use application_identity::type_identity::encoding::{atom, compound};
    use application_identity::type_identity::vocabulary::{Label, TypeForm};
    arguments
        .iter()
        .map(|&argument| {
            let value_type = typed_trees::side_table::TypeId::new(argument)?;
            let name = context.typed.type_pool.scalar_name(value_type)?;
            Some(compound(TypeForm::Named, [atom(Label::Name, &name)]))
        })
        .collect()
}

pub(super) fn applied_path<S: AsRef<str>>(path: &str, arguments: &[S]) -> String {
    use application_identity::type_identity::encoding::{atom, compound};
    use application_identity::type_identity::vocabulary::{Label, TypeForm};
    compound(
        TypeForm::Generic,
        std::iter::once(atom(Label::Name, path))
            .chain(arguments.iter().map(|arg| arg.as_ref().to_owned())),
    )
}

fn issuer(
    context: &SideTableContext<'_>,
    route: ExpressionHandle,
    application: Option<&[std::sync::Arc<str>]>,
) -> Option<Vec<Issuer>> {
    resolve_issuer(context, route, application, true)
}

/// Whether `issuer` accepts `route`. Its identities, source digest and body
/// roster never decide that, so admission checks do not build them.
fn issuer_resolves(context: &SideTableContext<'_>, route: ExpressionHandle) -> bool {
    resolve_issuer(context, route, None, false).is_some()
}

fn resolve_issuer(
    context: &SideTableContext<'_>,
    route: ExpressionHandle,
    application: Option<&[std::sync::Arc<str>]>,
    publishes: bool,
) -> Option<Vec<Issuer>> {
    let syntax = context.syntax;
    let expressions = &syntax.expressions;
    let ExpressionNode::Call(call) = expressions.expression(route) else {
        return None;
    };
    if !call.callee.is_valid()
        || !call.machine_arguments.is_empty()
        || !call.lifetime_arguments.is_empty()
    {
        return None;
    }
    let ExpressionNode::Name { members, .. } = expressions.expression(call.callee) else {
        return None;
    };
    if !library_member(
        context,
        expressions.identifier_path_members(*members),
        &["language", "core", "types", "reflect"],
        "callable",
    ) {
        return None;
    }
    let [target] = expressions.expression_handles(call.arguments) else {
        return None;
    };
    let ExpressionNode::Name {
        members,
        application: None,
    } = expressions.expression(*target)
    else {
        return None;
    };
    let path = expressions.identifier_path_members(*members);
    let source = path.first()?.source_span().source_id;
    let mut applications: Vec<Issuer> = Vec::new();
    let mut bodies = Vec::new();
    let selected = context
        .resolved
        .expression_symbol(context.dense_index, *target)?;
    let mut schema = None;
    let method = context.resolved.trait_method(selected);
    let toolchain_revision = |declared_source| {
        context
            .sources
            .filter(|_| publishes)
            .and_then(|sources| sources.get(declared_source))
            .filter(|file| file.origin.is_toolchain())
            .and_then(|file| source_admission::source_identity::canonical_source_entry(file).ok())
    };
    let (name, declaration, exact_path, revision_source, kind) =
        if let Some((owner_symbol, ordinal)) = method {
            let declaration = context.trait_definition(owner_symbol)?;
            let owner = declaration.name.as_str(syntax);
            let declared_source = declaration.name.source_span().source_id;
            let signature = *syntax
                .items
                .state_signatures(declaration.machines)
                .get(ordinal as usize)?;
            let requirement = syntax.items.state_signature(signature);
            let method = requirement.name.as_str(syntax);
            if (declared_source != source
                && (!declaration.is_public
                    || !declaration.is_boundary
                    || !context.resolved.imports_sibling(source, declared_source)))
                || (!declaration.is_boundary
                    && (!declaration.type_parameters.is_empty()
                        || !requirement.type_parameters.is_empty()
                        || !requirement.lifetime_parameters.is_empty()))
            {
                return None;
            }
            let parameters = |span| {
                syntax
                    .items
                    .state_parameters(span)
                    .iter()
                    .map(|&handle| {
                        context.format_schema_type_reference(
                            syntax.items.state_parameter(handle).type_reference,
                        )
                    })
                    .collect::<Vec<_>>()
            };
            let formals = parameters(requirement.parameters);
            let result = context.format_schema_type_reference(requirement.return_type);
            if !declaration.is_boundary {
                schema = Some((
                    std::sync::Arc::from(owner),
                    requirement_schema(&format!("{owner}::{method}"), &formals, &result)?,
                ));
            }
            let formal_types = syntax
                .items
                .state_parameters(requirement.parameters)
                .iter()
                .map(|&handle| {
                    context.type_reference_type(syntax.items.state_parameter(handle).type_reference)
                })
                .collect::<Vec<_>>();
            let result_type = context.type_reference_type(requirement.return_type);
            let qualified = format!("{owner}::{method}");
            for &slot in &context.trait_issuer_plans {
                let plan = &context.machine_plans[slot];
                let machine = context.machine_decl(plan.source)?;
                let same_source = machine.name.source_span().source_id == declared_source;
                let implements = match plan.source {
                    MachineSource::TraitDefault { .. } => {
                        same_source && machine.name.source_span() == requirement.name.source_span()
                    }
                    MachineSource::Item(_) => syntax
                        .items
                        .satisfies_clauses(machine.satisfies)
                        .iter()
                        .any(|clause| {
                            context
                                .resolved
                                .satisfied_traits
                                .contains(&(clause.trait_name.source_span(), owner_symbol))
                                && clause
                                    .requirement
                                    .as_ref()
                                    .unwrap_or(&machine.name)
                                    .as_str(syntax)
                                    == method
                        }),
                    MachineSource::ConformanceMember {
                        conformance_item,
                        member_index,
                    } => {
                        context
                            .resolved
                            .item_symbol(context.dense_index, conformance_item)
                            .and_then(|implementation| {
                                context
                                    .resolved
                                    .conformance_member_symbol(implementation.raw(), member_index)
                            })
                            .and_then(|member| context.typed.projected_method(member.raw()))
                            == Some(typed_trees::side_table::TraitMethodId {
                                trait_symbol: owner_symbol.raw(),
                                signature_index: ordinal,
                            })
                    }
                };
                if implements && plan.state_index == 0 {
                    let state = context.machine_state(plan.source, plan.state_index)?;
                    let signature_matches = if same_source {
                        parameters(state.parameters) == formals
                            && context.format_schema_type_reference(state.return_type) == result
                    } else {
                        let impl_params = syntax
                            .items
                            .state_parameters(state.parameters)
                            .iter()
                            .map(|&handle| {
                                context.type_reference_type(
                                    syntax.items.state_parameter(handle).type_reference,
                                )
                            })
                            .collect::<Vec<_>>();
                        impl_params.len() == formal_types.len()
                            && impl_params
                                .iter()
                                .zip(&formal_types)
                                .all(|(left, right)| left.is_some() && left == right)
                            && result_type.is_some()
                            && context.type_reference_type(state.return_type) == result_type
                    };
                    let generic_boundary_requirement = declaration.is_boundary
                        && (!declaration.type_parameters.is_empty()
                            || !requirement.type_parameters.is_empty());
                    if !generic_boundary_requirement
                        && (!machine.type_parameters.is_empty() || !signature_matches)
                    {
                        return None;
                    }
                    // Each closed provider method has its own callable, even when
                    // only its constant arguments differ. Keep its exact body on
                    // that route instead of granting every body the first route.
                    if generic_boundary_requirement
                        && let Some(index) = plan.synthetic_spec
                        && let Some(boundary) =
                            context.synthetic_conformance_specs.get(index)?.boundary_id
                    {
                        let entry = &context.boundaries.rows.get(boundary)?.declaration;
                        if entry.callable.as_ref() != qualified.as_str() {
                            if let Some(route) = applications
                                .iter_mut()
                                .find(|route| route.name == entry.callable)
                            {
                                route.bodies.push(plan.machine_id);
                            } else {
                                applications.push(Issuer {
                                    name: std::sync::Arc::clone(&entry.callable),
                                    declaration: Some(std::sync::Arc::clone(&entry.state)),
                                    exact_path: None,
                                    revision_source: toolchain_revision(declared_source),
                                    kind: RouteKind::Requirement { boundary: true },
                                    bodies: vec![plan.machine_id],
                                    schema: None,
                                });
                            }
                            continue;
                        }
                    }
                    bodies.push(plan.machine_id);
                }
            }
            let nominal_state = declaration
                .is_boundary
                .then(|| {
                    context.sources.and_then(|_| {
                        context
                            .nominal_source(
                                declared_source,
                                &qualified,
                                MachineId::new(1).expect("nonzero machine id"),
                            )
                            .ok()
                            .map(|nominal| nominal.identity(Some("entry")))
                    })
                })
                .flatten();
            (
                qualified,
                nominal_state,
                None,
                toolchain_revision(declared_source),
                RouteKind::Requirement {
                    boundary: declaration.is_boundary,
                },
            )
        } else {
            let handle = context.item_for_symbol(selected.raw())?;
            let Item::Machine(declaration) = syntax.items.item(handle) else {
                return None;
            };
            let declared_source = declaration.name.source_span().source_id;
            if (declared_source != source
                && !context.resolved.imports_sibling(source, declared_source))
                || !syntax.root_item_handles().contains(&handle)
            {
                return None;
            }
            if !publishes {
                return Some(applications);
            }
            for plan in context.plans_for_source(MachineSource::Item(handle)) {
                if plan.state_index == 0 {
                    bodies.push(plan.machine_id);
                }
            }
            let route_kind = if declaration.boundary || declaration.bodyless {
                // An issuer names the resolved declaration, including its closed
                // applications. Never select an overload by its spelling alone.
                let origin = crate::declare::boundary_sources::BoundaryOrigin::Authored(
                    declaration.name.source_span(),
                );
                let applications = context
                    .boundaries
                    .rows
                    .values()
                    .filter(|row| row.declaration.origin == origin)
                    .map(|row| std::sync::Arc::clone(&row.declaration.callable))
                    .collect();
                RouteKind::Boundary { applications }
            } else {
                RouteKind::Exact
            };
            let nominal = context.sources.and_then(|_| {
                context
                    .nominal_source(
                        declared_source,
                        declaration.name.as_str(syntax),
                        MachineId::new(1).expect("nonzero machine id"),
                    )
                    .ok()
            });
            let nominal_owner = nominal.as_ref().map(|owner| owner.identity(None));
            let exact_path = if matches!(route_kind, RouteKind::Exact) {
                let entry_state = syntax
                    .items
                    .state_handles(declaration.states)
                    .first()
                    .map(|&state| syntax.items.state(state).name.as_str(syntax))
                    .unwrap_or("entry");
                nominal.as_ref().map(|owner| {
                    format!(
                        "side_table::{}#{}",
                        owner.identity(Some(entry_state)),
                        declaration.name.source_span().span.start
                    )
                })
            } else {
                None
            };
            let exact_path = if declaration.type_parameters.is_empty() {
                exact_path
            } else {
                application
                    .filter(|arguments| arguments.len() == declaration.type_parameters.len())
                    .zip(exact_path)
                    .map(|(arguments, path)| applied_path(&path, arguments))
            };
            (
                declaration.name.as_str(syntax).to_owned(),
                nominal_owner,
                exact_path,
                toolchain_revision(declared_source),
                route_kind,
            )
        };
    applications.push(Issuer {
        name: std::sync::Arc::from(name),
        declaration: declaration.map(std::sync::Arc::from),
        exact_path: exact_path.map(std::sync::Arc::from),
        revision_source,
        kind,
        bodies,
        schema,
    });
    Some(applications)
}

/// The nongeneric, lifetime-free case of requirement_schema_definition.
fn requirement_schema(name: &str, parameters: &[String], result: &str) -> Option<Vec<u8>> {
    if result.is_empty() || parameters.iter().any(String::is_empty) {
        return None;
    }
    let mut bytes = b"omega.requirement-schema.v5\0".to_vec();
    let text = |bytes: &mut Vec<u8>, value: &str| {
        bytes.extend((value.len() as u64).to_le_bytes());
        bytes.extend(value.as_bytes());
    };
    text(
        &mut bytes,
        &format!("{name}({})->{result}", parameters.join(",")),
    );
    bytes.extend([0; 16]);
    bytes.push(1);
    bytes.extend([0; 16]);
    bytes.extend((parameters.len() as u64).to_le_bytes());
    for parameter in parameters {
        text(&mut bytes, parameter);
    }
    text(&mut bytes, result);
    Some(bytes)
}

pub(super) struct PreExtractedConformer {
    pub(super) machine_id: MachineId,
    pub(super) name: Box<str>,
    pub(super) owner: Box<str>,
    pub(super) schema: Vec<u8>,
    pub(super) arguments: Vec<std::sync::Arc<str>>,
}

pub(super) fn pre_extract_conformers(
    context: &SideTableContext<'_>,
) -> Checked<Vec<PreExtractedConformer>> {
    // The enclosing trait's arguments are fixed before the method telescope
    // opens. A selected default with no local binders has one empty tuple.
    let syntax = context.syntax;
    let mut conformers = Vec::new();
    for plan in &context.machine_plans {
        let MachineSource::TraitDefault {
            index,
            conformance_item,
        } = plan.source
        else {
            continue;
        };
        if plan.state_index != 0 {
            continue;
        }
        let selected = &context.defaults[index];
        if !selected.machine.type_parameters.is_empty()
            || !selected.machine.lifetime_parameters.is_empty()
        {
            continue;
        }
        let Item::Trait(definition) = syntax.items.item(selected.trait_item) else {
            return Err(unsupported(plan.machine_id));
        };
        let Item::Conformance(conformance) = syntax.items.item(conformance_item) else {
            return Err(unsupported(plan.machine_id));
        };
        if definition.is_boundary {
            continue;
        }
        let owner = definition.name.as_str(syntax);
        let name = format!("{owner}::{}", selected.machine.name.as_str(syntax));
        let parameters = syntax
            .items
            .state_parameters(selected.state.parameters)
            .iter()
            .map(|&handle| {
                context.format_schema_type_reference(
                    syntax.items.state_parameter(handle).type_reference,
                )
            })
            .collect::<Vec<_>>();
        let result = if selected.state.return_type.is_valid() {
            context.format_schema_type_reference(selected.state.return_type)
        } else {
            "unit".to_owned()
        };
        let schema = requirement_schema(&name, &parameters, &result)
            .ok_or_else(|| unsupported(plan.machine_id))?;
        let arguments = syntax
            .type_references
            .type_reference_handles(conformance.trait_arguments)
            .iter()
            .map(|&reference| context.format_schema_type_reference(reference).into())
            .collect();
        conformers.push(PreExtractedConformer {
            machine_id: plan.machine_id,
            name: name.into_boxed_str(),
            owner: Box::from(owner),
            schema,
            arguments,
        });
    }
    Ok(conformers)
}

pub(super) fn publish_conformers(
    conformers: &[PreExtractedConformer],
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    domains: &[IssuedDomain],
) -> Checked<()> {
    for issuer in domains.iter().flat_map(|domain| {
        domain.routes.iter().chain(
            domain
                .readers
                .iter()
                .chain(&domain.writers)
                .flat_map(|rule| &rule.callers),
        )
    }) {
        let Some((owner, schema)) = &issuer.schema else {
            continue;
        };
        for &body in &issuer.bodies {
            publish_realization(
                module,
                identities,
                body,
                &issuer.name,
                owner,
                schema,
                Vec::new(),
            )?;
        }
    }

    for conformer in conformers {
        publish_realization(
            module,
            identities,
            conformer.machine_id,
            &conformer.name,
            &conformer.owner,
            &conformer.schema,
            conformer.arguments.clone(),
        )?;
    }
    Ok(())
}

fn publish_realization(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    body: MachineId,
    name: &str,
    owner: &str,
    schema: &[u8],
    arguments: Vec<std::sync::Arc<str>>,
) -> Checked<()> {
    use terminal_psi::{ClosedConformanceCallableResult as ResultKind, TerminalMachineResult};
    let requirement = identities.intern(name);
    if module
        .proofs
        .closed_conformance_applications
        .iter()
        .any(|application| {
            application.owner == body
                && application
                    .rows
                    .iter()
                    .any(|row| row.public_requirement_identity == requirement)
        })
    {
        return Ok(());
    }
    let machine = module.machine(body).ok_or_else(|| unsupported(body))?;
    let declaration = machine
        .declaration
        .as_ref()
        .ok_or_else(|| unsupported(body))?;
    let result = match &machine.result {
        TerminalMachineResult::Unit => ResultKind::Unit,
        TerminalMachineResult::Scalar(value) => ResultKind::Scalar(value.scalar_type),
        TerminalMachineResult::Structural(value) => ResultKind::Structural(value.structural_type),
    };
    let trait_identity = identities.intern(owner);
    let identity = terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(
        identities
            .text(declaration.callable)
            .ok_or_else(|| unsupported(body))?,
        declaration
            .specialization
            .as_ref()
            .map(|specialization| &specialization.commitment),
    );
    let callable = identities.intern(&identity);
    let application = crate::declare::direct_application(
        machine,
        identities,
        callable,
        result,
        declaration.semantic_declaration,
        trait_identity,
        terminal_psi::NominalDeclarationIdentity::new(requirement),
        requirement,
        requirement,
        schema.to_vec(),
        Vec::new(),
        arguments,
    );
    module
        .proofs
        .closed_conformance_applications
        .push(application);
    Ok(())
}

// Plain floating-point domains have nominal membership without a predicate.
// Preserve their declaration identity through the same membership tables as
// explicit issuance, with unrestricted introduction only for a plain marker.
fn float_marker(context: &SideTableContext<'_>, definition: &DomainDefinition) -> bool {
    definition.facts.is_empty()
        && definition.type_parameters.is_empty()
        && definition.index_arguments.is_empty()
        && definition.access_policy.is_none()
        && definition.classification.is_none()
        && definition.predicate_presence == language_core::DomainPredicatePresence::Absent
        && definition.alias.is_none()
        && context
            .type_reference_type(definition.target_type)
            .and_then(|target| context.typed.type_pool.row(target))
            .is_some_and(|row| row.kind == typed_trees::side_table::TypeKind::Float)
}

fn is_generic_type_or_value_domain(
    context: &SideTableContext<'_>,
    definition: &DomainDefinition,
) -> bool {
    let parameters = context
        .syntax
        .items
        .type_parameters(definition.type_parameters);
    !parameters.is_empty()
        && parameters.iter().all(|param| {
            // A const index remains part of the canonical domain identity.
            // Only runtime value indices erase to ValueIndex below.
            matches!(
                param.kind,
                syntax_trees::item::TypeParameterKind::Type
                    | syntax_trees::item::TypeParameterKind::Value { .. }
                    | syntax_trees::item::TypeParameterKind::Const { .. }
            )
        })
}

fn predicated_data_domain(context: &SideTableContext<'_>, definition: &DomainDefinition) -> bool {
    let generic_type_or_value_only = is_generic_type_or_value_domain(context, definition);
    definition.alias.is_none()
        && (generic_type_or_value_only
            || (definition.type_parameters.is_empty() && definition.index_arguments.is_empty()))
        && definition.classification.is_none()
        && !definition.facts.is_empty()
        && context
            .type_reference_type(definition.target_type)
            .and_then(|ty| context.typed.type_pool.row(ty))
            .is_some_and(|row| match row.kind {
                typed_trees::side_table::TypeKind::Data => true,
                typed_trees::side_table::TypeKind::GenericInstance => {
                    context.integer_family_sign(row.data_first).is_none()
                        && context.resolved.intrinsic(row.data_first)
                            != Some(
                                symbol_resolved_trees::side_table::IntrinsicDeclaration::Boolean,
                            )
                }
                _ => false,
            })
}

pub(super) fn domain_policy_plan(
    context: &SideTableContext<'_>,
    definition: &DomainDefinition,
) -> Option<AccessPolicyPlan> {
    if let Some(policy) = definition.access_policy.as_deref() {
        policy_plan(context, policy)
    } else {
        (super::contracts::content::has_projection(context, definition)
            || float_marker(context, definition)
            || predicated_data_domain(context, definition))
        .then_some(AccessPolicyPlan {
            issuance: Issuance::Unrestricted,
            readers: Vec::new(),
            writers: Vec::new(),
            consumers: Vec::new(),
            auto_cleanup: None,
            observations: Vec::new(),
        })
    }
}

pub(super) fn machine_and_nested_sources(
    context: &SideTableContext<'_>,
    root: super::context::MachineSource,
) -> Vec<super::context::MachineSource> {
    let mut sources = vec![root];
    let mut cursor = 0;
    while cursor < sources.len() {
        let current = sources[cursor];
        cursor += 1;
        if let Some(machine) = context.machine_decl(current) {
            for nested in machine.nested_machines.handles() {
                let child = super::context::MachineSource::Item(nested);
                if !sources.contains(&child) {
                    sources.push(child);
                }
            }
        }
    }
    sources
}

pub(super) fn machine_matches_symbol(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    symbol: symbol_resolved_trees::SymbolId,
) -> bool {
    let Some(expected_source) = context.machine_source_for_symbol(symbol.raw()) else {
        return false;
    };
    let sources = machine_and_nested_sources(context, expected_source);
    context
        .machine_plans
        .iter()
        .find(|plan| plan.machine_id == machine_id)
        .is_some_and(|plan| sources.contains(&plan.source))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum DataAccessMode {
    Read,
    WriteOnly,
    ReadWrite,
}

fn data_access_plan(
    context: &SideTableContext<'_>,
    owner: Option<symbol_resolved_trees::SymbolId>,
) -> Option<(u32, AccessPolicyPlan)> {
    let owner = owner?;
    let Item::Data(definition) = context
        .item_for_symbol(owner.raw())
        .map(|handle| context.syntax.items.item(handle))?
    else {
        return None;
    };
    let policy = definition.access_policy.as_deref()?;
    let plan = policy_plan(context, policy)?;
    Some((owner.raw(), plan))
}

fn caller_list_authorizes(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    callers: &[ExpressionHandle],
) -> bool {
    callers.iter().any(|&expr| {
        callable_symbol(context, expr)
            .is_some_and(|(sym, _)| machine_matches_symbol(context, machine_id, sym))
    })
}

pub(super) fn authorize_data_field_access(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    owner: Option<symbol_resolved_trees::SymbolId>,
    field_name: &str,
    mode: DataAccessMode,
    source: crate::SourceOrigin,
) -> Checked<()> {
    let Some((owner_raw, plan)) = data_access_plan(context, owner) else {
        return Ok(());
    };
    let region_applies = |region: &PolicyRegion| match region {
        PolicyRegion::Subject => true,
        PolicyRegion::Field {
            owner: rule_owner,
            field,
        } => *rule_owner == owner_raw && field.as_ref() == field_name,
    };
    let needs_read = matches!(mode, DataAccessMode::Read | DataAccessMode::ReadWrite);
    let needs_write = matches!(mode, DataAccessMode::WriteOnly | DataAccessMode::ReadWrite);
    if needs_read {
        for (region, callers) in &plan.readers {
            if region_applies(region) && !caller_list_authorizes(context, machine_id, callers) {
                return Err(crate::reject(
                    machine_id,
                    source,
                    "this machine is not authorized to read this field under the data declaration's access plan",
                ));
            }
        }
    }
    if needs_write {
        for (region, callers) in &plan.writers {
            if region_applies(region) && !caller_list_authorizes(context, machine_id, callers) {
                return Err(crate::reject(
                    machine_id,
                    source,
                    "this machine is not authorized to write this field under the data declaration's access plan",
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn authorize_data_whole_access(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    owner: Option<symbol_resolved_trees::SymbolId>,
    read: bool,
    write: bool,
    source: crate::SourceOrigin,
) -> Checked<()> {
    let Some((_, plan)) = data_access_plan(context, owner) else {
        return Ok(());
    };
    if read {
        for (_, callers) in &plan.readers {
            if !caller_list_authorizes(context, machine_id, callers) {
                return Err(crate::reject(
                    machine_id,
                    source,
                    "this machine is not authorized to read this value under the data declaration's access plan",
                ));
            }
        }
    }
    if write {
        for (_, callers) in &plan.writers {
            if !caller_list_authorizes(context, machine_id, callers) {
                return Err(crate::reject(
                    machine_id,
                    source,
                    "this machine is not authorized to write this value under the data declaration's access plan",
                ));
            }
        }
    }
    Ok(())
}

pub(super) fn authorize_data_construction(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    owner: Option<symbol_resolved_trees::SymbolId>,
    source: crate::SourceOrigin,
) -> Checked<()> {
    let Some(owner) = owner else {
        return Ok(());
    };
    let Some(Item::Data(definition)) = context
        .item_for_symbol(owner.raw())
        .map(|handle| context.syntax.items.item(handle))
    else {
        return Ok(());
    };
    let Some(policy) = definition.access_policy.as_deref() else {
        return Ok(());
    };
    let Some(plan) = policy_plan(context, policy) else {
        return Ok(());
    };
    let Issuance::Only(routes) = plan.issuance else {
        return Ok(());
    };
    let allowed = routes.into_iter().any(|expr| {
        callable_symbol(context, expr)
            .is_some_and(|(sym, _)| machine_matches_symbol(context, machine_id, sym))
    });
    if allowed {
        Ok(())
    } else {
        Err(crate::reject(
            machine_id,
            source,
            "only an authorized issuer in the data declaration's access plan may construct it",
        ))
    }
}

pub(super) fn authorize_domain_removal(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    definition: &DomainDefinition,
    is_borrow: bool,
    source: crate::SourceOrigin,
) -> Checked<()> {
    let Some(plan) = domain_policy_plan(context, definition) else {
        return Ok(());
    };
    if plan.consumers.is_empty() && plan.auto_cleanup.is_none() {
        return Ok(());
    }
    if is_borrow {
        return Err(crate::reject(
            machine_id,
            source,
            "cannot remove a consumer-restricted or cleanup domain through a reference",
        ));
    }
    let allowed = !plan.consumers.is_empty()
        && plan.consumers.iter().all(|row| {
            row.iter().any(|&expr| {
                callable_symbol(context, expr)
                    .is_some_and(|(sym, _)| machine_matches_symbol(context, machine_id, sym))
            })
        });
    if allowed {
        Ok(())
    } else {
        Err(crate::reject(
            machine_id,
            source,
            "only an authorized consumer in the domain's access plan may remove this domain",
        ))
    }
}

// A predicate needs a stored qualification for initialization and restoration.
// A plain contract on that predicate requires its clauses, without an issuer.
pub(super) fn needs_membership(
    context: &SideTableContext<'_>,
    definition: &DomainDefinition,
) -> bool {
    needs_routed_membership(context, definition) || predicated_data_domain(context, definition)
}

pub(super) fn needs_routed_membership(
    context: &SideTableContext<'_>,
    definition: &DomainDefinition,
) -> bool {
    definition.access_policy.is_some()
        || float_marker(context, definition)
        || super::contracts::content::has_projection(context, definition)
}

pub(super) fn generic_type_domain_matches(
    context: &SideTableContext<'_>,
    definition: &DomainDefinition,
    argument_count: usize,
) -> bool {
    if !is_generic_type_or_value_domain(context, definition) {
        return false;
    }
    let index_count = context
        .syntax
        .type_references
        .type_reference_handles(definition.index_arguments)
        .len();
    let expected = if index_count > 0 {
        index_count
    } else {
        context
            .syntax
            .items
            .type_parameters(definition.type_parameters)
            .len()
    };
    expected == argument_count
}

pub(super) fn instance(
    context: &SideTableContext<'_>,
    definition: &DomainDefinition,
    machine: MachineId,
) -> Checked<DomainInstance> {
    let generic_type_or_value_only = is_generic_type_or_value_domain(context, definition);
    if (!generic_type_or_value_only
        && (!definition.type_parameters.is_empty() || !definition.index_arguments.is_empty()))
        || domain_policy_plan(context, definition).is_none()
    {
        return Err(unsupported(machine));
    }
    let symbol = domain_symbol(context, definition).ok_or_else(|| unsupported(machine))?;
    Ok(DomainInstance {
        declaration: symbols::SymbolHandle::from_arena_index(symbol),
        identity: SemanticDomainId(symbol),
    })
}

pub(super) fn lookup_instance_with_arguments_read_only(
    context: &SideTableContext<'_>,
    definition: &DomainDefinition,
    machine: MachineId,
    arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
) -> Checked<Option<DomainInstance>> {
    let argument_count = context
        .syntax
        .type_references
        .type_reference_handles(arguments)
        .len();
    let generic_type_or_value_only = is_generic_type_or_value_domain(context, definition);
    if (!generic_type_or_value_only
        && (!definition.type_parameters.is_empty() || !definition.index_arguments.is_empty()))
        || domain_policy_plan(context, definition).is_none()
    {
        return Err(unsupported(machine));
    }
    let symbol = domain_symbol(context, definition).ok_or_else(|| unsupported(machine))?;
    if generic_type_domain_matches(context, definition, argument_count) {
        return Ok(None);
    }
    Ok(Some(DomainInstance {
        declaration: symbols::SymbolHandle::from_arena_index(symbol),
        identity: SemanticDomainId(symbol),
    }))
}

pub(super) fn instance_with_arguments(
    context: &mut SideTableContext<'_>,
    definition: &DomainDefinition,
    machine: MachineId,
    arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    spec_type_arguments: &[u32],
) -> Checked<DomainInstance> {
    let arg_pairs: Vec<(
        syntax_trees::types::TypeReferenceHandle,
        Option<typed_trees::side_table::TypeId>,
    )> = context
        .syntax
        .type_references
        .type_reference_handles(arguments)
        .iter()
        .map(|&type_ref| (type_ref, None))
        .collect();
    instance_with_argument_refs(
        context,
        definition,
        machine,
        &arg_pairs,
        spec_type_arguments,
    )
}

pub(super) fn instance_with_argument_refs(
    context: &mut SideTableContext<'_>,
    definition: &DomainDefinition,
    machine: MachineId,
    argument_handles: &[(
        syntax_trees::types::TypeReferenceHandle,
        Option<typed_trees::side_table::TypeId>,
    )],
    spec_type_arguments: &[u32],
) -> Checked<DomainInstance> {
    let parameters = context
        .syntax
        .items
        .type_parameters(definition.type_parameters);
    let generic_type_or_value_only = is_generic_type_or_value_domain(context, definition);
    if (!generic_type_or_value_only
        && (!definition.type_parameters.is_empty() || !definition.index_arguments.is_empty()))
        || domain_policy_plan(context, definition).is_none()
    {
        return Err(unsupported(machine));
    }
    let symbol = domain_symbol(context, definition).ok_or_else(|| unsupported(machine))?;
    if generic_type_domain_matches(context, definition, argument_handles.len()) {
        use application_identity::type_identity::encoding::{atom, compound};
        use application_identity::type_identity::vocabulary::{ConstraintForm, Label, TypeForm};
        use typed_trees::side_table::{TypeId, TypeKind};
        let index_refs = context
            .syntax
            .type_references
            .type_reference_handles(definition.index_arguments);
        let effective_parameters: Vec<&syntax_trees::item::TypeParameter> =
            if !index_refs.is_empty() {
                index_refs
                    .iter()
                    .enumerate()
                    .map(|(ordinal, &index_ref)| {
                        if let TypeReferenceNode::Named(name) =
                            context.syntax.type_references.type_reference(index_ref)
                            && let Some(found) = parameters.iter().find(|param| {
                                param.name.as_str(context.syntax) == name.as_str(context.syntax)
                            })
                        {
                            found
                        } else {
                            &parameters[ordinal]
                        }
                    })
                    .collect()
            } else {
                parameters.iter().collect()
            };
        let mut canonical_arguments = Vec::with_capacity(argument_handles.len());
        let mut labels = Vec::with_capacity(argument_handles.len());
        let mut argument_identities = Vec::with_capacity(argument_handles.len());
        let tparams_span = context
            .active_type_parameters
            .filter(|span| !span.is_empty())
            .or_else(|| {
                let plan = context.machine_plan(machine)?;
                context
                    .machine_decl(plan.source)
                    .map(|decl| context.effective_machine_type_parameters(Some(plan.source), decl))
                    .filter(|span| !span.is_empty())
            });
        for (&(arg_ref, explicit_ty), param) in
            argument_handles.iter().zip(effective_parameters.iter())
        {
            if matches!(
                param.kind,
                syntax_trees::item::TypeParameterKind::Value { .. }
            ) {
                canonical_arguments.push(super::context::CanonicalGenericArg::ValueIndex);
                labels.push(param.name.as_str(context.syntax).to_owned());
                argument_identities.push(compound(
                    TypeForm::Named,
                    [atom(Label::Name, "value_index")],
                ));
                continue;
            }
            let raw_type = if let Some(ty) = explicit_ty {
                ty.raw()
            } else if let Some(arg_ty) = context.type_reference_type(arg_ref) {
                arg_ty.raw()
            } else {
                let sym = context.resolved.type_symbol(context.dense_index, arg_ref);
                let named_str = match context.syntax.type_references.type_reference(arg_ref) {
                    TypeReferenceNode::Named(ident) => Some(ident.as_str(context.syntax)),
                    _ => None,
                };
                if let Some(param_position) = tparams_span.and_then(|span| {
                    context
                        .syntax
                        .items
                        .type_parameters(span)
                        .iter()
                        .position(|param| {
                            sym.is_some_and(|symbol| {
                                context.resolved.parameter_symbol(param.name.source_span())
                                    == Some(symbol)
                            }) || named_str
                                .is_some_and(|name| param.name.as_str(context.syntax) == name)
                        })
                }) && let Some(&concrete) = spec_type_arguments.get(param_position)
                {
                    concrete
                } else if let Some(sym) = sym {
                    (1..=context.typed.type_pool.len() as u32)
                        .find(|&id| {
                            TypeId::new(id)
                                .and_then(|ty| context.typed.type_pool.row(ty))
                                .is_some_and(|row| {
                                    row.kind == TypeKind::Data && row.data_first == sym.raw()
                                })
                        })
                        .ok_or_else(|| unsupported(machine))?
                } else {
                    return Err(unsupported(machine));
                }
            };
            let (canonical, _) = context.canonicalize_generic_arg(raw_type, spec_type_arguments, 0);
            let scalar = match &canonical {
                super::context::CanonicalGenericArg::Raw(raw) => {
                    TypeId::new(*raw).and_then(|ty| context.typed.type_pool.scalar_name(ty))
                }
                _ => None,
            };
            let mut label = scalar
                .or_else(|| context.nominal_index_label(&canonical))
                .unwrap_or_else(|| format!("{canonical:?}"));
            let mut identity = match &canonical {
                super::context::CanonicalGenericArg::Witness(record) => context
                    .records
                    .get(*record)
                    .ok_or_else(|| unsupported(machine))?
                    .identity
                    .as_ref()
                    .to_owned(),
                super::context::CanonicalGenericArg::ConstU64(const_val) => {
                    compound(TypeForm::Named, [atom(Label::Name, &const_val.to_string())])
                }
                super::context::CanonicalGenericArg::ConstBool(flag) => compound(
                    TypeForm::Named,
                    [atom(Label::Name, if *flag { "true" } else { "false" })],
                ),
                super::context::CanonicalGenericArg::Raw(resolved_raw) => {
                    if let Some(const_val) = context.resolve_raw_const_arg_u64(*resolved_raw) {
                        compound(TypeForm::Named, [atom(Label::Name, &const_val.to_string())])
                    } else if let Some(resolved_ty) = TypeId::new(*resolved_raw)
                        && let Some(arg_row) = context.typed.type_pool.row(resolved_ty)
                    {
                        match arg_row.kind {
                            TypeKind::GenericParam => {
                                if let Some(witness_id) = context
                                    .active_some_witness_for_param(arg_row.data_second as usize)
                                    .or_else(|| {
                                        context.some_witness_for_owner_param(
                                            arg_row.data_first,
                                            arg_row.data_second as usize,
                                        )
                                    })
                                    && let Some(witness_rec) = context.records.get(witness_id)
                                {
                                    witness_rec.identity.as_ref().to_owned()
                                } else {
                                    compound(
                                        TypeForm::Named,
                                        [atom(Label::Name, &format!("#{resolved_raw}"))],
                                    )
                                }
                            }
                            TypeKind::Data => {
                                if let Some(rec_id) = context.record_for_symbol(arg_row.data_first)
                                    && let Some(rec) = context.records.get(rec_id)
                                {
                                    if rec.identity.starts_with("named(")
                                        || rec.identity.starts_with("generic(")
                                    {
                                        rec.identity.as_ref().to_owned()
                                    } else {
                                        compound(
                                            TypeForm::Named,
                                            [atom(Label::Name, &rec.identity)],
                                        )
                                    }
                                } else {
                                    let fallback = context
                                        .nominal_index_label(&canonical)
                                        .map(|name| format!("{name}@{}", arg_row.data_first))
                                        .unwrap_or_else(|| format!("#{resolved_raw}"));
                                    compound(TypeForm::Named, [atom(Label::Name, &fallback)])
                                }
                            }
                            TypeKind::GenericInstance => {
                                if let Some(rec_id) = context.record_for_type(resolved_ty)
                                    && let Some(rec) = context.records.get(rec_id)
                                    && rec.identity.starts_with("generic(")
                                {
                                    rec.identity.as_ref().to_owned()
                                } else {
                                    let fallback = context
                                        .nominal_index_label(&canonical)
                                        .unwrap_or_else(|| format!("#{resolved_raw}"));
                                    compound(TypeForm::Named, [atom(Label::Name, &fallback)])
                                }
                            }
                            _ => {
                                if let Some(scalar_name) =
                                    context.typed.type_pool.scalar_name(resolved_ty)
                                {
                                    compound(TypeForm::Named, [atom(Label::Name, &scalar_name)])
                                } else {
                                    let fallback = context
                                        .nominal_index_label(&canonical)
                                        .unwrap_or_else(|| format!("#{resolved_raw}"));
                                    compound(TypeForm::Named, [atom(Label::Name, &fallback)])
                                }
                            }
                        }
                    } else {
                        let fallback = context
                            .nominal_index_label(&canonical)
                            .unwrap_or_else(|| format!("#{resolved_raw}"));
                        compound(TypeForm::Named, [atom(Label::Name, &fallback)])
                    }
                }
                _ => {
                    let fallback = context
                        .nominal_index_label(&canonical)
                        .unwrap_or_else(|| format!("{canonical:?}"));
                    compound(TypeForm::Named, [atom(Label::Name, &fallback)])
                }
            };
            // The type pool erases placement domains. Include them in the
            // same application identity used for lookup and publication,
            // unwrapping transparent non-generic type aliases along the way.
            let mut actual = context
                .active_spec_arg_ref_for_type_reference(arg_ref)
                .map_or(arg_ref, |(_, reference)| reference);
            let mut qualifiers = Vec::new();
            for _ in 0..16 {
                if !actual.is_valid() {
                    break;
                }
                match context.syntax.type_references.type_reference(actual) {
                    TypeReferenceNode::Named(alias_ident) => {
                        let expanded = context.alias_target(actual, alias_ident);
                        if let Some(next) = expanded
                            && next != actual
                        {
                            actual = next;
                            continue;
                        }
                        break;
                    }
                    TypeReferenceNode::Constrained {
                        base_type,
                        constraints,
                    } => {
                        for (ordinal, constraint) in context
                            .syntax
                            .type_references
                            .constraints(*constraints)
                            .iter()
                            .enumerate()
                        {
                            if !constraint.arguments.is_empty() {
                                return Err(unsupported(machine));
                            }
                            let domain = context
                                .constraint_definition(actual, ordinal)
                                .ok_or_else(|| unsupported(machine))?;
                            let symbol = domain_symbol(context, domain)
                                .ok_or_else(|| unsupported(machine))?;
                            let name = super::contracts::format_domain_qualified_name(
                                context.syntax,
                                domain,
                            );
                            let encoded = compound(
                                ConstraintForm::DeclaredDomain,
                                [atom(Label::Name, &format!("{name}@{symbol}"))],
                            );
                            qualifiers.push((encoded, name));
                        }
                        actual = *base_type;
                        continue;
                    }
                    _ => break,
                }
            }
            if !qualifiers.is_empty() {
                qualifiers.sort_unstable();
                qualifiers.dedup();
                for (index, (_, name)) in qualifiers.iter().enumerate() {
                    label.push_str(if index == 0 { " in " } else { " & " });
                    label.push_str(name);
                }
                identity = compound(
                    TypeForm::Constrained,
                    std::iter::once(identity)
                        .chain(qualifiers.into_iter().map(|(encoded, _)| encoded)),
                );
            }
            canonical_arguments.push(canonical);
            labels.push(label);
            argument_identities.push(identity);
        }
        let declaration = symbols::SymbolHandle::from_parts(symbol, 2);
        if let Some(position) =
            context
                .generic_access_domains
                .iter()
                .position(|(sym, args, _, ids)| {
                    *sym == symbol
                        && args.as_ref() == canonical_arguments.as_slice()
                        && ids.len() == argument_identities.len()
                        && ids
                            .iter()
                            .zip(argument_identities.iter())
                            .all(|(lhs, rhs)| lhs.as_ref() == rhs.as_str())
                })
        {
            return Ok(DomainInstance {
                declaration,
                identity: SemanticDomainId(position as u32 + 1),
            });
        }
        let identity = u32::try_from(context.generic_access_domains.len() + 1)
            .map_err(|_| unsupported(machine))?;
        context.generic_access_domains.push((
            symbol,
            std::sync::Arc::from(canonical_arguments),
            std::sync::Arc::from(format!("<{}>", labels.join(", "))),
            argument_identities
                .into_iter()
                .map(std::sync::Arc::from)
                .collect(),
        ));
        return Ok(DomainInstance {
            declaration,
            identity: SemanticDomainId(identity),
        });
    }
    Ok(DomainInstance {
        declaration: symbols::SymbolHandle::from_arena_index(symbol),
        identity: SemanticDomainId(symbol),
    })
}

pub(super) fn domain_symbol(
    context: &SideTableContext<'_>,
    definition: &DomainDefinition,
) -> Option<u32> {
    context
        .domain_items
        .iter()
        .find_map(|&(symbol, _, handle)| {
            let Item::Domain(candidate) = context.syntax.items.item(handle) else {
                return None;
            };
            (symbol != 0 && std::ptr::eq(candidate, definition)).then_some(symbol)
        })
}

pub(super) fn has_no_issuers(context: &SideTableContext<'_>, domain: DomainInstance) -> bool {
    let Some(handle) = context.item_for_symbol(domain.declaration.arena_index()) else {
        return false;
    };
    matches!(context.syntax.items.item(handle), Item::Domain(definition)
        if definition.access_policy.as_deref().is_some_and(|policy|
            matches!(super::views::policy_plan(context, policy), Some(ref plan) if matches!(plan.issuance, Issuance::Only(ref operands) if operands.is_empty()))))
}

/// The admission of a boundary call establishes its routed result (at bare
/// `result`, a selected case payload, or an `[erased]` field of `result` or of
/// a selected case payload per `authority.md`). The provider still owes every
/// predicate and any membership not established by this exact crossing. Keep
/// the public guarantee on the boundary itself.
pub(super) fn separate_boundary_grants(
    context: &SideTableContext<'_>,
    domains: &[IssuedDomain],
    signatures: &mut arena::IdTable<MachineId, crate::body::Signature>,
) -> Checked<()> {
    use crate::body::{RuntimeMembershipSubject, StorageShape};
    use semantic_vocabulary::CanonicalStructuralPathSegment as Segment;
    let record_of = |value_type: ValueType| match value_type {
        ValueType::Record(record_id, ..) => Some(record_id),
        _ => None,
    };
    let authorized_result_path = |root_record: semantic_vocabulary::StructuralTypeId,
                                  path: &[Segment],
                                  subject_carrier: semantic_vocabulary::StructuralTypeId,
                                  domain_carrier: ValueType|
     -> bool {
        if record_of(domain_carrier) != Some(subject_carrier) {
            return false;
        }
        if path.is_empty() {
            return true;
        }
        let mut current = root_record;
        let mut active_case = None;
        let mut saw_case = false;
        let mut ended_at_erased = false;
        for step in path {
            let Some(record) = context.records.get(current) else {
                return false;
            };
            match (step, &record.shape) {
                (Segment::Case(case_id), StorageShape::Sum(cases))
                    if cases.iter().any(|candidate| candidate.id == *case_id) =>
                {
                    active_case = Some(*case_id);
                    saw_case = true;
                    ended_at_erased = false;
                }
                (Segment::Field(field_id), shape) => {
                    let fields = match (active_case, shape) {
                        (Some(case_id), StorageShape::Sum(cases)) => cases
                            .iter()
                            .find(|candidate| candidate.id == case_id)
                            .map(|candidate| candidate.fields.as_ref()),
                        (None, StorageShape::Record(fields)) => Some(fields.as_ref()),
                        _ => None,
                    };
                    let Some(field) = fields
                        .and_then(|list| list.iter().find(|candidate| candidate.id == *field_id))
                    else {
                        return false;
                    };
                    let Some(next) = record_of(field.value_type) else {
                        return false;
                    };
                    ended_at_erased = context
                        .erased_structural_fields
                        .get(current.get())
                        .is_some_and(|list| list.contains(field_id));
                    current = next;
                    active_case = None;
                }
                _ => return false,
            }
        }
        current == subject_carrier && (ended_at_erased || saw_case)
    };
    for domain in domains {
        for route in &domain.routes {
            if !matches!(route.kind, RouteKind::Requirement { boundary: true }) {
                continue;
            }
            for &body in &route.bodies {
                let signature = signatures.get_mut(body).ok_or_else(|| unsupported(body))?;
                let result = signature.structural_result_place();
                let result_record = signature.result.and_then(record_of);
                let keep = |fact: &crate::body::RuntimeMembership| {
                    fact.domain != domain.instance
                        || !matches!(
                            &fact.subject,
                            RuntimeMembershipSubject::Structural {
                                root,
                                path,
                                carrier,
                                version: semantic_vocabulary::ContentPlaceVersion::Current,
                            } if Some(*root) == result
                                && result_record.is_some_and(|root_record| {
                                    authorized_result_path(
                                        root_record,
                                        path,
                                        *carrier,
                                        domain.carrier,
                                    )
                                })
                        )
                };
                if !signature.membership_ensures.iter().all(keep) {
                    signature.membership_ensures = signature
                        .membership_ensures
                        .iter()
                        .filter(|fact| keep(fact))
                        .cloned()
                        .collect();
                }
            }
        }
    }
    Ok(())
}

pub(super) fn declarations(
    context: &mut SideTableContext<'_>,
    signatures: &arena::IdTable<MachineId, crate::body::Signature>,
    machine: MachineId,
) -> Checked<Vec<IssuedDomain>> {
    fn projections(
        term: &crate::body::ProjectedContent,
        used: &mut Vec<(DomainInstance, Option<ValueType>)>,
    ) {
        use crate::body::ProjectedContent;
        match term {
            ProjectedContent::Projection {
                domain, carrier, ..
            } => used.push((*domain, Some(ValueType::record(*carrier)))),
            ProjectedContent::Separate(terms) => {
                for nested in terms.iter() {
                    projections(nested, used)
                }
            }
        }
    }
    let mut domains = Vec::new();
    let syntax = context.syntax;
    let mut used = std::mem::take(&mut context.issued_domains);
    for signature in signatures.iter().map(|(_, signature)| signature).chain(
        context
            .boundaries
            .rows
            .iter()
            .map(|(_, row)| &row.signature),
    ) {
        used.extend(
            signature
                .membership_requires
                .iter()
                .chain(signature.membership_ensures.iter())
                .chain(signature.termination_premises.iter())
                .map(|fact| {
                    let carrier = match &fact.subject {
                        crate::body::RuntimeMembershipSubject::Structural { carrier, .. } => {
                            Some(ValueType::record(*carrier))
                        }
                        crate::body::RuntimeMembershipSubject::Scalar(_) => None,
                    };
                    (fact.domain, carrier)
                }),
        );
        for equation in signature.content_ensures.iter() {
            projections(&equation.left, &mut used);
            projections(&equation.right, &mut used);
        }
    }
    used.sort_unstable_by_key(|(domain, carrier)| {
        let carrier_key = match carrier {
            Some(ValueType::Record(record, _, _)) => record.get(),
            _ => 0,
        };
        (
            domain.declaration.arena_index(),
            domain.declaration.generation(),
            domain.identity.0,
            carrier_key,
        )
    });
    used.dedup_by(|left, right| {
        left.0 == right.0
            && match (&left.1, &right.1) {
                (Some(ValueType::Record(l, _, _)), Some(ValueType::Record(r, _, _))) => l == r,
                (None, None) => true,
                (Some(l), Some(r)) => {
                    !matches!(l, ValueType::Record(..)) && !matches!(r, ValueType::Record(..))
                }
                _ => false,
            }
    });
    let mut entries: Vec<(
        DomainInstance,
        Option<semantic_vocabulary::StructuralTypeId>,
    )> = Vec::new();
    for (instance, carrier) in used {
        let handle = context
            .item_for_symbol(instance.declaration.arena_index())
            .ok_or_else(|| unsupported(machine))?;
        let Item::Domain(definition) = syntax.items.item(handle) else {
            return Err(unsupported(machine));
        };
        let target_has_generic = context
            .type_reference_type(definition.target_type)
            .is_some_and(|target| context.type_contains_generic_param(target));
        let concrete_carrier = match carrier {
            Some(ValueType::Record(record, _, _)) => {
                match context.records.get(record).map(|row| &row.shape) {
                    Some(crate::body::StorageShape::Reference { referent, .. }) => Some(*referent),
                    _ => Some(record),
                }
            }
            _ => None,
        };
        if !target_has_generic {
            let target_record = context
                .type_reference_type(definition.target_type)
                .and_then(|target| context.lower_type(machine, target, &[]).ok().flatten())
                .and_then(|ty| match ty {
                    ValueType::Record(record, _, _) => Some(record),
                    _ => None,
                });
            if let Some(record) = concrete_carrier
                && target_record != Some(record)
            {
                entries.push((instance, Some(record)));
            } else {
                entries.push((instance, None));
            }
        } else if let Some(record) = concrete_carrier {
            entries.push((instance, Some(record)));
        }
    }
    entries.sort_unstable_by_key(|(domain, record)| {
        (
            domain.declaration.arena_index(),
            domain.declaration.generation(),
            domain.identity.0,
            record.map(semantic_vocabulary::StructuralTypeId::get),
        )
    });
    entries.dedup();
    type IssuerCacheEntry = (
        ExpressionHandle,
        Option<Vec<std::sync::Arc<str>>>,
        Option<Vec<Issuer>>,
    );
    let mut issuer_cache_entries: Vec<IssuerCacheEntry> = Vec::new();
    let mut issuer_cache_buckets: arena::FlatFnvMap<u64, Vec<usize>> = arena::FlatFnvMap::new();
    let hash_issuer_key = |route: ExpressionHandle, app: Option<&[std::sync::Arc<str>]>| -> u64 {
        let mut h = 0xcbf29ce484222325u64;
        let mut mix = |v: u64| {
            h ^= v;
            h = h.wrapping_mul(0x100000001b3);
        };
        mix(u64::from(route.arena_index()));
        mix(u64::from(route.generation()));
        if let Some(slice) = app {
            mix(slice.len() as u64 + 1);
            for item in slice {
                for &b in item.as_bytes() {
                    mix(u64::from(b));
                }
                mix(0xff);
            }
        } else {
            mix(0);
        }
        h
    };
    for (instance, concrete_record) in entries {
        let handle = context
            .item_for_symbol(instance.declaration.arena_index())
            .ok_or_else(|| unsupported(machine))?;
        let Item::Domain(definition) = syntax.items.item(handle) else {
            return Err(unsupported(machine));
        };
        let plan = domain_policy_plan(context, definition).ok_or_else(|| unsupported(machine))?;
        let (restricted, operands) = match plan.issuance {
            Issuance::Only(routes) => (true, routes),
            Issuance::Unrestricted => (false, Vec::new()),
        };
        let mut name = super::contracts::format_domain_qualified_name(syntax, definition);
        let mut application_index = None;
        if instance.declaration.generation() == 2
            && let Some((_, _, _, arg_identities)) = context
                .generic_access_domains
                .get(instance.identity.0.saturating_sub(1) as usize)
        {
            use application_identity::type_identity::encoding::{atom, compound};
            use application_identity::type_identity::vocabulary::{Label, TypeForm};
            application_index = Some(instance.identity.0.saturating_sub(1) as usize);
            let mut parts = Vec::with_capacity(1 + arg_identities.len());
            parts.push(atom(Label::Name, &name));
            parts.extend(arg_identities.iter().map(|id| id.as_ref().to_owned()));
            name = compound(TypeForm::Generic, parts);
        }
        let carrier = if let Some(record) = concrete_record {
            if let Some(record_row) = context.records.get(record) {
                name = terminal_psi::StructuralDomainDeclaration::carrier_qualified_identity(
                    &name,
                    &record_row.identity,
                );
            }
            ValueType::record(record)
        } else {
            let target = context
                .type_reference_type(definition.target_type)
                .ok_or_else(|| unsupported(machine))?;
            context
                .lower_type(machine, target, &[])?
                .ok_or_else(|| unsupported(machine))?
        };
        let mut predicate_carrier = carrier;
        {
            let mut ancestor = definition;
            let mut ancestor_qual = predicate_carrier.qualification();
            while let Some(parent) = refinement_parent(context, machine, ancestor)? {
                for parent_domain in declared_domains(context, machine, parent)?.members() {
                    if !ancestor_qual.domains.contains(parent_domain) {
                        ancestor_qual.domains = ancestor_qual
                            .domains
                            .with(parent_domain)
                            .ok_or_else(|| unsupported(machine))?;
                    }
                }
                ancestor = parent;
            }
            if let Some(qualified_carrier) = predicate_carrier.qualified(ancestor_qual) {
                predicate_carrier = qualified_carrier;
            }
        }
        let predicate = if let Some(index) = application_index
            && !definition.facts.is_empty()
            && let ValueType::Record(record, ..) = predicate_carrier
        {
            let (owner, arguments, _, _) = &context.generic_access_domains[index];
            if *owner != instance.declaration.arena_index()
                || !generic_type_domain_matches(context, definition, arguments.len())
            {
                return Err(unsupported(machine));
            }
            super::contracts::applied_record_predicate(
                context,
                machine,
                definition,
                record,
                predicate_carrier,
                arguments,
            )?
        } else {
            super::contracts::domain_predicate(context, machine, definition, predicate_carrier)?
        };
        let application =
            application_index.map(|index| context.generic_access_domains[index].3.as_ref());
        let mut lookup_issuer = |route: ExpressionHandle| -> Option<Vec<Issuer>> {
            let h = hash_issuer_key(route, application);
            if let Some(bucket) = issuer_cache_buckets.get(h) {
                for &idx in bucket {
                    let (cached_route, cached_app, cached_res) = &issuer_cache_entries[idx];
                    if *cached_route == route && cached_app.as_deref() == application {
                        return cached_res.clone();
                    }
                }
            }
            let computed = issuer(context, route, application);
            let new_idx = issuer_cache_entries.len();
            issuer_cache_entries.push((
                route,
                application.map(|slice| slice.to_vec()),
                computed.clone(),
            ));
            if let Some(bucket) = issuer_cache_buckets.get_mut(h) {
                bucket.push(new_idx);
            } else {
                issuer_cache_buckets.insert(h, vec![new_idx]);
            }
            computed
        };
        let mut issuers = |routes: Vec<ExpressionHandle>| -> Checked<Vec<Issuer>> {
            let mut resolved = Vec::new();
            for route in routes {
                let entries = lookup_issuer(route).ok_or_else(|| unsupported(machine))?;
                resolved.extend(entries);
            }
            Ok(resolved)
        };
        let routes = issuers(operands)?;
        let target = context
            .resolved
            .type_symbol(context.dense_index, definition.target_type)
            .map(|symbol| symbol.raw());
        let mut lower_rules =
            |rules: Vec<(PolicyRegion, Vec<ExpressionHandle>)>| -> Checked<Vec<AccessRule>> {
                rules
                    .into_iter()
                    .map(|(region, callers)| {
                        if let PolicyRegion::Field { ref owner, .. } = region
                            && Some(*owner) != target
                        {
                            return Err(unsupported(machine));
                        }
                        let callers = issuers(callers)?;
                        Ok(AccessRule { region, callers })
                    })
                    .collect()
            };
        // Ordinary storage supplies stable operations. External and atomic
        // observations still require a separately established backing.
        if plan.observations.iter().any(|(_, demand)| {
            !matches!(
                demand,
                None | Some((access_vocabulary::ObservationDemand::Stable { .. }, _))
            )
        }) {
            return Err(crate::reject(
                machine,
                crate::SourceOrigin::of(definition.name.source_span()),
                "domain access policy declares a field observation requiring backing supply",
            ));
        }
        let readers = lower_rules(plan.readers)?;
        let writers = lower_rules(plan.writers)?;
        let mut consumers = Vec::with_capacity(plan.consumers.len());
        for group in plan.consumers {
            consumers.push(issuers(group)?);
        }
        let auto_cleanup = if let Some(cleanup_expr) = plan.auto_cleanup {
            if let Some(sources) = context.sources
                && let Some(domain_file) = sources.file_at(definition.name.source_span())
                && let Some(carrier_symbol) = target
                && let Some(carrier_item) = context.item_for_symbol(carrier_symbol)
                && let Some(carrier_span) = match syntax.items.item(carrier_item) {
                    Item::Data(data) => Some(data.name.source_span()),
                    Item::Domain(domain) => Some(domain.name.source_span()),
                    Item::TypeAlias(alias) => Some(alias.name.source_span()),
                    Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Use(_)
                    | Item::Machine(_)
                    | Item::Trait(_) => None,
                }
                && let Some(carrier_file) = sources.file_at(carrier_span)
                && domain_file.package_identity != carrier_file.package_identity
            {
                return Err(crate::reject(
                    machine,
                    crate::SourceOrigin::of(definition.name.source_span()),
                    "auto_cleanup may only be selected by the carrier's owning package",
                ));
            }
            let mut entries = lookup_issuer(cleanup_expr).ok_or_else(|| unsupported(machine))?;
            if entries.len() != 1 {
                return Err(unsupported(machine));
            }
            let cleanup = entries.remove(0);
            if consumers.is_empty()
                || !consumers.iter().all(|row| {
                    row.iter().any(|entry| {
                        entry.name == cleanup.name && entry.declaration == cleanup.declaration
                    })
                })
            {
                return Err(crate::reject(
                    machine,
                    crate::SourceOrigin::of(definition.name.source_span()),
                    "auto_cleanup requires an explicit allow_consumers rule authorizing the cleanup machine",
                ));
            }
            Some(cleanup)
        } else {
            None
        };
        let observations = plan
            .observations
            .into_iter()
            .map(|(region, demand)| {
                if let PolicyRegion::Field { ref owner, .. } = region
                    && Some(*owner) != target
                {
                    return Err(unsupported(machine));
                }
                Ok(AccessObservation { region, demand })
            })
            .collect::<Checked<Vec<_>>>()?;
        let content = super::contracts::content::projection(
            context,
            definition,
            concrete_record.or(match carrier {
                ValueType::Record(record_id, ..) => Some(record_id),
                _ => None,
            }),
            machine,
        )?;
        domains.push(IssuedDomain {
            instance,
            name: std::sync::Arc::from(name),
            carrier,
            predicate,
            routes,
            restricted,
            readers,
            writers,
            consumers,
            auto_cleanup,
            observations,
            content,
        });
    }
    Ok(domains)
}

// A carrier can select one of several declarations with the same qualified
// spelling. Preserve that selection through issuance and alias expansion.
pub(super) fn declared_domains(
    context: &SideTableContext<'_>,
    machine: MachineId,
    definition: &DomainDefinition,
) -> Checked<crate::body::DomainSet> {
    let mut set = crate::body::DomainSet::EMPTY;
    if let Some(alias) = &definition.alias {
        for constituent in &alias.constituents {
            let path = context.syntax.items.identifier_path_members(*constituent);
            if path.is_empty() {
                return Err(unsupported(machine));
            }
            let name = path
                .iter()
                .map(|segment| segment.as_str(context.syntax))
                .collect::<Vec<_>>()
                .join("::");
            let target = context
                .domain_for_type(&name, context.type_reference_type(definition.target_type))
                .ok_or_else(|| unsupported(machine))?;
            if target.alias.is_some() {
                return Err(unsupported(machine));
            }
            let mut ancestor = Some(target);
            while let Some(current) = ancestor {
                if needs_membership(context, current) {
                    set = set
                        .with(instance(context, current, machine)?)
                        .ok_or_else(|| unsupported(machine))?;
                }
                ancestor = refinement_parent(context, machine, current)?;
            }
        }
    } else {
        let mut ancestor = Some(definition);
        while let Some(current) = ancestor {
            if needs_membership(context, current) {
                set = set
                    .with(instance(context, current, machine)?)
                    .ok_or_else(|| unsupported(machine))?;
            }
            ancestor = refinement_parent(context, machine, current)?;
        }
    }
    Ok(set)
}

pub(super) fn lookup_declared_domains_with_arguments_read_only(
    context: &SideTableContext<'_>,
    machine: MachineId,
    definition: &DomainDefinition,
    arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
) -> Checked<Option<crate::body::DomainSet>> {
    let mut set = crate::body::DomainSet::EMPTY;
    if let Some(alias) = &definition.alias {
        for constituent in &alias.constituents {
            let path = context.syntax.items.identifier_path_members(*constituent);
            if path.is_empty() {
                return Err(unsupported(machine));
            }
            let name = path
                .iter()
                .map(|segment| segment.as_str(context.syntax))
                .collect::<Vec<_>>()
                .join("::");
            let target = context
                .domain_for_type(&name, context.type_reference_type(definition.target_type))
                .ok_or_else(|| unsupported(machine))?;
            if target.alias.is_some() {
                return Err(unsupported(machine));
            }
            let mut ancestor = Some(target);
            while let Some(current) = ancestor {
                if needs_membership(context, current) {
                    let Some(domain) = lookup_instance_with_arguments_read_only(
                        context,
                        current,
                        machine,
                        arena::HandleSpan::empty(),
                    )?
                    else {
                        return Ok(None);
                    };
                    set = set.with(domain).ok_or_else(|| unsupported(machine))?;
                }
                ancestor = refinement_parent(context, machine, current)?;
            }
        }
    } else if needs_membership(context, definition) {
        let Some(domain) =
            lookup_instance_with_arguments_read_only(context, definition, machine, arguments)?
        else {
            return Ok(None);
        };
        set = set.with(domain).ok_or_else(|| unsupported(machine))?;
    }
    Ok(Some(set))
}

pub(super) fn declared_domains_with_arguments(
    context: &mut SideTableContext<'_>,
    machine: MachineId,
    definition: &DomainDefinition,
    arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    spec_type_arguments: &[u32],
) -> Checked<crate::body::DomainSet> {
    let mut set = crate::body::DomainSet::EMPTY;
    if let Some(alias) = &definition.alias {
        for constituent in &alias.constituents {
            let path = context.syntax.items.identifier_path_members(*constituent);
            if path.is_empty() {
                return Err(unsupported(machine));
            }
            let name = path
                .iter()
                .map(|segment| segment.as_str(context.syntax))
                .collect::<Vec<_>>()
                .join("::");
            let target = context
                .domain_for_type(&name, context.type_reference_type(definition.target_type))
                .ok_or_else(|| unsupported(machine))?;
            if target.alias.is_some() {
                return Err(unsupported(machine));
            }
            let mut ancestor = Some(target);
            while let Some(current) = ancestor {
                if needs_membership(context, current) {
                    set = set
                        .with(instance_with_arguments(
                            context,
                            current,
                            machine,
                            arena::HandleSpan::empty(),
                            &[],
                        )?)
                        .ok_or_else(|| unsupported(machine))?;
                }
                ancestor = refinement_parent(context, machine, current)?;
            }
        }
    } else if needs_membership(context, definition) {
        set = set
            .with(instance_with_arguments(
                context,
                definition,
                machine,
                arguments,
                spec_type_arguments,
            )?)
            .ok_or_else(|| unsupported(machine))?;
    }
    Ok(set)
}

/// The parser puts a generated self-membership first in a refinement.
/// Authored membership predicates must still go through ordinary proof lowering.
pub(super) fn refinement_parent<'syntax>(
    context: &SideTableContext<'syntax>,
    machine: MachineId,
    definition: &DomainDefinition,
) -> Checked<Option<&'syntax DomainDefinition>> {
    let syntax = context.syntax;
    let Some(syntax_trees::item::ProofFact::Membership(fact)) =
        syntax.items.proof_facts(definition.facts).first()
    else {
        return Ok(None);
    };
    let ExpressionNode::Name {
        members,
        application: None,
    } = syntax.expressions.expression(fact.value)
    else {
        return Ok(None);
    };
    let [subject] = syntax.expressions.identifier_path_members(*members) else {
        return Ok(None);
    };
    if subject.source_span() != Default::default() || subject.as_str(syntax) != "self" {
        return Ok(None);
    }
    let path = syntax.items.identifier_path_members(fact.domain);
    let carrier = context
        .type_reference_type(definition.target_type)
        .ok_or_else(|| unsupported(machine))?;
    let member = path.last().ok_or_else(|| unsupported(machine))?;
    let symbol = context
        .proof_symbol(member.source_span())
        .ok_or_else(|| unsupported(machine))?;
    let handle = context
        .item_for_symbol(symbol.raw())
        .ok_or_else(|| unsupported(machine))?;
    let Item::Domain(parent) = syntax.items.item(handle) else {
        return Err(unsupported(machine));
    };
    if parent.name.source_span().source_id != definition.name.source_span().source_id
        || context.type_reference_type(parent.target_type) != Some(carrier)
    {
        return Err(unsupported(machine));
    }
    Ok(Some(parent))
}

fn validate_domain_set_policies(
    context: &SideTableContext<'_>,
    machine: MachineId,
    set: crate::body::DomainSet,
) -> Checked<crate::body::DomainSet> {
    if set.is_empty() {
        return Ok(set);
    }
    // Imported records are attempted before the callable roster is built.
    // Refuse an unresolved policy before retaining its instance from a
    // discarded layout. Publication binds the final selected bodies.
    for domain in set.members() {
        let handle = context
            .item_for_symbol(domain.declaration.arena_index())
            .ok_or_else(|| unsupported(machine))?;
        let Item::Domain(definition) = context.syntax.items.item(handle) else {
            return Err(unsupported(machine));
        };
        if let Some(plan) = domain_policy_plan(context, definition) {
            let invalid_issuance = matches!(plan.issuance, Issuance::Only(ref routes) if routes
                .iter()
                .any(|&route| !issuer_resolves(context, route)));
            let invalid_rules = plan
                .readers
                .into_iter()
                .chain(plan.writers)
                .flat_map(|(_, callers)| callers)
                .any(|route| !issuer_resolves(context, route));
            if invalid_issuance || invalid_rules {
                return Err(unsupported(machine));
            }
        }
    }
    Ok(set)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lookup_application_for_definition_read_only(
    context: &SideTableContext<'_>,
    machine: MachineId,
    definition: &DomainDefinition,
    carrier: Option<ValueType>,
    include_ancestors: bool,
    arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    _spec_type_arguments: &[u32],
    active_type_parameters: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    active_spec_type_arg_refs: &[syntax_trees::types::TypeReferenceHandle],
    issued_out: &mut Vec<(crate::body::DomainInstance, Option<ValueType>)>,
) -> Checked<Option<crate::body::DomainSet>> {
    let Some(mut set) =
        lookup_declared_domains_with_arguments_read_only(context, machine, definition, arguments)?
    else {
        return Ok(None);
    };
    if include_ancestors {
        let mut current = definition;
        while let Some(parent) = refinement_parent(context, machine, current)? {
            let Some(parent_domains) = lookup_declared_domains_with_arguments_read_only(
                context,
                machine,
                parent,
                arena::HandleSpan::empty(),
            )?
            else {
                return Ok(None);
            };
            for domain in parent_domains.members() {
                if !set.contains(domain) {
                    set = set.with(domain).ok_or_else(|| unsupported(machine))?;
                }
            }
            current = parent;
        }
    }
    set = validate_domain_set_policies(context, machine, set)?;
    if set.is_empty() {
        return Ok(Some(set));
    }
    let issued_before = issued_out.len();
    issued_out.extend(set.members().map(|domain| (domain, carrier)));
    if let Some(alias) = &definition.alias {
        let Some(ValueType::Record(record, ..)) = carrier else {
            issued_out.truncate(issued_before);
            return Err(unsupported(machine));
        };
        for constituent in &alias.constituents {
            let path = context.syntax.items.identifier_path_members(*constituent);
            let name = path
                .iter()
                .map(|part| part.as_str(context.syntax))
                .collect::<Vec<_>>()
                .join("::");
            let declaration = context
                .domain_for_type(&name, context.type_reference_type(definition.target_type))
                .ok_or_else(|| unsupported(machine))?;
            if !needs_membership(context, declaration) {
                let symbol = domain_symbol(context, declaration)
                    .and_then(symbol_resolved_trees::side_table::SymbolId::new)
                    .ok_or_else(|| unsupported(machine))?;
                let Some(marker_opt) = context.lookup_nominal_instance_read_only(
                    machine,
                    record,
                    symbol,
                    arena::HandleSpan::empty(),
                    &[],
                    active_type_parameters,
                    active_spec_type_arg_refs,
                )?
                else {
                    issued_out.truncate(issued_before);
                    return Ok(None);
                };
                if let Some(marker) = marker_opt {
                    set = set.with(marker).ok_or_else(|| unsupported(machine))?;
                }
            }
        }
    }
    Ok(Some(set))
}

pub(super) fn application_for_definition(
    context: &mut SideTableContext<'_>,
    machine: MachineId,
    definition: &DomainDefinition,
    carrier: Option<ValueType>,
    include_ancestors: bool,
    arguments: arena::HandleSpan<syntax_trees::types::TypeReferenceHandle>,
    spec_type_arguments: &[u32],
) -> Checked<crate::body::DomainSet> {
    let mut set = declared_domains_with_arguments(
        context,
        machine,
        definition,
        arguments,
        spec_type_arguments,
    )?;
    // Removing a refinement removes only the named qualification. Adding it
    // also establishes each ancestor, including routed parent domains.
    if include_ancestors {
        let mut current = definition;
        while let Some(parent) = refinement_parent(context, machine, current)? {
            for domain in declared_domains_with_arguments(
                context,
                machine,
                parent,
                arena::HandleSpan::empty(),
                &[],
            )?
            .members()
            {
                if !set.contains(domain) {
                    set = set.with(domain).ok_or_else(|| unsupported(machine))?;
                }
            }
            current = parent;
        }
    }
    set = validate_domain_set_policies(context, machine, set)?;
    if set.is_empty() {
        return Ok(set);
    }
    context
        .issued_domains
        .extend(set.members().map(|domain| (domain, carrier)));
    if let Some(alias) = &definition.alias {
        let Some(ValueType::Record(record, ..)) = carrier else {
            return Err(unsupported(machine));
        };
        for constituent in &alias.constituents {
            let path = context.syntax.items.identifier_path_members(*constituent);
            let name = path
                .iter()
                .map(|part| part.as_str(context.syntax))
                .collect::<Vec<_>>()
                .join("::");
            let declaration = context
                .domain_for_type(&name, context.type_reference_type(definition.target_type))
                .ok_or_else(|| unsupported(machine))?;
            if !needs_membership(context, declaration)
                && let Some(marker) = context.nominal_instance(
                    machine,
                    record,
                    domain_symbol(context, declaration)
                        .and_then(symbol_resolved_trees::side_table::SymbolId::new)
                        .ok_or_else(|| unsupported(machine))?,
                    arena::HandleSpan::empty(),
                    &[],
                )?
            {
                set = set.with(marker).ok_or_else(|| unsupported(machine))?;
            }
        }
    }
    Ok(set)
}

pub(super) fn carrier_domain<'a>(
    context: &SideTableContext<'a>,
    carrier: ValueType,
    name: &str,
) -> Option<&'a DomainDefinition> {
    if let ValueType::Record(record, _, _) = carrier
        && let Some(owner) = context.record_metadata_for(record)?.owner
    {
        let mut matches = context
            .domain_items
            .iter()
            .filter_map(|(symbol, declared, item)| {
                let syntax_trees::declarations::Item::Domain(domain) =
                    context.syntax.items.item(*item)
                else {
                    return None;
                };
                let target = context.type_reference_type(domain.target_type)?;
                let pool = &context.typed.type_pool;
                let row = pool.row(pool.peel_references(target))?;
                if !matches!(
                    row.kind,
                    typed_trees::side_table::TypeKind::Data
                        | typed_trees::side_table::TypeKind::GenericInstance
                ) || row.data_first != owner.raw()
                {
                    return None;
                }
                (*declared == name || context.resolved.domain_named(*symbol, name))
                    .then_some(domain)
            });
        if let Some(domain) = matches.next() {
            return matches.next().is_none().then_some(domain);
        }
    }
    context.domain_definition_by_name(name)
}

pub(super) fn qualify(
    context: &mut SideTableContext<'_>,
    machine: MachineId,
    reference: syntax_trees::types::TypeReferenceHandle,
    value_type: ValueType,
    spec_type_arguments: &[u32],
) -> Checked<ValueType> {
    if !reference.is_valid() {
        return Ok(value_type);
    }
    let TypeReferenceNode::Constrained { constraints, .. } =
        context.syntax.type_references.type_reference(reference)
    else {
        return Ok(value_type);
    };
    let mut qualification = value_type.qualification();
    for (ordinal, constraint) in context
        .syntax
        .type_references
        .constraints(*constraints)
        .iter()
        .enumerate()
    {
        let raw_name = constraint.name.as_str(context.syntax);
        let lookup_name = raw_name
            .strip_prefix('|')
            .and_then(|rest| rest.split_once("|::").map(|(_, tail)| tail))
            .unwrap_or(raw_name);
        let Some(definition) = context
            .constraint_definition(reference, ordinal)
            .or_else(|| carrier_domain(context, value_type, lookup_name))
        else {
            continue;
        };
        if !constraint.arguments.is_empty()
            && needs_membership(context, definition)
            && !generic_type_domain_matches(context, definition, constraint.arguments.len())
        {
            return Err(unsupported(machine));
        }
        let set = application_for_definition(
            context,
            machine,
            definition,
            Some(value_type),
            true,
            constraint.arguments,
            spec_type_arguments,
        )?;
        for domain in set.members() {
            if !qualification.domains.contains(domain) {
                qualification.domains = qualification
                    .domains
                    .with(domain)
                    .ok_or_else(|| unsupported(machine))?;
            }
        }
    }
    if qualification == value_type.qualification() {
        return Ok(value_type);
    }
    value_type
        .qualified(qualification)
        .ok_or_else(|| unsupported(machine))
}
