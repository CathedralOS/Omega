//! Issuance-only domain policies. Keep the route and the carrier predicate
//! independent. An empty predicate never authorizes introduction of a domain.
use super::context::{MachineSource, SideTableContext};
use crate::body::{DomainInstance, ValueType};
use crate::{Unserved, refuse};
use semantic_vocabulary::{MachineId, Proposition, SemanticDomainId};
use syntax_trees::expression::{ExpressionHandle, ExpressionNode, StaticMachineArgument};
use syntax_trees::item::{DomainDefinition, Item};
use syntax_trees::types::TypeReferenceNode;
use terminal_check_tables::{Checked, Construct};

pub(crate) struct IssuedDomain {
    pub instance: DomainInstance,
    pub name: String,
    pub carrier: ValueType,
    pub routes: Vec<Issuer>,
    pub restricted: bool,
    pub predicate: Proposition,
    pub content: Option<super::contracts::content::Definition>,
}

pub(crate) struct Issuer {
    pub name: String,
    pub kind: RouteKind,
    pub bodies: Vec<MachineId>,
    pub schema: Option<Vec<u8>>,
}

pub(crate) enum RouteKind {
    Exact,
    Requirement { boundary: bool },
}

pub(super) fn unsupported(machine: MachineId) -> terminal_check_tables::Refusal {
    refuse(
        machine,
        Construct::Machine,
        Unserved::Contract("runtime contract membership governed by an access policy"),
    )
}

pub(super) fn library_member(
    context: &SideTableContext<'_>,
    path: &[syntax_trees::identifier::Identifier],
    module: &[&str],
    member: &str,
) -> bool {
    let syntax = context.syntax;
    let (alias, selected) = match path {
        [alias, selected] => (alias.as_str(syntax), selected.as_str(syntax)),
        [qualified] => {
            let Some(pair) = qualified.as_str(syntax).split_once("::") else {
                return false;
            };
            pair
        }
        _ => return false,
    };
    selected == member
        && syntax.root_items().any(|item| {
            let Item::Use(import) = item else {
                return false;
            };
            if import.span.source_id != path[0].source_span().source_id
                || import.alias.as_str(syntax) != alias.trim_matches('|')
            {
                return false;
            }
            // Core imports its sibling modules relative to the admitted
            // package root. A user's lookalike relative import grants nothing.
            let expected = match import.root.as_ref() {
                Some(root) if root.as_str(syntax) == "omega" => module,
                None if context
                    .sources
                    .and_then(|sources| sources.get(import.span.source_id))
                    .is_some_and(|file| {
                        file.origin == source_admission::SourceOrigin::Toolchain
                            && file.package_root.ends_with("core")
                    }) =>
                {
                    let Some(relative) = module.strip_prefix(&["language", "core"]) else {
                        return false;
                    };
                    relative
                }
                _ => return false,
            };
            syntax
                .items
                .identifier_path_members(import.components)
                .iter()
                .map(|part| part.as_str(syntax))
                .eq(expected.iter().copied())
        })
}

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

pub(super) enum Issuance {
    Unrestricted,
    Only(Vec<ExpressionHandle>),
}

fn routes(context: &SideTableContext<'_>, policy: &StaticMachineArgument) -> Option<Issuance> {
    let Some(application) = policy.application.as_ref() else {
        return super::views::issuer_plan(context, policy);
    };
    if application.member.is_valid() || !application.lifetime_arguments.is_empty() {
        return None;
    }
    let layout = &["language", "core", "memory", "layout"];
    match application.arguments.as_ref() {
        [route] if library_member(context, &policy.path, layout, "IssuedBy") => {
            Some(Issuance::Only(vec![argument_value(context, route)?]))
        }
        [count, list] if library_member(context, &policy.path, layout, "IssuedByAny") => {
            let count = count.const_literal.as_ref()?.value_u64()?;
            let expressions = &context.syntax.expressions;
            let ExpressionNode::ArrayLiteral(elements) =
                expressions.expression(argument_value(context, list)?)
            else {
                return None;
            };
            let values = expressions.expression_handles(*elements);
            (count == values.len() as u64 && !values.is_empty())
                .then(|| Issuance::Only(values.to_vec()))
        }
        _ => None,
    }
}

/// A qualified requirement must resolve to a unique admitted sibling module.
/// Never look up an imported issuer by its final machine name alone.
fn sibling_source(
    context: &SideTableContext<'_>,
    source: source_text::SourceId,
    alias: &str,
) -> Option<source_text::SourceId> {
    let sources = context.sources?;
    let importer = sources.get(source)?;
    let syntax = context.syntax;
    let mut imports = syntax.root_items().filter_map(|item| match item {
        Item::Use(import)
            if import.span.source_id == source
                && import.root.is_none()
                && import.alias.as_str(syntax) == alias.trim_matches('|') =>
        {
            Some(import)
        }
        _ => None,
    });
    let import = imports.next()?;
    if imports.next().is_some() {
        return None;
    }
    let mut path = importer.package_root.clone();
    for component in syntax.items.identifier_path_members(import.components) {
        path.push(component.as_str(syntax));
    }
    path.set_extension("omg");
    let mut matches = sources.files().filter(|file| {
        file.path == path
            && file.package_root == importer.package_root
            && file.package_identity == importer.package_identity
            && file.origin == importer.origin
    });
    let file = matches.next()?;
    matches.next().is_none().then_some(file.source_id)
}

fn issuer(context: &SideTableContext<'_>, route: ExpressionHandle) -> Option<Issuer> {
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
    let mut bodies = Vec::new();
    let segments = path
        .iter()
        .flat_map(|part| part.as_str(syntax).split("::"))
        .collect::<Vec<_>>();
    let (source, segments, imported) = match segments.as_slice() {
        [alias, owner, method] => {
            let imported = sibling_source(context, source, alias)?;
            // The published requirement identity is owner::method. Refuse
            // when another file could supply that same identity.
            if syntax.root_items().any(|item| matches!(item, Item::Trait(other)
                if other.name.source_span().source_id != imported
                && other.name.as_str(syntax) == *owner
                && syntax.items.state_signatures(other.machines).iter()
                    .any(|&handle| syntax.items.state_signature(handle).name.as_str(syntax) == *method))) {
                return None;
            }
            (imported, &segments[1..], true)
        }
        path => (source, path, false),
    };
    let mut schema = None;
    let (name, kind) = match segments {
        [machine] => {
            let name = *machine;
            let mut candidates = syntax.roots.items.iter().copied().filter(|&handle| {
                matches!(syntax.items.item(handle), Item::Machine(declaration)
                    if declaration.name.source_span().source_id == source
                        && declaration.name.as_str(syntax) == name)
            });
            let handle = candidates.next()?;
            let Item::Machine(declaration) = syntax.items.item(handle) else {
                return None;
            };
            if candidates.next().is_some() || !declaration.type_parameters.is_empty() {
                return None;
            }
            for plan in &context.machine_plans {
                if plan.state_index == 0
                    && matches!(plan.source,MachineSource::Item(item) if item == handle)
                {
                    bodies.push(plan.machine_id);
                }
            }
            (name.to_owned(), RouteKind::Exact)
        }
        [owner, method] => {
            let owner = *owner;
            let method = *method;
            let mut candidates = syntax.root_items().filter_map(|item| match item {
                Item::Trait(declaration)
                    if declaration.name.source_span().source_id == source
                        && declaration.name.as_str(syntax) == owner =>
                {
                    Some(declaration)
                }
                _ => None,
            });
            let declaration = candidates.next()?;
            if candidates.next().is_some()
                || syntax
                    .items
                    .state_signatures(declaration.machines)
                    .iter()
                    .filter(|&&handle| {
                        syntax.items.state_signature(handle).name.as_str(syntax) == method
                    })
                    .count()
                    != 1
            {
                return None;
            }
            let requirement = syntax
                .items
                .state_signatures(declaration.machines)
                .iter()
                .map(|&handle| syntax.items.state_signature(handle))
                .find(|signature| signature.name.as_str(syntax) == method)?;
            if (imported && (!declaration.is_public || !declaration.is_boundary))
                || !declaration.type_parameters.is_empty()
                || !requirement.type_parameters.is_empty()
                || !requirement.lifetime_parameters.is_empty()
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
                schema = Some(requirement_schema(
                    &format!("{owner}::{method}"),
                    &formals,
                    &result,
                )?);
            }
            for plan in &context.machine_plans {
                let machine = context.machine_decl(plan.source)?;
                if machine.name.source_span().source_id != source {
                    continue;
                }
                let implements = match plan.source {
                    MachineSource::TraitDefault { .. } => {
                        machine.name.source_span() == requirement.name.source_span()
                    }
                    MachineSource::Item(_) => syntax
                        .items
                        .satisfies_clauses(machine.satisfies)
                        .iter()
                        .any(|clause| {
                            clause.trait_name.as_str(syntax) == owner
                                && clause
                                    .requirement
                                    .as_ref()
                                    .unwrap_or(&machine.name)
                                    .as_str(syntax)
                                    == method
                        }),
                    MachineSource::ConformanceMember {
                        conformance_item, ..
                    } => {
                        matches!(syntax.items.item(conformance_item),Item::Conformance(conformance)
                        if conformance.trait_name.as_str(syntax)==owner && machine.name.as_str(syntax)==method)
                    }
                };
                if implements && plan.state_index == 0 {
                    let state = context.machine_state(plan.source, plan.state_index)?;
                    if !machine.type_parameters.is_empty()
                        || parameters(state.parameters) != formals
                        || context.format_schema_type_reference(state.return_type) != result
                    {
                        return None;
                    }
                    bodies.push(plan.machine_id);
                }
            }
            (
                format!("{owner}::{method}"),
                RouteKind::Requirement {
                    boundary: declaration.is_boundary,
                },
            )
        }
        _ => return None,
    };
    Some(Issuer {
        name,
        kind,
        bodies,
        schema,
    })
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

pub(super) fn publish_conformers(
    module: &mut terminal_psi::TerminalModule,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
    domains: &[IssuedDomain],
) -> Checked<()> {
    use terminal_psi::{ClosedConformanceCallableResult as ResultKind, TerminalMachineResult};
    for issuer in domains.iter().flat_map(|domain| &domain.routes) {
        let Some(schema) = &issuer.schema else {
            continue;
        };
        let requirement = identities.intern(&issuer.name);
        for &body in &issuer.bodies {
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
                continue;
            }
            let machine = module
                .machines
                .iter()
                .find(|machine| machine.id == body)
                .ok_or_else(|| unsupported(body))?;
            let declaration = machine
                .declaration
                .as_ref()
                .ok_or_else(|| unsupported(body))?;
            let result = match &machine.result {
                TerminalMachineResult::Unit => ResultKind::Unit,
                TerminalMachineResult::Scalar(value) => ResultKind::Scalar(value.scalar_type),
                TerminalMachineResult::Structural(value) => {
                    ResultKind::Structural(value.structural_type)
                }
            };
            let trait_identity = identities.intern(
                issuer
                    .name
                    .split_once("::")
                    .ok_or_else(|| unsupported(body))?
                    .0,
            );
            let application = crate::declare::direct_application(
                machine,
                identities,
                declaration.callable,
                result,
                declaration.semantic_declaration,
                trait_identity,
                terminal_psi::NominalDeclarationIdentity::new(requirement),
                requirement,
                requirement,
                schema.clone(),
                Vec::new(),
                Vec::new(),
            );
            module
                .proofs
                .closed_conformance_applications
                .push(application);
        }
    }
    Ok(())
}

fn issuance(context: &SideTableContext<'_>, definition: &DomainDefinition) -> Option<Issuance> {
    if let Some(policy) = definition.access_policy.as_deref() {
        routes(context, policy)
    } else {
        super::contracts::content::has_projection(context, definition)
            .then_some(Issuance::Unrestricted)
    }
}

pub(super) fn needs_membership(
    context: &SideTableContext<'_>,
    definition: &DomainDefinition,
) -> bool {
    definition.access_policy.is_some()
        || super::contracts::content::has_projection(context, definition)
}

pub(super) fn instance(
    context: &SideTableContext<'_>,
    definition: &DomainDefinition,
    machine: MachineId,
) -> Checked<DomainInstance> {
    if !definition.type_parameters.is_empty()
        || !definition.index_arguments.is_empty()
        || definition.cleanup_selection.is_some()
        || issuance(context, definition).is_none()
    {
        return Err(unsupported(machine));
    }
    let symbol = domain_symbol(context, definition).ok_or_else(|| unsupported(machine))?;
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
            matches!(super::views::issuer_plan(context, policy), Some(Issuance::Only(operands)) if operands.is_empty())))
}

/// The admission of a boundary call establishes its routed result. The provider
/// owes every predicate, and any membership not established by this exact
/// crossing. Keep the public guarantee on the boundary itself.
pub(super) fn separate_boundary_grants(
    domains: &[IssuedDomain],
    signatures: &mut arena::IdTable<MachineId, crate::body::Signature>,
) -> Checked<()> {
    use crate::body::RuntimeMembershipSubject;
    for domain in domains {
        for route in &domain.routes {
            if !matches!(route.kind, RouteKind::Requirement { boundary: true }) {
                continue;
            }
            for &body in &route.bodies {
                let signature = signatures.get_mut(body).ok_or_else(|| unsupported(body))?;
                let result = signature.structural_result_place();
                signature.membership_ensures.retain(|fact| {
                    fact.domain!=domain.instance || !matches!(
                        &fact.subject,
                        RuntimeMembershipSubject::Structural{
                            root,path,version:semantic_vocabulary::ContentPlaceVersion::Current,..
                        } if Some(*root)==result && path.is_empty()
                    )
                });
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
    fn projections(term: &crate::body::ProjectedContent, used: &mut Vec<DomainInstance>) {
        use crate::body::ProjectedContent;
        match term {
            ProjectedContent::Projection { domain, .. } => used.push(*domain),
            ProjectedContent::Separate(terms) => {
                for nested in terms {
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
                .chain(&signature.membership_ensures)
                .chain(&signature.termination_premises)
                .map(|fact| fact.domain),
        );
        for equation in &signature.content_ensures {
            projections(&equation.left, &mut used);
            projections(&equation.right, &mut used);
        }
    }
    used.sort_unstable_by_key(|domain| domain.identity.0);
    used.dedup();
    for instance in used {
        let handle = context
            .item_for_symbol(instance.identity.0)
            .ok_or_else(|| unsupported(machine))?;
        let Item::Domain(definition) = syntax.items.item(handle) else {
            return Err(unsupported(machine));
        };
        let (restricted, operands) =
            match issuance(context, definition).ok_or_else(|| unsupported(machine))? {
                Issuance::Only(routes) => (true, routes),
                Issuance::Unrestricted => (false, Vec::new()),
            };
        let name = definition.name.as_str(syntax).to_owned();
        let target = context
            .type_reference_type(definition.target_type)
            .ok_or_else(|| unsupported(machine))?;
        let carrier = context
            .lower_type(machine, target, &[])?
            .ok_or_else(|| unsupported(machine))?;
        let predicate = super::contracts::domain_predicate(context, machine, definition, carrier)?;
        let routes = operands
            .into_iter()
            .map(|route| issuer(context, route).ok_or_else(|| unsupported(machine)))
            .collect::<Checked<Vec<_>>>()?;
        let content = super::contracts::content::projection(context, definition, machine)?;
        domains.push(IssuedDomain {
            instance,
            name,
            carrier,
            predicate,
            routes,
            restricted,
            content,
        });
    }
    Ok(domains)
}

pub(super) fn domains(
    context: &SideTableContext<'_>,
    machine: MachineId,
    name: &str,
) -> Checked<crate::body::DomainSet> {
    let mut set = crate::body::DomainSet::EMPTY;
    let Some(definition) = context.domain_definition_by_name(name) else {
        return Ok(set);
    };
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
                .domain_definition_by_name(&name)
                .ok_or_else(|| unsupported(machine))?;
            if target.alias.is_some() {
                return Err(unsupported(machine));
            }
            if needs_membership(context, target) {
                set = set
                    .with(instance(context, target, machine)?)
                    .ok_or_else(|| unsupported(machine))?;
            }
        }
    } else if needs_membership(context, definition) {
        set = set
            .with(instance(context, definition, machine)?)
            .ok_or_else(|| unsupported(machine))?;
    }
    Ok(set)
}

/// Resolve a mixed alias as one qualification. Only the policy-bearing
/// constituents have issuer rows. Plain markers keep their nominal identities.
pub(super) fn application(
    context: &mut SideTableContext<'_>,
    machine: MachineId,
    name: &str,
    carrier: Option<ValueType>,
) -> Checked<crate::body::DomainSet> {
    let name = carrier
        .and_then(|subject| carrier_domain(context, subject, name))
        .map_or(name, |definition| definition.name.as_str(context.syntax));
    let mut set = domains(context, machine, name)?;
    if set.is_empty() {
        return Ok(set);
    }
    // Imported records are attempted before the callable roster is built.
    // Refuse an unresolved policy before retaining its instance from a
    // discarded layout. Publication binds the final selected bodies.
    for domain in set.members() {
        let handle = context
            .item_for_symbol(domain.identity.0)
            .ok_or_else(|| unsupported(machine))?;
        let Item::Domain(definition) = context.syntax.items.item(handle) else {
            return Err(unsupported(machine));
        };
        if let Some(Issuance::Only(routes)) = issuance(context, definition)
            && routes
                .into_iter()
                .any(|route| issuer(context, route).is_none())
        {
            return Err(unsupported(machine));
        }
    }
    context.issued_domains.extend(set.members());
    if let Some(alias) = context
        .domain_definition_by_name(name)
        .and_then(|domain| domain.alias.as_ref())
    {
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
                .domain_definition_by_name(&name)
                .ok_or_else(|| unsupported(machine))?;
            if !needs_membership(context, declaration) {
                let marker = context
                    .nominal_instance(
                        machine,
                        record,
                        domain_symbol(context, declaration)
                            .and_then(symbol_resolved_trees::side_table::SymbolId::new)
                            .ok_or_else(|| unsupported(machine))?,
                        arena::HandleSpan::empty(),
                        &[],
                    )?
                    .ok_or_else(|| unsupported(machine))?;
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
                (declared == name || context.resolved.domain_named(*symbol, name)).then_some(domain)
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
    ty: ValueType,
) -> Checked<ValueType> {
    if !reference.is_valid() {
        return Ok(ty);
    }
    let TypeReferenceNode::Constrained { constraints, .. } =
        context.syntax.type_references.type_reference(reference)
    else {
        return Ok(ty);
    };
    let mut qualification = ty.qualification();
    for constraint in context.syntax.type_references.constraints(*constraints) {
        let name = constraint.name.as_str(context.syntax);
        let Some(definition) = carrier_domain(context, ty, name) else {
            continue;
        };
        if !constraint.arguments.is_empty() && needs_membership(context, definition) {
            return Err(unsupported(machine));
        }
        let set = application(
            context,
            machine,
            definition.name.as_str(context.syntax),
            Some(ty),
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
    if qualification == ty.qualification() {
        return Ok(ty);
    }
    ty.qualified(qualification)
        .ok_or_else(|| unsupported(machine))
}
