// Projects authored domain facts, data invariants, and callable contract clauses into review predicates using the signature's own binders.
use super::declarations::unavailable;
use diagnostics::Diagnostic;
use numeric_literals::LandedIntegerType;
use review_evidence::record::{
    PackagePolicyCrashGuard, PackagePolicyCrashRoute, PackageReviewCallableContract,
    PackageReviewConstMeaning, PackageReviewContractBinaryOperator as Comparison,
    PackageReviewContractExpression as Expression, PackageReviewContractFact as Fact,
    PackageReviewContractKind, PackageReviewContractOperatorMeaning,
    PackageReviewContractUnaryOperator, PackageReviewCrashCause, PackageReviewNominalIdentity,
    PackageReviewTypeIdentity,
};
use source_compiler::{
    compile_product::PackageDeclarations, representations::source_inputs::SourceMap,
};
use syntax_trees::{
    expression::{BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator},
    item::{
        CapabilityContractKind, DataDefinition, DataMember, DomainDefinition, Machine, ProofFact,
        State,
    },
    types::{TypeReferenceHandle, TypeReferenceNode},
};

#[derive(Clone)]
struct MatchArmCaptureBinding {
    capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
    depth: u32,
    case_identity: PackageReviewNominalIdentity,
    payload: arena::HandleSpan<syntax_trees::item::DataField>,
}

enum Scope<'a> {
    Data(
        &'a PackageReviewNominalIdentity,
        &'a DataDefinition,
        syntax_trees::item::ItemHandle,
        &'a SourceMap,
    ), // `self` and unqualified fields resolve against this data item's own members.
    Domain(&'a DomainDefinition, &'a SourceMap), // `self` resolves to the domain's target type.
    Callable(
        &'a State,
        PackageReviewContractKind,
        &'a SourceMap,
        Option<&'a str>, // Some(owner) for public callables; rejects private domains/callees in public contracts.
        &'a [syntax_trees::item::TypeParameter],
        &'a [syntax_trees::item::TypeParameter],
        &'a [MatchArmCaptureBinding],
        &'a [syntax_trees::types::TypeReferenceHandle], // Witness trait arguments substituting owner const binders.
    ),
    MathematicalDefinition(
        &'a syntax_trees::item::MathematicalDefinition,
        &'a str,
        &'a SourceMap,
    ),
}

pub(super) fn mathematical_definition_body(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner: &str,
    definition: &syntax_trees::item::MathematicalDefinition,
    body: ExpressionHandle,
) -> Result<Expression, Vec<Diagnostic>> {
    let scope = Scope::MathematicalDefinition(definition, owner, files);
    scope.predicate(declarations, body, 0)
}

pub(super) fn domain_facts(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    domain: &DomainDefinition,
) -> Result<Vec<Fact>, Vec<Diagnostic>> {
    let scope = Scope::Domain(domain, files);
    let mut facts = declarations
        .syntax
        .ast
        .items
        .proof_facts(domain.facts)
        .iter()
        .map(|fact| scope.fact(declarations, fact))
        .collect::<Result<Vec<_>, _>>()?;
    facts.sort();
    facts.dedup();
    Ok(facts)
}

pub(super) fn invariants(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    identity: &PackageReviewNominalIdentity,
    owner: syntax_trees::item::ItemHandle,
    data: &DataDefinition,
) -> Result<Vec<Fact>, Vec<Diagnostic>> {
    let scope = Scope::Data(identity, data, owner, files);
    let mut facts = declarations
        .syntax
        .ast
        .items
        .proof_facts(data.requires_facts)
        .iter()
        .map(|fact| scope.fact(declarations, fact))
        .collect::<Result<Vec<_>, _>>()?;
    facts.sort();
    facts.dedup();
    Ok(facts)
}

pub(super) fn clauses(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    machine: &Machine,
    state: &State,
    header: &terminal_psi::MachineContract,
) -> Result<Vec<PackageReviewCallableContract>, Vec<Diagnostic>> {
    let items = &declarations.syntax.ast.items;
    reviewed_clauses(
        declarations,
        files,
        state,
        machine
            .is_public
            .then_some(machine.name.as_str(&declarations.syntax.ast)),
        &[],
        items.type_parameters(machine.type_parameters),
        Some(header),
        items
            .capability_contracts(machine.contracts)
            .iter()
            .chain(items.capability_contracts(state.contracts)),
    )
}

pub(super) fn generic_clauses(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    machine: &Machine,
    state: &State,
) -> Result<Vec<PackageReviewCallableContract>, Vec<Diagnostic>> {
    let items = &declarations.syntax.ast.items;
    reviewed_clauses(
        declarations,
        files,
        state,
        machine
            .is_public
            .then_some(machine.name.as_str(&declarations.syntax.ast)),
        &[],
        items.type_parameters(machine.type_parameters),
        None,
        items
            .capability_contracts(machine.contracts)
            .iter()
            .chain(items.capability_contracts(state.contracts)),
    )
}

pub(super) fn inherited_requirement_clauses(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner_parameters: &[syntax_trees::item::TypeParameter],
    owner_trait_arguments: &[syntax_trees::types::TypeReferenceHandle],
    signature: &syntax_trees::item::StateSignature,
    concrete_state: &State,
    public_owner: Option<&str>,
) -> Result<Vec<PackageReviewCallableContract>, Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    let items = &ast.items;
    let signature_parameters = items.state_parameters(signature.parameters);
    let concrete_parameters = items.state_parameters(concrete_state.parameters);
    let use_concrete_types = !owner_parameters.is_empty()
        && signature_parameters.len() == concrete_parameters.len()
        && signature_parameters
            .iter()
            .zip(concrete_parameters.iter())
            .all(|(&sig_param, &concrete_param)| {
                items.state_parameter(sig_param).name.as_str(ast)
                    == items.state_parameter(concrete_param).name.as_str(ast)
            });
    let state = if use_concrete_types {
        State {
            parameters: concrete_state.parameters,
            return_type: concrete_state.return_type,
            ..Default::default()
        }
    } else {
        State {
            parameters: signature.parameters,
            return_type: signature.return_type,
            ..Default::default()
        }
    };
    reviewed_clauses_with_owner_args(
        declarations,
        files,
        &state,
        public_owner,
        owner_parameters,
        owner_trait_arguments,
        items.type_parameters(signature.type_parameters),
        None,
        items.capability_contracts(signature.contracts).iter(),
    )
}

pub(super) fn requirement_clauses(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner_parameters: &[syntax_trees::item::TypeParameter],
    signature: &syntax_trees::item::StateSignature,
    public_owner: Option<&str>,
) -> Result<Vec<PackageReviewCallableContract>, Vec<Diagnostic>> {
    let state = State {
        parameters: signature.parameters,
        return_type: signature.return_type,
        ..Default::default()
    };
    let items = &declarations.syntax.ast.items;
    reviewed_clauses(
        declarations,
        files,
        &state,
        public_owner,
        owner_parameters,
        items.type_parameters(signature.type_parameters),
        None,
        items.capability_contracts(signature.contracts).iter(),
    )
}

pub(super) fn crash_routes(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    machine: &Machine,
    state: &State,
) -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>> {
    let items = &declarations.syntax.ast.items;
    reviewed_crash_routes(
        declarations,
        files,
        state,
        machine
            .is_public
            .then_some(machine.name.as_str(&declarations.syntax.ast)),
        &[],
        items.type_parameters(machine.type_parameters),
        items
            .capability_contracts(machine.contracts)
            .iter()
            .chain(items.capability_contracts(state.contracts)),
    )
}

pub(super) fn requirement_crash_routes(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner_parameters: &[syntax_trees::item::TypeParameter],
    signature: &syntax_trees::item::StateSignature,
    owner: &str,
) -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>> {
    let state = State {
        parameters: signature.parameters,
        return_type: signature.return_type,
        ..Default::default()
    };
    let items = &declarations.syntax.ast.items;
    reviewed_crash_routes(
        declarations,
        files,
        &state,
        Some(owner),
        owner_parameters,
        items.type_parameters(signature.type_parameters),
        items.capability_contracts(signature.contracts).iter(),
    )
}

fn reviewed_crash_routes<'a>(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    state: &State,
    owner: Option<&str>,
    owner_parameters: &'a [syntax_trees::item::TypeParameter],
    type_parameters: &'a [syntax_trees::item::TypeParameter],
    contracts: impl Iterator<Item = &'a syntax_trees::item::CapabilityContract>,
) -> Result<Vec<PackagePolicyCrashRoute>, Vec<Diagnostic>> {
    let items = &declarations.syntax.ast.items;
    let scope = Scope::Callable(
        state,
        PackageReviewContractKind::Requires,
        files,
        owner,
        owner_parameters,
        type_parameters,
        &[],
        &[],
    );
    let mut routes: Vec<PackagePolicyCrashRoute> = Vec::new();
    for clause in contracts {
        let CapabilityContractKind::Crashes { cause, modality } = clause.kind else {
            continue;
        };
        if clause.binding.is_some() {
            return Err(unavailable("the checked crash ceiling"));
        }
        if modality != language_core::OperationalModality::May
            && (owner.is_some() || !clause.facts.is_empty())
        {
            return Err(unavailable("the checked crash ceiling"));
        }
        let review_cause = match cause {
            semantic_vocabulary::CrashCause::Trap => PackageReviewCrashCause::Trap,
            semantic_vocabulary::CrashCause::Abort => PackageReviewCrashCause::Abort,
        };
        let mut guards = Vec::new();
        if clause.facts.is_empty() {
            guards.push(PackagePolicyCrashGuard::Truth);
        } else {
            for fact in items.proof_facts(clause.facts) {
                let Fact::Expression(expression) = scope.fact(declarations, fact)? else {
                    return Err(unavailable("the checked crash ceiling"));
                };
                guards.push(PackagePolicyCrashGuard::Expression(expression));
            }
        }
        if let Some(existing) = routes.iter_mut().find(|route| route.cause == review_cause) {
            existing.alternative_guards.extend(guards);
        } else {
            routes.push(PackagePolicyCrashRoute {
                cause: review_cause,
                alternative_guards: guards,
            });
        }
    }
    routes.sort_by_key(|route| route.cause);
    for route in &mut routes {
        if route
            .alternative_guards
            .contains(&PackagePolicyCrashGuard::Truth)
        {
            route.alternative_guards.clear();
            route
                .alternative_guards
                .push(PackagePolicyCrashGuard::Truth);
        } else {
            route.alternative_guards.sort();
            route.alternative_guards.dedup();
        }
    }
    Ok(routes)
}

fn reviewed_clauses<'a>(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    state: &State,
    owner: Option<&str>,
    owner_parameters: &'a [syntax_trees::item::TypeParameter],
    type_parameters: &'a [syntax_trees::item::TypeParameter],
    header: Option<&terminal_psi::MachineContract>,
    contracts: impl Iterator<Item = &'a syntax_trees::item::CapabilityContract>,
) -> Result<Vec<PackageReviewCallableContract>, Vec<Diagnostic>> {
    reviewed_clauses_with_owner_args(
        declarations,
        files,
        state,
        owner,
        owner_parameters,
        &[],
        type_parameters,
        header,
        contracts,
    )
}

#[allow(clippy::too_many_arguments)]
fn reviewed_clauses_with_owner_args<'a>(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    state: &State,
    owner: Option<&str>,
    owner_parameters: &'a [syntax_trees::item::TypeParameter],
    owner_trait_arguments: &'a [syntax_trees::types::TypeReferenceHandle],
    type_parameters: &'a [syntax_trees::item::TypeParameter],
    header: Option<&terminal_psi::MachineContract>,
    contracts: impl Iterator<Item = &'a syntax_trees::item::CapabilityContract>,
) -> Result<Vec<PackageReviewCallableContract>, Vec<Diagnostic>> {
    let items = &declarations.syntax.ast.items;
    let mut clauses = Vec::new();
    for clause in contracts {
        let (kind, result_case_identity) = match clause.kind {
            CapabilityContractKind::Requires => (PackageReviewContractKind::Requires, None),
            CapabilityContractKind::Ensures => (PackageReviewContractKind::Ensures, None),
            CapabilityContractKind::Crashes { cause, modality } => {
                if clause.binding.is_some() {
                    return Err(unavailable("the checked crash ceiling"));
                }
                let Some(header) = header else {
                    // Trait requirement crash ceilings are projected into `published_crash`.
                    if modality != language_core::OperationalModality::May {
                        return Err(unavailable("the checked crash ceiling"));
                    }
                    continue;
                };
                // The callable's checked_crash publishes these routes separately.
                // Public guaranteed crashes still fail closed until the review record carries must-crash.
                if modality != language_core::OperationalModality::May || header.declared_must_crash
                {
                    if owner.is_some()
                        || modality != language_core::OperationalModality::Must
                        || !header.declared_must_crash
                        || !clause.facts.is_empty()
                        || !has_unconditional_route(header.declared_crash_routes.as_deref(), cause)
                    {
                        return Err(unavailable("the checked crash ceiling"));
                    }
                    continue;
                }
                let has_bucket = header
                    .declared_crash_routes
                    .as_deref()
                    .is_some_and(|routes| routes.iter().any(|route| route.cause == cause));
                if !has_bucket
                    || (clause.facts.is_empty()
                        && !has_unconditional_route(header.declared_crash_routes.as_deref(), cause))
                {
                    return Err(unavailable("the checked crash ceiling"));
                }
                continue;
            }
            CapabilityContractKind::CallbackDelegation { .. } => {
                continue;
            }
            CapabilityContractKind::EnsuresForResultCase { result_case } => {
                let incomplete = || unavailable("the outcome-specific contract");
                if !state.return_type.is_valid() {
                    return Err(incomplete());
                }
                let syntax = &declarations.syntax;
                let ast = &syntax.ast;
                let case_idents = items.identifier_path_members(result_case);
                let last_ident = case_idents.last().ok_or_else(incomplete)?;
                let last_span = last_ident.source_span();
                let mut matches = syntax
                    .resolved
                    .proof_memberships
                    .iter()
                    .filter_map(|&(span, symbol)| (span == last_span).then_some(symbol));
                let (Some(symbol), None) = (matches.next(), matches.next()) else {
                    return Err(incomplete());
                };
                let (parent, ordinal) = syntax
                    .resolved
                    .variant_owner(symbol)
                    .ok_or_else(incomplete)?;
                let mut data_owners = ast.root_item_handles().iter().copied().filter(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
                });
                let (Some(data_handle), None) = (data_owners.next(), data_owners.next()) else {
                    return Err(incomplete());
                };
                let syntax_trees::item::Item::Data(data) = ast.root_item(data_handle) else {
                    return Err(incomplete());
                };
                let data_file = files
                    .file_at(data.name.source_span())
                    .filter(|file| files.source_is_selected(file.source_id))
                    .ok_or_else(incomplete)?;
                if owner.is_some() && !data.is_public && !data_file.origin.is_toolchain() {
                    return Err(incomplete());
                }
                let variant = items
                    .data_members(data.members)
                    .iter()
                    .filter_map(|member| match member {
                        DataMember::Variant(variant) => Some(variant),
                        DataMember::Field(_) | DataMember::Retired(_) => None,
                    })
                    .nth(ordinal as usize)
                    .ok_or_else(incomplete)?;
                let data_path = format!(
                    "{}::{}",
                    data_file.logical_filename().map_err(unavailable)?,
                    data.name.as_str(ast)
                );
                let result_data = super::declarations::nominal_identity_from_parts(
                    data_file,
                    &data_path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                let mut case_identity = result_data.clone();
                case_identity.path.push_str("::");
                case_identity.path.push_str(variant.name.as_str(ast));
                (
                    PackageReviewContractKind::Ensures,
                    Some(review_evidence::record::PackageReviewResultCaseIdentity {
                        result_data,
                        result_case: case_identity,
                    }),
                )
            }
        };
        if clause.binding.is_some() || clause.facts.is_empty() {
            return Err(unavailable("the contract's result binder and facts"));
        }
        let scope = Scope::Callable(
            state,
            kind,
            files,
            owner,
            owner_parameters,
            type_parameters,
            &[],
            owner_trait_arguments,
        );
        for fact in items.proof_facts(clause.facts) {
            clauses.push(PackageReviewCallableContract {
                kind,
                result_case: result_case_identity.clone(),
                binding: None,
                fact: scope.fact(declarations, fact)?,
            });
        }
    }
    clauses.sort();
    clauses.dedup();
    Ok(clauses)
}

fn has_unconditional_route(
    routes: Option<&[terminal_psi::CrashRouteBucket]>,
    cause: semantic_vocabulary::CrashCause,
) -> bool {
    let Some(routes) = routes else { return false };
    let mut matching = routes.iter().filter(|route| route.cause == cause);
    matches!((matching.next(), matching.next()), (Some(route), None)
        if route.alternatives.as_slice() == [terminal_psi::CrashRouteGuard::Truth])
}

impl<'a> Scope<'a> {
    fn fact(
        &self,
        declarations: &PackageDeclarations,
        fact: &ProofFact,
    ) -> Result<Fact, Vec<Diagnostic>> {
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        match fact {
            ProofFact::Membership(membership) => {
                let (files, public_owner, owner_parameters, type_parameters) = match self {
                    Scope::Callable(_, _, files, public_owner, owner_params, type_params, _, _) => {
                        (*files, *public_owner, *owner_params, *type_params)
                    }
                    Scope::Domain(domain, files) => (
                        *files,
                        domain.is_public.then_some(domain.name.as_str(ast)),
                        &[][..],
                        ast.items.type_parameters(domain.type_parameters),
                    ),
                    Scope::Data(identity, data, _, files) => (
                        *files,
                        data.is_public.then_some(identity.path.as_str()),
                        &[][..],
                        ast.items.type_parameters(data.type_parameters),
                    ),
                    Scope::MathematicalDefinition(_, owner, files) => {
                        (*files, Some(*owner), &[][..], &[][..])
                    }
                };
                let is_bare_self = matches!(
                    ast.expressions.expression(membership.value),
                    ExpressionNode::Name { members, application: None }
                        if matches!(
                            ast.expressions.identifier_path_members(*members),
                            [ident] if ident.as_str(ast) == "self"
                        )
                );
                let (value, subject_type) = if matches!(self, Scope::Data(..)) && is_bare_self {
                    (Expression::DomainSubject, None)
                } else if matches!(
                    ast.expressions.expression(membership.value),
                    ExpressionNode::Call(_)
                ) {
                    let value = self.contract_argument(declarations, files, membership.value, 0)?;
                    let subject_type = syntax
                        .expression_type(membership.value)
                        .map(|ty| syntax.typed.type_pool.peel_references(ty));
                    (value, subject_type)
                } else {
                    let (value, reference) =
                        self.place_expression(declarations, membership.value)?;
                    let mut subject_base = reference;
                    for _ in 0..8 {
                        match ast.type_references.type_reference(subject_base) {
                            TypeReferenceNode::Constrained { base_type, .. } => {
                                subject_base = *base_type;
                            }
                            TypeReferenceNode::Reference { referee, .. } => {
                                subject_base = *referee;
                            }
                            TypeReferenceNode::FixedArray { .. }
                            | TypeReferenceNode::Slice { .. }
                            | TypeReferenceNode::Generic { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::Named(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => break,
                        }
                    }
                    let subject_type = syntax
                        .type_reference_type(subject_base)
                        .or_else(|| syntax.type_reference_type(reference))
                        .map(|ty| syntax.typed.type_pool.peel_references(ty))
                        .ok_or_else(|| unavailable("the exact predicate membership"))?;
                    (value, Some(subject_type))
                };
                let domain_idents = ast.items.identifier_path_members(membership.domain);
                let last_ident = domain_idents
                    .last()
                    .ok_or_else(|| unavailable("the exact predicate membership"))?;
                let last_span = last_ident.source_span();
                let mut matches = syntax
                    .resolved
                    .proof_memberships
                    .iter()
                    .filter_map(|&(span, symbol)| (span == last_span).then_some(symbol));
                let resolved_symbol = match (matches.next(), matches.next()) {
                    (Some(symbol), None) => Some(symbol),
                    _ => None,
                };
                if let Some(symbol) = resolved_symbol
                    && membership.domain_arguments.is_empty()
                    && let Some((parent, ordinal)) = syntax.resolved.variant_owner(symbol)
                {
                    let mut owners = ast.root_item_handles().iter().copied().filter(|&item| {
                        syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
                    });
                    let (Some(data_handle), None) = (owners.next(), owners.next()) else {
                        return Err(unavailable("the exact predicate membership"));
                    };
                    let syntax_trees::item::Item::Data(data) = ast.root_item(data_handle) else {
                        return Err(unavailable("the exact predicate membership"));
                    };
                    let data_file = files
                        .file_at(data.name.source_span())
                        .filter(|file| files.source_is_selected(file.source_id))
                        .ok_or_else(|| unavailable("the exact predicate membership"))?;
                    if public_owner.is_some() && !data.is_public && !data_file.origin.is_toolchain()
                    {
                        return Err(unavailable("the exact predicate membership"));
                    }
                    let variant = ast
                        .items
                        .data_members(data.members)
                        .iter()
                        .filter_map(|member| match member {
                            DataMember::Variant(variant) => Some(variant),
                            DataMember::Field(_) | DataMember::Retired(_) => None,
                        })
                        .nth(ordinal as usize)
                        .ok_or_else(|| unavailable("the exact predicate membership"))?;
                    let data_path = format!(
                        "{}::{}",
                        data_file.logical_filename().map_err(unavailable)?,
                        data.name.as_str(ast)
                    );
                    let mut case = super::declarations::nominal_identity_from_parts(
                        data_file,
                        &data_path,
                        files.toolchain_source_identities().map_err(unavailable)?,
                    )?;
                    case.path.push_str("::");
                    case.path.push_str(variant.name.as_str(ast));
                    return Ok(Fact::Expression(Expression::CaseMembership {
                        subject: Box::new(value),
                        case,
                    }));
                }
                let subject_matches_target_exact = |subject, target| -> bool {
                    subject == target || syntax.typed.type_pool.peel_references(subject) == target
                };
                let subject_matches_target = |subject, target| -> bool {
                    let peeled = syntax.typed.type_pool.peel_references(subject);
                    subject == target
                        || peeled == target
                        || syntax.typed.type_pool.array_matches_slice(peeled, target)
                };
                let symbol = if let Some(symbol) = resolved_symbol
                    && ast.root_item_handles().iter().any(|&handle| {
                        syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
                            && matches!(
                                ast.root_item(handle),
                                syntax_trees::item::Item::Domain(candidate)
                                    if subject_type.is_none()
                                        || subject_type.zip(syntax.type_reference_type(candidate.target_type))
                                            .is_some_and(|(subject, target)| subject_matches_target(subject, target))
                            )
                    }) {
                    symbol
                } else {
                    let Some(subject_type) = subject_type else {
                        return Err(unavailable("the exact predicate membership"));
                    };
                    let raw_lookup_name = last_ident.as_str(ast);
                    let lookup_name = raw_lookup_name
                        .rsplit("::")
                        .next()
                        .unwrap_or(raw_lookup_name);
                    let find_matches = |exact_only: bool| {
                        let mut matches = ast.root_item_handles().iter().copied().filter_map(|handle| {
                            let syntax_trees::item::Item::Domain(candidate) =
                                ast.root_item(handle)
                            else {
                                return None;
                            };
                            let sym =
                                syntax.resolved.item_symbol(&syntax.dense_index, handle)?;
                            if candidate.name.as_str(ast) != lookup_name
                                && !syntax.resolved.domain_named(sym.raw(), lookup_name)
                            {
                                return None;
                            }
                            let matched = syntax
                                .type_reference_type(candidate.target_type)
                                .is_some_and(|target| {
                                    if exact_only {
                                        subject_matches_target_exact(subject_type, target)
                                    } else {
                                        subject_matches_target(subject_type, target)
                                    }
                                });
                            matched.then_some(sym)
                        });
                        match (matches.next(), matches.next()) {
                            (Some(symbol), None) => Some(symbol),
                            _ => None,
                        }
                    };
                    if let Some(symbol) = find_matches(true).or_else(|| find_matches(false)) {
                        symbol
                    } else {
                        return Err(unavailable("the exact predicate membership"));
                    }
                };
                let mut owners = ast.root_item_handles().iter().copied().filter(|&handle| {
                    syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
                });
                let (Some(owner), None) = (owners.next(), owners.next()) else {
                    return Err(unavailable("the exact predicate membership"));
                };
                let syntax_trees::item::Item::Domain(domain) = ast.root_item(owner) else {
                    return Err(unavailable("the exact predicate membership"));
                };
                if domain.alias.is_some() {
                    return Err(unavailable("the exact predicate membership"));
                }
                let domain_arg_handles = ast
                    .type_references
                    .type_reference_handles(membership.domain_arguments);
                let expected_arity = if !domain.index_arguments.is_empty() {
                    ast.type_references
                        .type_reference_handles(domain.index_arguments)
                        .len()
                } else {
                    ast.items.type_parameters(domain.type_parameters).len()
                };
                if domain_arg_handles.len() != expected_arity {
                    return Err(unavailable("the exact predicate membership"));
                }
                let file = files
                    .file_at(domain.name.source_span())
                    .filter(|file| files.source_is_selected(file.source_id))
                    .ok_or_else(|| unavailable("the exact predicate membership"))?;
                if public_owner.is_some() && !domain.is_public && !file.origin.is_toolchain() {
                    return Err(unavailable("the exact predicate membership"));
                }
                if let Some(subject_type) = subject_type {
                    let target_type = syntax
                        .type_reference_type(domain.target_type)
                        .ok_or_else(|| unavailable("the exact predicate membership"))?;
                    if !subject_matches_target(subject_type, target_type) {
                        return Err(unavailable("the exact predicate membership"));
                    }
                }
                let path = super::declarations::domain_path(declarations, files, file, domain)?;
                let domain_identity = super::declarations::nominal_identity_from_parts(
                    file,
                    &path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                let application = if domain_arg_handles.is_empty() {
                    domain_identity.path.clone()
                } else {
                    let mut rendered_args = Vec::with_capacity(domain_arg_handles.len());
                    let mut regions = super::traits::TraitRegions {
                        names: &[],
                        count: 0,
                    };
                    for &arg_ref in domain_arg_handles {
                        let rendered =
                            if !owner_parameters.is_empty() || !type_parameters.is_empty() {
                                super::traits::trait_member_type(
                                    declarations,
                                    files,
                                    owner_parameters,
                                    type_parameters,
                                    arg_ref,
                                    public_owner.unwrap_or(""),
                                    &mut regions,
                                    false,
                                    0,
                                )?
                            } else {
                                super::callables::declared_type(
                                    declarations,
                                    files,
                                    arg_ref,
                                    public_owner,
                                )?
                            };
                        rendered_args.push(rendered);
                    }
                    format!("{}<{}>", domain_identity.path, rendered_args.join(", "))
                };
                Ok(Fact::Membership {
                    value,
                    domain: domain_identity,
                    application,
                })
            }
            ProofFact::Expression(handle) => {
                if let (Scope::Data(_, _, _, files), ExpressionNode::Call(call)) =
                    (self, ast.expressions.expression(*handle))
                {
                    if let Some(expr) = self.proof_or_callback_predicate_call(
                        declarations,
                        files,
                        *handle,
                        call,
                        0,
                    )? {
                        return Ok(Fact::Expression(expr));
                    }
                    return self
                        .mathematical_predicate_call(declarations, files, true, *handle, call)?
                        .map(Fact::Expression)
                        .ok_or_else(|| unavailable("a complete public contract-call signature"));
                }
                self.predicate(declarations, *handle, 0)
                    .map(Fact::Expression)
            }
        }
    }

    fn predicate(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
        depth: usize,
    ) -> Result<Expression, Vec<Diagnostic>> {
        if depth > 64 {
            return Err(unavailable("the complete predicate tree"));
        }
        let syntax = &declarations.syntax;
        if let (Scope::Data(identity, data, owner, _), ExpressionNode::Membership(test_handle)) =
            (self, syntax.ast.expressions.expression(handle))
        {
            let incomplete = || unavailable("the resolved case of the invariant subject");
            let ast = &syntax.ast;
            let test = ast.expressions.membership(*test_handle);
            let ExpressionNode::Name {
                members,
                application: None,
            } = ast.expressions.expression(test.value)
            else {
                return Err(incomplete());
            };
            if !matches!(ast.expressions.identifier_path_members(*members), [subject] if subject.as_str(ast) == "self")
                || !test.domain_arguments.is_empty()
            {
                return Err(incomplete());
            }
            let (parent, ordinal) = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, handle)
                .and_then(|symbol| syntax.resolved.variant_owner(symbol))
                .ok_or_else(incomplete)?;
            if syntax.resolved.item_symbol(&syntax.dense_index, *owner) != Some(parent) {
                return Err(incomplete());
            }
            let variant = ast
                .items
                .data_members(data.members)
                .iter()
                .filter_map(|member| match member {
                    DataMember::Variant(variant) => Some(variant),
                    DataMember::Field(_) | DataMember::Retired(_) => None,
                })
                .nth(ordinal as usize)
                .ok_or_else(incomplete)?;
            let mut case = (*identity).clone();
            case.path.push_str("::");
            case.path.push_str(variant.name.as_str(ast));
            return Ok(Expression::CaseMembership {
                subject: Box::new(Expression::DomainSubject),
                case,
            });
        }
        if let (
            Scope::Callable(_, _, files, public_owner, _, _, _, _),
            ExpressionNode::Membership(test_handle),
        ) = (self, syntax.ast.expressions.expression(handle))
        {
            let incomplete = || unavailable("the resolved case of a contract membership test");
            let ast = &syntax.ast;
            let test = ast.expressions.membership(*test_handle);
            if !test.domain_arguments.is_empty() {
                return Err(incomplete());
            }
            let (parent, ordinal) = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, handle)
                .and_then(|symbol| syntax.resolved.variant_owner(symbol))
                .ok_or_else(incomplete)?;
            let mut owners = ast.root_item_handles().iter().copied().filter(|&item| {
                syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
            });
            let (Some(data_handle), None) = (owners.next(), owners.next()) else {
                return Err(incomplete());
            };
            let syntax_trees::item::Item::Data(data) = ast.root_item(data_handle) else {
                return Err(incomplete());
            };
            let data_file = files
                .file_at(data.name.source_span())
                .filter(|f| files.source_is_selected(f.source_id))
                .ok_or_else(incomplete)?;
            if let Some(owner_name) = *public_owner
                && !data.is_public
                && !data_file.origin.is_toolchain()
            {
                return Err(unavailable(format!(
                    "private declaration `{}` in the public contract of `{owner_name}`",
                    data.name.as_str(ast)
                )));
            }
            let variant = ast
                .items
                .data_members(data.members)
                .iter()
                .filter_map(|member| match member {
                    DataMember::Variant(variant) => Some(variant),
                    DataMember::Field(_) | DataMember::Retired(_) => None,
                })
                .nth(ordinal as usize)
                .ok_or_else(incomplete)?;
            let subject = if matches!(
                ast.expressions.expression(test.value),
                ExpressionNode::Call(_)
            ) {
                self.contract_argument(declarations, files, test.value, depth + 1)?
            } else {
                self.place_expression(declarations, test.value)?.0
            };
            let data_path = format!(
                "{}::{}",
                data_file.logical_filename().map_err(unavailable)?,
                data.name.as_str(ast)
            );
            let mut case = super::declarations::nominal_identity_from_parts(
                data_file,
                &data_path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            case.path.push_str("::");
            case.path.push_str(variant.name.as_str(ast));
            return Ok(Expression::CaseMembership {
                subject: Box::new(subject),
                case,
            });
        }
        if let ExpressionNode::Unary(unary) = syntax.ast.expressions.expression(handle)
            && unary.operator == UnaryOperator::LogicalNot
        {
            return Ok(Expression::Unary {
                operator: PackageReviewContractUnaryOperator::LogicalNot,
                operand: Box::new(self.predicate(declarations, unary.operand, depth + 1)?),
            });
        }
        let ExpressionNode::Binary(binary) = syntax.ast.expressions.expression(handle) else {
            if let (
                Scope::Callable(
                    state,
                    kind,
                    files,
                    public_owner,
                    owner_parameters,
                    type_parameters,
                    arm_bindings,
                    owner_trait_arguments,
                ),
                ExpressionNode::Match(match_expr),
            ) = (self, syntax.ast.expressions.expression(handle))
            {
                use review_evidence::record::{
                    PackageReviewMatchArm, PackageReviewMatchField, PackageReviewMatchFieldAction,
                    PackageReviewMatchPattern,
                };
                use syntax_trees::expression::{MatchFieldAction, MatchPattern};
                let ast = &syntax.ast;
                let incomplete = || unavailable("a contract match expression");
                let subject_handles = ast.expressions.match_subject_values(*match_expr);
                let mut subjects = Vec::new();
                for subject_handle in subject_handles {
                    let (subject_expr, _) = self.place_expression(declarations, subject_handle)?;
                    subjects.push(subject_expr);
                }
                let captures = ast.expressions.match_captures(*match_expr);
                let mut arms = Vec::new();
                for arm in ast.expressions.match_arms(match_expr.arms) {
                    if arm.guard.is_valid() {
                        return Err(incomplete());
                    }
                    let mut local_bindings: Vec<MatchArmCaptureBinding> = arm_bindings.to_vec();
                    let mut patterns = Vec::new();
                    for (subject_depth, pattern) in ast
                        .expressions
                        .match_patterns(arm.patterns)
                        .iter()
                        .enumerate()
                    {
                        match pattern {
                            MatchPattern::Wildcard => {
                                patterns.push(PackageReviewMatchPattern::Wildcard);
                            }
                            MatchPattern::Destructure(dest) => {
                                if dest.subject_binding.is_valid()
                                    || dest.application_type.is_valid()
                                    || dest.guard.is_valid()
                                    || !dest.proof_selectors.is_empty()
                                    || !dest.head.is_valid()
                                {
                                    return Err(incomplete());
                                }
                                let (parent, ordinal) = syntax
                                    .resolved
                                    .expression_symbol(&syntax.dense_index, dest.head)
                                    .and_then(|sym| syntax.resolved.variant_owner(sym))
                                    .ok_or_else(incomplete)?;
                                let mut owners =
                                    ast.root_item_handles().iter().copied().filter(|&item| {
                                        syntax.resolved.item_symbol(&syntax.dense_index, item)
                                            == Some(parent)
                                    });
                                let (Some(data_handle), None) = (owners.next(), owners.next())
                                else {
                                    return Err(incomplete());
                                };
                                let syntax_trees::item::Item::Data(data) =
                                    ast.root_item(data_handle)
                                else {
                                    return Err(incomplete());
                                };
                                let data_file = files
                                    .file_at(data.name.source_span())
                                    .filter(|f| files.source_is_selected(f.source_id))
                                    .ok_or_else(incomplete)?;
                                if let Some(owner_name) = *public_owner
                                    && !data.is_public
                                    && !data_file.origin.is_toolchain()
                                {
                                    return Err(unavailable(format!(
                                        "private declaration `{}` in the public contract of `{owner_name}`",
                                        data.name.as_str(ast)
                                    )));
                                }
                                let variant = ast
                                    .items
                                    .data_members(data.members)
                                    .iter()
                                    .filter_map(|member| match member {
                                        DataMember::Variant(variant) => Some(variant),
                                        DataMember::Field(_) | DataMember::Retired(_) => None,
                                    })
                                    .nth(ordinal as usize)
                                    .ok_or_else(incomplete)?;
                                let data_path = format!(
                                    "{}::{}",
                                    data_file.logical_filename().map_err(unavailable)?,
                                    data.name.as_str(ast)
                                );
                                let mut case_identity =
                                    super::declarations::nominal_identity_from_parts(
                                        data_file,
                                        &data_path,
                                        files.toolchain_source_identities().map_err(unavailable)?,
                                    )?;
                                case_identity.path.push_str("::");
                                case_identity.path.push_str(variant.name.as_str(ast));
                                let capture =
                                    *captures.get(subject_depth).ok_or_else(incomplete)?;
                                local_bindings.push(MatchArmCaptureBinding {
                                    capture,
                                    depth: subject_depth as u32,
                                    case_identity: case_identity.clone(),
                                    payload: variant.payload,
                                });
                                let payload_fields = ast.items.data_payload_fields(variant.payload);
                                let mut fields = Vec::new();
                                for match_field in ast.expressions.match_fields(dest.fields) {
                                    let field_name = match_field.member.as_str(ast);
                                    let _payload_field = payload_fields
                                        .iter()
                                        .find(|f| f.name.as_str(ast) == field_name)
                                        .ok_or_else(incomplete)?;
                                    let mut field_identity = case_identity.clone();
                                    field_identity.path.push_str("::");
                                    field_identity.path.push_str(field_name);
                                    let action = match &match_field.action {
                                        MatchFieldAction::Waive => {
                                            PackageReviewMatchFieldAction::Waive
                                        }
                                        MatchFieldAction::Bind(_) => {
                                            PackageReviewMatchFieldAction::Bind
                                        }
                                        MatchFieldAction::Equal(_) => return Err(incomplete()),
                                    };
                                    fields.push(PackageReviewMatchField {
                                        field: field_identity,
                                        case_component: true,
                                        action,
                                    });
                                }
                                patterns.push(PackageReviewMatchPattern::Destructure {
                                    head: Some(case_identity),
                                    application_type: None,
                                    fields,
                                    has_rest: dest.has_rest,
                                    guard: None,
                                });
                            }
                            MatchPattern::Value(_) => return Err(incomplete()),
                        }
                    }
                    let child_scope = Scope::Callable(
                        state,
                        *kind,
                        files,
                        *public_owner,
                        owner_parameters,
                        type_parameters,
                        &local_bindings,
                        owner_trait_arguments,
                    );
                    let value = child_scope.predicate(declarations, arm.value, depth + 1)?;
                    arms.push(PackageReviewMatchArm {
                        patterns,
                        guard: None,
                        value,
                    });
                }
                return Ok(Expression::Match { subjects, arms });
            }
            if let ExpressionNode::Call(call) = syntax.ast.expressions.expression(handle) {
                match self {
                    Scope::Callable(_, _, files, public_owner, _, _, _, _) => {
                        if let Some(expr) = self.proof_or_callback_predicate_call(
                            declarations,
                            files,
                            handle,
                            call,
                            depth,
                        )? {
                            return Ok(expr);
                        }
                        if let Some(expr) = self.mathematical_predicate_call(
                            declarations,
                            files,
                            public_owner.is_some(),
                            handle,
                            call,
                        )? {
                            return Ok(expr);
                        }
                        return self.machine_predicate_call(
                            declarations,
                            files,
                            public_owner.is_some(),
                            handle,
                            call,
                        );
                    }
                    Scope::Domain(_, files)
                    | Scope::MathematicalDefinition(_, _, files)
                    | Scope::Data(_, _, _, files) => {
                        if let Some(expr) = self.proof_or_callback_predicate_call(
                            declarations,
                            files,
                            handle,
                            call,
                            depth,
                        )? {
                            return Ok(expr);
                        }
                        if let Some(expr) = self.mathematical_predicate_call(
                            declarations,
                            files,
                            true,
                            handle,
                            call,
                        )? {
                            return Ok(expr);
                        }
                        return self.machine_predicate_call(
                            declarations,
                            files,
                            true,
                            handle,
                            call,
                        );
                    }
                }
            }
            if matches!(
                syntax.ast.expressions.expression(handle),
                ExpressionNode::Name { .. }
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Boolean(_)
            ) {
                let (expression, carrier) = self.operand(declarations, handle)?;
                return if carrier == OperandType::Boolean {
                    Ok(expression)
                } else {
                    Err(unavailable("a boolean predicate"))
                };
            }
            return Err(unavailable(match self {
                Scope::Data(..) => "a complete public contract-call signature",
                Scope::Domain(..) => "a complete public domain predicate",
                Scope::Callable(..) => "the checked named target of a contract call",
                Scope::MathematicalDefinition(..) => "a complete public mathematical definition",
            }));
        };
        if binary.negation
            || syntax
                .resolved
                .call_route_for_expression(&syntax.dense_index, handle)
                .is_some()
        {
            return Err(unavailable("the declared comparison operation"));
        }
        let operator = match binary.operator {
            BinaryOperator::And | BinaryOperator::Or => {
                return Ok(Expression::Binary {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    operator: if binary.operator == BinaryOperator::And {
                        Comparison::And
                    } else {
                        Comparison::Or
                    },
                    left: Box::new(self.predicate(declarations, binary.left, depth + 1)?),
                    right: Box::new(self.predicate(declarations, binary.right, depth + 1)?),
                });
            }
            BinaryOperator::Equal => Comparison::Equal,
            BinaryOperator::NotEqual => Comparison::NotEqual,
            BinaryOperator::Less => Comparison::Less,
            BinaryOperator::LessOrEqual => Comparison::LessOrEqual,
            BinaryOperator::Greater => Comparison::Greater,
            BinaryOperator::GreaterOrEqual => Comparison::GreaterOrEqual,
            BinaryOperator::Add
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::Divide
            | BinaryOperator::Modulo
            | BinaryOperator::Multiply
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::Subtract => return Err(unavailable("the predicate operation")),
        };
        let operand = |handle, expected| {
            use numeric_literals::FloatFormat;
            use review_evidence::record::PackageReviewFloatLiteral;
            let ExpressionNode::Float(spelling) = syntax.ast.expressions.expression(handle) else {
                return self.arithmetic_operand(declarations, handle, depth + 1);
            };
            let literal = spelling
                .literal(&syntax.ast)
                .ok_or_else(|| unavailable("the floating comparison literal"))?;
            let format = literal
                .landing()
                .or(expected)
                .ok_or_else(|| unavailable("the checked floating comparison width"))?;
            let value = match format {
                FloatFormat::F32 => PackageReviewFloatLiteral::F32(literal.f32_bits()),
                FloatFormat::F64 => PackageReviewFloatLiteral::F64(literal.value_f64().to_bits()),
            };
            Ok((Expression::Float(value), OperandType::Float(format)))
        };
        // Evaluate the non-literal side first when the left operand is an unsuffixed
        // float literal so we can infer its f32/f64 width from the peer operand.
        let (left, right) = if matches!(
            syntax.ast.expressions.expression(binary.left),
            ExpressionNode::Float(_)
        ) {
            let right = operand(binary.right, None)?;
            (operand(binary.left, right.1.float_format())?, right)
        } else {
            let left = operand(binary.left, None)?;
            let right = operand(binary.right, left.1.float_format())?;
            (left, right)
        };
        if !left.1.comparable(right.1) {
            return Err(unavailable(
                "a comparison whose clause operand types differ",
            ));
        }
        if left.1 == OperandType::Boolean
            && !matches!(operator, Comparison::Equal | Comparison::NotEqual)
        {
            return Err(unavailable("an ordered Boolean comparison"));
        }
        Ok(Expression::Binary {
            meaning: PackageReviewContractOperatorMeaning::Builtin,
            operator,
            left: Box::new(left.0),
            right: Box::new(right.0),
        })
    }

    fn mathematical_predicate_call(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        public_contract: bool,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Result<Option<Expression>, Vec<Diagnostic>> {
        use review_evidence::record::{
            PackageReviewContractCallTarget, PackageReviewContractStaticArgument,
            PackageReviewTypeIdentity,
        };
        use syntax_trees::item::{
            MathematicalDefinitionBody, MathematicalTypeNode, TypeParameterKind,
        };
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || {
            unavailable(match self {
                Scope::Data(..) => "a complete public contract-call signature",
                Scope::Domain(..) => "a complete public domain predicate",
                Scope::Callable(..) => "the checked named target of a contract call",
                Scope::MathematicalDefinition(..) => "a complete public mathematical definition",
            })
        };
        let Some(symbol) = syntax
            .resolved
            .expression_symbol(&syntax.dense_index, handle)
            .or_else(|| {
                syntax
                    .resolved
                    .expression_symbol(&syntax.dense_index, call.callee)
            })
        else {
            return Ok(None);
        };
        let mut matches = syntax
            .resolved
            .mathematical_definitions
            .iter()
            .filter_map(|&(candidate, definition)| (candidate == symbol).then_some(definition));
        let Some(definition_handle) = matches.next() else {
            return Ok(None);
        };
        if matches.next().is_some() {
            return Err(incomplete());
        }
        if call.receiver.is_valid()
            || !call.lifetime_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
        {
            return Err(incomplete());
        }
        let definition = ast.root_mathematical_definition(definition_handle);
        let file = files
            .file_at(definition.name.source_span())
            .filter(|file| {
                files.source_is_selected(file.source_id)
                    && (file.origin.is_toolchain() || file.package_identity.is_some())
            })
            .ok_or_else(incomplete)?;
        if (public_contract && !definition.is_public && !file.origin.is_toolchain())
            || !matches!(definition.body, MathematicalDefinitionBody::Definition(_))
        {
            return Err(incomplete());
        }
        let MathematicalTypeNode::Ordinary(result) = ast.items.mathematical_type(definition.result)
        else {
            return Err(incomplete());
        };
        let is_proof_type = syntax.resolved.is_strict_type(&syntax.dense_index, *result)
            || match ast.type_references.type_reference(*result) {
                TypeReferenceNode::Generic { base_name, .. } => {
                    let members = std::slice::from_ref(base_name);
                    super::domains::library_member(
                        declarations,
                        files,
                        members,
                        &["language", "core", "proof", "foundation"],
                        "Type",
                    ) || super::domains::library_member(
                        declarations,
                        files,
                        members,
                        &["language", "core", "proof", "foundation"],
                        "Strict",
                    )
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => false,
            };
        if !matches!(
            ast.type_references.type_reference(*result),
            TypeReferenceNode::Generic { .. }
        ) || !is_proof_type
        {
            return Err(incomplete());
        }
        let type_parameters = ast.items.type_parameters(definition.type_parameters);
        let call_static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
            if call.machine_arguments.is_empty()
                && call.callee.is_valid()
                && let ExpressionNode::Name {
                    application: Some(application),
                    ..
                } = ast.expressions.expression(call.callee)
            {
                &application.arguments
            } else {
                &call.machine_arguments
            };
        if call_static_arguments.len() != type_parameters.len() {
            return Err(incomplete());
        }
        let mut static_arguments = Vec::with_capacity(type_parameters.len());
        for (parameter, argument) in type_parameters.iter().zip(call_static_arguments.iter()) {
            match parameter.kind {
                TypeParameterKind::Type => {
                    let canonical = if argument.type_reference.is_valid() {
                        super::callables::declared_type(
                            declarations,
                            files,
                            argument.type_reference,
                            self.public_owner(),
                        )?
                    } else if argument.application.is_none()
                        && argument.const_literal.is_none()
                        && argument.evidence_projection.is_none()
                        && let [ident] = argument.path.as_ref()
                        && let Some(scalar) = primitive_operand_type(ident.as_str(ast))
                    {
                        let _ = scalar;
                        application_identity::type_identity::compiler_type_identity(
                            ident.as_str(ast),
                        )
                    } else {
                        return Err(incomplete());
                    };
                    static_arguments.push(PackageReviewContractStaticArgument::Type(
                        PackageReviewTypeIdentity { canonical },
                    ));
                }
                TypeParameterKind::Const { .. } => {
                    if let Some(literal) = &argument.const_literal {
                        let decimal = literal.value_bignum().ok_or_else(incomplete)?.to_string();
                        static_arguments
                            .push(PackageReviewContractStaticArgument::ConstInteger(decimal));
                    } else if let [ident] = argument.path.as_ref() {
                        match ident.as_str(ast) {
                            "true" => static_arguments
                                .push(PackageReviewContractStaticArgument::ConstBoolean(true)),
                            "false" => static_arguments
                                .push(PackageReviewContractStaticArgument::ConstBoolean(false)),
                            _ => return Err(incomplete()),
                        }
                    } else {
                        return Err(incomplete());
                    }
                }
                TypeParameterKind::Implementation
                | TypeParameterKind::Value { .. }
                | TypeParameterKind::Proof { .. }
                | TypeParameterKind::Machine { .. }
                | TypeParameterKind::Proposition { .. }
                | TypeParameterKind::SomeType => return Err(incomplete()),
            }
        }
        let parameters = ast.items.mathematical_parameters(definition.parameters);
        let actual = ast.expressions.expression_handles(call.arguments);
        if actual.len() != parameters.len() {
            return Err(incomplete());
        }
        let mut arguments = Vec::with_capacity(actual.len());
        for (&argument, &parameter) in actual.iter().zip(parameters) {
            let parameter = ast.items.mathematical_parameter(parameter);
            let MathematicalTypeNode::Ordinary(reference) =
                ast.items.mathematical_type(parameter.ty)
            else {
                return Err(incomplete());
            };
            let expected_scalar = match ast.type_references.type_reference(*reference) {
                TypeReferenceNode::Named(name) => {
                    if let Some(type_param_index) = type_parameters.iter().position(|tp| {
                        matches!(tp.kind, TypeParameterKind::Type)
                            && tp.name.as_str(ast) == name.as_str(ast)
                    }) {
                        let static_arg = &call_static_arguments[type_param_index];
                        if static_arg.type_reference.is_valid() {
                            comparison_scalar(declarations, static_arg.type_reference).ok()
                        } else if let [ident] = static_arg.path.as_ref() {
                            primitive_operand_type(ident.as_str(ast))
                        } else {
                            None
                        }
                    } else {
                        comparison_scalar(declarations, *reference).ok()
                    }
                }
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => comparison_scalar(declarations, *reference).ok(),
            };
            if let Some(expected) = expected_scalar {
                let (value, carrier) = self.operand(declarations, argument)?;
                if !carrier.compatible(expected) {
                    return Err(unavailable("a predicate whose clause operand types differ"));
                }
                arguments.push(value);
            } else {
                let value = self.contract_argument(declarations, files, argument, 0)?;
                arguments.push(value);
            }
        }
        let path = format!(
            "{}::{}",
            file.logical_filename().map_err(unavailable)?,
            definition.name.as_str(ast)
        );
        let identity = super::declarations::nominal_identity_from_parts(
            file,
            &path,
            files.toolchain_source_identities().map_err(unavailable)?,
        )?;
        Ok(Some(Expression::Call {
            receiver: None,
            target: PackageReviewContractCallTarget::Nominal(identity),
            static_arguments,
            evidence_arguments: Vec::new(),
            arguments,
        }))
    }

    /// A callable clause may state a premise as a call to a checked Boolean
    /// machine in the same package (`requires premise(kept)`). Review keeps
    /// the call by the callee's nominal identity; the callee's own record
    /// carries its contract and effects. Every other call target, any
    /// static or evidence argument, and a private callee named by a public
    /// contract remain incomplete.
    fn files(&self) -> &'a SourceMap {
        match self {
            Scope::Data(_, _, _, files)
            | Scope::Domain(_, files)
            | Scope::Callable(_, _, files, _, _, _, _, _)
            | Scope::MathematicalDefinition(_, _, files) => files,
        }
    }

    fn public_owner(&self) -> Option<&'a str> {
        match self {
            Scope::Data(identity, _, _, _) => Some(identity.path.as_str()),
            Scope::Domain(..) => None,
            Scope::Callable(_, _, _, public_owner, _, _, _, _) => *public_owner,
            Scope::MathematicalDefinition(_, owner, _) => Some(*owner),
        }
    }

    fn machine_predicate_call(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        public_contract: bool,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
    ) -> Result<Expression, Vec<Diagnostic>> {
        let (expr, carrier) =
            self.machine_value_call(declarations, files, public_contract, handle, call, 0)?;
        if carrier != OperandType::Boolean {
            return Err(unavailable("a boolean predicate"));
        }
        Ok(expr)
    }

    fn proof_or_callback_predicate_call(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        depth: usize,
    ) -> Result<Option<Expression>, Vec<Diagnostic>> {
        use review_evidence::record::{
            PackageReviewContractCallTarget, PackageReviewContractStaticArgument,
        };
        use syntax_trees::item::TypeParameterKind;
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || unavailable("the checked named target of a contract call");

        // 1. Callback result relation: `Read::ensures(args...)` where `Read` is a const machine binder.
        if let Scope::Callable(_, _, _, _, owner_parameters, type_parameters, _, _) = self
            && syntax
                .resolved
                .call_route_for_expression(&syntax.dense_index, handle)
                .is_some()
        {
            let binder_name = if call.target_is_static
                && call.target.as_str(ast) == "ensures"
                && call.receiver.is_valid()
                && let ExpressionNode::Name {
                    members,
                    application: None,
                } = ast.expressions.expression(call.receiver)
                && let [binder_ident] = ast.expressions.identifier_path_members(*members)
            {
                Some(binder_ident.as_str(ast))
            } else if !call.receiver.is_valid()
                && call.callee.is_valid()
                && let ExpressionNode::Name {
                    members,
                    application: None,
                } = ast.expressions.expression(call.callee)
                && let [binder_ident, method_ident] =
                    ast.expressions.identifier_path_members(*members)
                && method_ident.as_str(ast) == "ensures"
            {
                Some(binder_ident.as_str(ast))
            } else {
                None
            };
            if let Some(binder_name) = binder_name {
                if !call.lifetime_arguments.is_empty()
                    || !call.machine_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                {
                    return Err(incomplete());
                }
                let binder_ordinal = owner_parameters
                    .iter()
                    .chain(type_parameters.iter())
                    .position(|param| {
                        matches!(param.kind, TypeParameterKind::Const { .. })
                            && param.name.as_str(ast) == binder_name
                    })
                    .ok_or_else(incomplete)?;
                let mut arguments = Vec::new();
                for &arg in ast.expressions.expression_handles(call.arguments) {
                    arguments.push(self.contract_argument(declarations, files, arg, depth + 1)?);
                }
                return Ok(Some(Expression::CallbackResultRelation {
                    binder: u32::try_from(binder_ordinal).map_err(|_| incomplete())?,
                    arguments,
                }));
            }
        }

        // 2. Compiler-owned proof kernel atoms: `|proof|::Identity::<T>(lhs, rhs)` and `|relation|::IsMere(prop)`.
        if call.callee.is_valid()
            && let ExpressionNode::Name {
                members,
                application,
            } = ast.expressions.expression(call.callee)
        {
            let path = ast.expressions.identifier_path_members(*members);
            if super::domains::library_member(
                declarations,
                files,
                path,
                &["language", "core", "proof", "foundation"],
                "Identity",
            ) {
                if call.receiver.is_valid()
                    || !call.lifetime_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                {
                    return Err(incomplete());
                }
                let static_args_slice: &[syntax_trees::expression::StaticMachineArgument] =
                    if call.machine_arguments.is_empty()
                        && let Some(app) = application
                    {
                        &app.arguments
                    } else {
                        &call.machine_arguments
                    };
                let [type_arg] = static_args_slice else {
                    return Err(incomplete());
                };
                let canonical = self.render_contract_static_type(declarations, files, type_arg)?;
                let actual = ast.expressions.expression_handles(call.arguments);
                if actual.len() != 2 {
                    return Err(incomplete());
                }
                let lhs = self.contract_argument(declarations, files, actual[0], depth + 1)?;
                let rhs = self.contract_argument(declarations, files, actual[1], depth + 1)?;
                return Ok(Some(Expression::Call {
                    receiver: None,
                    target: PackageReviewContractCallTarget::ProofView {
                        name: "proof::Identity".to_owned(),
                    },
                    static_arguments: vec![PackageReviewContractStaticArgument::Type(
                        PackageReviewTypeIdentity { canonical },
                    )],
                    evidence_arguments: Vec::new(),
                    arguments: vec![lhs, rhs],
                }));
            }
            if super::domains::library_member(
                declarations,
                files,
                path,
                &["language", "core", "proof", "relation"],
                "IsMere",
            ) {
                if call.receiver.is_valid()
                    || !call.lifetime_arguments.is_empty()
                    || !call.machine_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                {
                    return Err(incomplete());
                }
                let [inner] = ast.expressions.expression_handles(call.arguments) else {
                    return Err(incomplete());
                };
                let inner_expr = self.predicate(declarations, *inner, depth + 1)?;
                return Ok(Some(Expression::Call {
                    receiver: None,
                    target: PackageReviewContractCallTarget::ProofView {
                        name: "relation::IsMere".to_owned(),
                    },
                    static_arguments: Vec::new(),
                    evidence_arguments: Vec::new(),
                    arguments: vec![inner_expr],
                }));
            }
        }
        Ok(None)
    }

    fn render_contract_static_type(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        argument: &syntax_trees::expression::StaticMachineArgument,
    ) -> Result<String, Vec<Diagnostic>> {
        use application_identity::type_identity::{
            encoding::{atom, byte_atom, compound},
            vocabulary::{Label, NameForm, OwnerForm, TypeForm},
        };
        use review_evidence::record::PackageReviewNominalOwner;
        use syntax_trees::item::Item;
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || unavailable("the checked named target of a contract call");
        if argument.type_reference.is_valid() {
            if let Scope::Callable(_, _, _, public_owner, owner_params, type_params, _, _) = self
                && (!owner_params.is_empty() || !type_params.is_empty())
            {
                let mut regions = super::traits::TraitRegions {
                    names: &[],
                    count: 0,
                };
                return super::traits::trait_member_type(
                    declarations,
                    files,
                    owner_params,
                    type_params,
                    argument.type_reference,
                    public_owner.unwrap_or(""),
                    &mut regions,
                    false,
                    0,
                );
            }
            return super::callables::declared_type(
                declarations,
                files,
                argument.type_reference,
                self.public_owner(),
            );
        }
        if argument.const_literal.is_some() || argument.evidence_projection.is_some() {
            return Err(incomplete());
        }
        let last = argument.path.last().ok_or_else(incomplete)?;
        if argument.application.is_none() && argument.path.len() == 1 {
            if primitive_operand_type(last.as_str(ast)).is_some() {
                return Ok(application_identity::type_identity::compiler_type_identity(
                    last.as_str(ast),
                ));
            }
            if let Scope::Callable(_, _, _, _, owner_params, type_params, _, _) = self
                && owner_params.iter().chain(type_params.iter()).any(|param| {
                    matches!(param.kind, syntax_trees::item::TypeParameterKind::Type)
                        && param.name.as_str(ast) == last.as_str(ast)
                })
            {
                return Ok(compound(
                    TypeForm::Named,
                    [atom(Label::Name, last.as_str(ast))],
                ));
            }
        }
        let symbol = syntax
            .resolved
            .static_argument_symbol(&syntax.dense_index, argument)
            .or_else(|| syntax.resolved.static_machine_argument(last.source_span()))
            .ok_or_else(incomplete)?;
        let mut owners = ast.root_item_handles().iter().copied().filter(|&owner| {
            syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
        });
        let (Some(owner), None) = (owners.next(), owners.next()) else {
            return Err(incomplete());
        };
        let (name, is_public) = match ast.root_item(owner) {
            Item::Data(data) => (&data.name, data.is_public),
            Item::Domain(domain) => (&domain.name, domain.is_public),
            Item::TypeAlias(alias) => (&alias.name, alias.is_public),
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Machine(_)
            | Item::Trait(_) => return Err(incomplete()),
        };
        let file = files
            .file_at(name.source_span())
            .filter(|file| {
                files.source_is_selected(file.source_id)
                    && (file.origin.is_toolchain() || file.package_identity.is_some())
            })
            .ok_or_else(incomplete)?;
        if self.public_owner().is_some() && !is_public && !file.origin.is_toolchain() {
            return Err(incomplete());
        }
        let path = format!(
            "{}::{}",
            file.logical_filename().map_err(unavailable)?,
            name.as_str(ast)
        );
        let identity = super::declarations::nominal_identity_from_parts(
            file,
            &path,
            files.toolchain_source_identities().map_err(unavailable)?,
        )?;
        let owner_atom = match &identity.owner {
            PackageReviewNominalOwner::Package(package) => {
                byte_atom(OwnerForm::Package, &package.digest())
            }
            PackageReviewNominalOwner::ToolchainSource(source) => {
                byte_atom(OwnerForm::ToolchainSource, &source.digest)
            }
            PackageReviewNominalOwner::Unresolved => return Err(incomplete()),
        };
        let nominal = compound(
            NameForm::Nominal,
            [owner_atom, atom(Label::Path, &identity.path)],
        );
        if let Some(app) = argument.application.as_ref() {
            if app.member.is_valid() || !app.lifetime_arguments.is_empty() {
                return Err(incomplete());
            }
            let mut parts = Vec::with_capacity(1 + app.arguments.len());
            parts.push(atom(Label::Name, &nominal));
            for sub in app.arguments.iter() {
                parts.push(self.render_contract_static_type(declarations, files, sub)?);
            }
            Ok(compound(TypeForm::Generic, parts))
        } else {
            Ok(compound(TypeForm::Named, [atom(Label::Name, &nominal)]))
        }
    }

    fn contract_argument(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        handle: ExpressionHandle,
        depth: usize,
    ) -> Result<Expression, Vec<Diagnostic>> {
        use language_core::ReferenceAccess;
        use numeric_literals::FloatFormat;
        use review_evidence::record::{
            PackageReviewContractCallTarget, PackageReviewFloatLiteral,
            PackageReviewReferenceAccess,
        };
        if depth > 64 {
            return Err(unavailable("the checked named target of a contract call"));
        }
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || unavailable("the checked named target of a contract call");
        match ast.expressions.expression(handle) {
            ExpressionNode::Cast(cast_handle) => {
                let cast = ast.expressions.cast(*cast_handle);
                use language_core::cast_form::CastForm;
                use review_evidence::record::{
                    PackageReviewArithmeticDomain, PackageReviewCastForm,
                };
                if let Ok((expr, _)) = self.arithmetic_operand(declarations, handle, depth + 1) {
                    return Ok(expr);
                }
                if cast.form == CastForm::Value
                    && cast.semantic_domain.is_empty()
                    && cast.semantic_domain_arguments.is_empty()
                    && cast.target_type.is_valid()
                {
                    let value_expr =
                        self.contract_argument(declarations, files, cast.value, depth + 1)?;
                    let canonical = super::callables::declared_type(
                        declarations,
                        files,
                        cast.target_type,
                        self.public_owner(),
                    )?;
                    return Ok(Expression::Cast {
                        value: Box::new(value_expr),
                        target: PackageReviewTypeIdentity { canonical },
                        arithmetic_domain: PackageReviewArithmeticDomain::Exact,
                        semantic_domain: None,
                        semantic_domain_arguments: Vec::new(),
                        form: PackageReviewCastForm::Value,
                    });
                }
                Err(incomplete())
            }
            ExpressionNode::Borrow(borrow) => {
                let access = match borrow.access {
                    ReferenceAccess::Shared => PackageReviewReferenceAccess::Shared,
                    ReferenceAccess::Mutable => PackageReviewReferenceAccess::Mutable,
                    ReferenceAccess::WriteOnly => PackageReviewReferenceAccess::WriteOnly,
                };
                let target =
                    self.contract_argument(declarations, files, borrow.target, depth + 1)?;
                Ok(Expression::Reference {
                    access,
                    target: Box::new(target),
                })
            }
            ExpressionNode::Indexed(indexed) => {
                let collection =
                    self.contract_argument(declarations, files, indexed.collection, depth + 1)?;
                let (index_expr, index_carrier) =
                    self.arithmetic_operand(declarations, indexed.index, depth + 1)?;
                if !matches!(
                    index_carrier,
                    OperandType::Integer(_) | OperandType::Literal(_)
                ) {
                    return Err(unavailable("an integer collection index"));
                }
                Ok(Expression::Indexed {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    collection: Box::new(collection),
                    index: Box::new(index_expr),
                })
            }
            ExpressionNode::Float(spelling) => {
                let literal = spelling
                    .literal(ast)
                    .ok_or_else(|| unavailable("the floating comparison literal"))?;
                let format = literal.landing().unwrap_or(FloatFormat::F64);
                let value = match format {
                    FloatFormat::F32 => PackageReviewFloatLiteral::F32(literal.f32_bits()),
                    FloatFormat::F64 => {
                        PackageReviewFloatLiteral::F64(literal.value_f64().to_bits())
                    }
                };
                Ok(Expression::Float(value))
            }
            ExpressionNode::Name {
                application: None, ..
            } if syntax
                .resolved
                .expression_symbol(&syntax.dense_index, handle)
                .and_then(|sym| syntax.resolved.variant_owner(sym))
                .is_some() =>
            {
                let (parent, ordinal) = syntax
                    .resolved
                    .expression_symbol(&syntax.dense_index, handle)
                    .and_then(|sym| syntax.resolved.variant_owner(sym))
                    .ok_or_else(incomplete)?;
                let mut owners = ast.root_item_handles().iter().copied().filter(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
                });
                let (Some(data_handle), None) = (owners.next(), owners.next()) else {
                    return Err(incomplete());
                };
                let syntax_trees::item::Item::Data(data) = ast.root_item(data_handle) else {
                    return Err(incomplete());
                };
                let data_file = files
                    .file_at(data.name.source_span())
                    .filter(|f| files.source_is_selected(f.source_id))
                    .ok_or_else(incomplete)?;
                if self.public_owner().is_some()
                    && !data.is_public
                    && !data_file.origin.is_toolchain()
                {
                    return Err(incomplete());
                }
                let variant = ast
                    .items
                    .data_members(data.members)
                    .iter()
                    .filter_map(|m| match m {
                        DataMember::Variant(v) => Some(v),
                        DataMember::Field(_) | DataMember::Retired(_) => None,
                    })
                    .nth(ordinal as usize)
                    .ok_or_else(incomplete)?;
                let data_path = format!(
                    "{}::{}",
                    data_file.logical_filename().map_err(unavailable)?,
                    data.name.as_str(ast)
                );
                let data_identity = super::declarations::nominal_identity_from_parts(
                    data_file,
                    &data_path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                let mut case_identity = data_identity.clone();
                case_identity.path.push_str("::");
                case_identity.path.push_str(variant.name.as_str(ast));
                Ok(Expression::Constructor {
                    data: data_identity,
                    case: Some(case_identity),
                    fields: Vec::new(),
                })
            }
            ExpressionNode::StructLiteral(literal_handle) => {
                let literal = ast.expressions.struct_literal(*literal_handle);
                let (parent, ordinal) = syntax
                    .resolved
                    .expression_symbol(&syntax.dense_index, handle)
                    .and_then(|sym| {
                        syntax
                            .resolved
                            .variant_owner(sym)
                            .map(|(p, o)| (p, Some(o)))
                            .or(Some((sym, None)))
                    })
                    .ok_or_else(incomplete)?;
                let mut owners = ast.root_item_handles().iter().copied().filter(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
                });
                let (Some(data_handle), None) = (owners.next(), owners.next()) else {
                    return Err(incomplete());
                };
                let syntax_trees::item::Item::Data(data) = ast.root_item(data_handle) else {
                    return Err(incomplete());
                };
                let data_file = files
                    .file_at(data.name.source_span())
                    .filter(|f| files.source_is_selected(f.source_id))
                    .ok_or_else(incomplete)?;
                if self.public_owner().is_some()
                    && !data.is_public
                    && !data_file.origin.is_toolchain()
                {
                    return Err(incomplete());
                }
                let data_path = format!(
                    "{}::{}",
                    data_file.logical_filename().map_err(unavailable)?,
                    data.name.as_str(ast)
                );
                let data_identity = super::declarations::nominal_identity_from_parts(
                    data_file,
                    &data_path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                let case_identity = if let Some(ord) = ordinal {
                    let variant = ast
                        .items
                        .data_members(data.members)
                        .iter()
                        .filter_map(|m| match m {
                            DataMember::Variant(v) => Some(v),
                            DataMember::Field(_) | DataMember::Retired(_) => None,
                        })
                        .nth(ord as usize)
                        .ok_or_else(incomplete)?;
                    let mut c = data_identity.clone();
                    c.path.push_str("::");
                    c.path.push_str(variant.name.as_str(ast));
                    Some(c)
                } else {
                    None
                };
                let mut fields = Vec::new();
                for field in ast.expressions.struct_fields(literal.fields) {
                    let mut f_id = case_identity.as_ref().unwrap_or(&data_identity).clone();
                    f_id.path.push_str("::");
                    f_id.path.push_str(field.name.as_str(ast));
                    let value =
                        self.contract_argument(declarations, files, field.value, depth + 1)?;
                    fields.push(review_evidence::record::PackageReviewConstructorField {
                        field: f_id,
                        value,
                    });
                }
                fields.sort_by(|left, right| left.field.cmp(&right.field));
                Ok(Expression::Constructor {
                    data: data_identity,
                    case: case_identity,
                    fields,
                })
            }
            ExpressionNode::Call(_) if declarations.is_integer_embed(handle) => {
                let (expr, _) = self.arithmetic_operand(declarations, handle, depth + 1)?;
                Ok(expr)
            }
            ExpressionNode::Call(call) => {
                // Content proof builtins: `old(@place)` and `separate(a, b, ...)`.
                if call.callee.is_valid()
                    && !call.receiver.is_valid()
                    && call.lifetime_arguments.is_empty()
                    && call.machine_arguments.is_empty()
                    && call.evidence_arguments.is_empty()
                    && let ExpressionNode::Name {
                        members,
                        application: None,
                    } = ast.expressions.expression(call.callee)
                    && let [ident] = ast.expressions.identifier_path_members(*members)
                {
                    let builtin = match ident.as_str(ast) {
                        "old" => Some(symbols::BuiltinFunction::ContentOld),
                        "separate" => Some(symbols::BuiltinFunction::ContentSeparate),
                        "remainder" => Some(symbols::BuiltinFunction::MeasureRemainder),
                        _ => None,
                    };
                    if let Some(builtin) = builtin {
                        let mut arguments = Vec::new();
                        for &arg in ast.expressions.expression_handles(call.arguments) {
                            arguments.push(self.contract_argument(
                                declarations,
                                files,
                                arg,
                                depth + 1,
                            )?);
                        }
                        return Ok(Expression::Call {
                            receiver: None,
                            target: PackageReviewContractCallTarget::BuiltinFunction(builtin),
                            static_arguments: Vec::new(),
                            evidence_arguments: Vec::new(),
                            arguments,
                        });
                    }
                }
                if let Some(expr) = self.mathematical_predicate_call(
                    declarations,
                    files,
                    self.public_owner().is_some(),
                    handle,
                    call,
                )? {
                    return Ok(expr);
                }
                let (expr, _) = self.machine_call_inner(
                    declarations,
                    files,
                    self.public_owner().is_some(),
                    handle,
                    call,
                    depth,
                    true,
                )?;
                Ok(expr)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
            | ExpressionNode::Binary(_)
            | ExpressionNode::Boolean(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Name { .. }
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {
                if let Ok((expr, _)) = self.arithmetic_operand(declarations, handle, depth + 1) {
                    return Ok(expr);
                }
                let (expr, _) = self.place_expression(declarations, handle)?;
                Ok(expr)
            }
        }
    }

    fn machine_value_call(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        public_contract: bool,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        depth: usize,
    ) -> Result<(Expression, OperandType), Vec<Diagnostic>> {
        let (expr, carrier) = self.machine_call_inner(
            declarations,
            files,
            public_contract,
            handle,
            call,
            depth,
            false,
        )?;
        Ok((
            expr,
            carrier.ok_or_else(|| unavailable("the checked named target of a contract call"))?,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn machine_call_inner(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        public_contract: bool,
        handle: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        depth: usize,
        allow_proof_result: bool,
    ) -> Result<(Expression, Option<OperandType>), Vec<Diagnostic>> {
        use language_core::data_layout_queries::DataLayoutQueryKind;
        use review_evidence::record::{
            PackageReviewContractCallTarget, PackageReviewLayoutQueryKind,
        };

        if depth > 64 {
            return Err(unavailable("the checked named target of a contract call"));
        }
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let incomplete = || unavailable("the checked named target of a contract call");

        if let Some(query) = declarations.data_layout_query(handle) {
            if call.receiver.is_valid()
                || !call.lifetime_arguments.is_empty()
                || !call.evidence_arguments.is_empty()
                || !ast
                    .expressions
                    .expression_handles(call.arguments)
                    .is_empty()
            {
                return Err(incomplete());
            }
            let (owner_parameters, local_parameters) = match self {
                Self::Data(_, data, _, _) => {
                    (ast.items.type_parameters(data.type_parameters), &[][..])
                }
                Self::Domain(domain, _) => {
                    (ast.items.type_parameters(domain.type_parameters), &[][..])
                }
                Self::Callable(_, _, _, _, owner_params, sig_params, _, _) => {
                    (*owner_params, *sig_params)
                }
                Self::MathematicalDefinition(_, _, _) => (&[][..], &[][..]),
            };
            let operand = super::extent::layout_query_operand(
                declarations,
                files,
                self.public_owner(),
                owner_parameters,
                local_parameters,
                call,
            )?;
            let kind = match query {
                DataLayoutQueryKind::Size => PackageReviewLayoutQueryKind::Size,
                DataLayoutQueryKind::Alignment => PackageReviewLayoutQueryKind::Alignment,
            };
            return Ok((
                Expression::LayoutQuery { kind, operand },
                Some(OperandType::Integer(LandedIntegerType::U64)),
            ));
        }

        if (call.receiver.is_valid() && !call.target_is_static)
            || !call.lifetime_arguments.is_empty()
            || !call.machine_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
        {
            return Err(incomplete());
        }
        let symbol = syntax
            .resolved
            .expression_symbol(&syntax.dense_index, handle)
            .or_else(|| {
                syntax
                    .resolved
                    .expression_symbol(&syntax.dense_index, call.callee)
            })
            .ok_or_else(incomplete)?;
        let mut owners = ast.root_item_handles().iter().copied().filter(|&owner| {
            syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
        });
        let root_machine = match (owners.next(), owners.next()) {
            (Some(owner), None) => match ast.root_item(owner) {
                syntax_trees::item::Item::Machine(callee) => Some(callee),
                syntax_trees::item::Item::Capability(_)
                | syntax_trees::item::Item::Conformance(_)
                | syntax_trees::item::Item::Const(_)
                | syntax_trees::item::Item::Data(_)
                | syntax_trees::item::Item::Domain(_)
                | syntax_trees::item::Item::Measure(_)
                | syntax_trees::item::Item::Package(_)
                | syntax_trees::item::Item::Use(_)
                | syntax_trees::item::Item::Trait(_)
                | syntax_trees::item::Item::TypeAlias(_) => None,
            },
            _ => None,
        };
        if root_machine.is_none() {
            // Check conformance methods (`Canonical::multiply`) and trait requirements (`IndexSemiring::multiply`).
            if let Some(conf_symbol) = syntax.resolved.conformance_member_owner(symbol) {
                let mut conf_owners = ast.root_item_handles().iter().copied().filter(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(conf_symbol)
                });
                let (Some(conf_handle), None) = (conf_owners.next(), conf_owners.next()) else {
                    return Err(incomplete());
                };
                let syntax_trees::item::Item::Conformance(conformance) = ast.root_item(conf_handle)
                else {
                    return Err(incomplete());
                };
                let members = ast.items.conformance_members(conformance.members);
                let callee = members
                    .iter()
                    .enumerate()
                    .find_map(|(ordinal, member)| {
                        if syntax
                            .resolved
                            .conformance_member_symbol(conf_symbol.raw(), ordinal)
                            == Some(symbol)
                        {
                            match member {
                                syntax_trees::item::ConformanceMember::Machine(m)
                                | syntax_trees::item::ConformanceMember::Synthesized(m) => Some(m),
                                syntax_trees::item::ConformanceMember::TraitDefault { .. }
                                | syntax_trees::item::ConformanceMember::Selection { .. } => None,
                            }
                        } else {
                            None
                        }
                    })
                    .ok_or_else(incomplete)?;
                let file = files
                    .file_at(callee.name.source_span())
                    .filter(|file| {
                        files.source_is_selected(file.source_id)
                            && (file.origin.is_toolchain() || file.package_identity.is_some())
                    })
                    .ok_or_else(incomplete)?;
                if public_contract && !conformance.is_public && !file.origin.is_toolchain() {
                    return Err(incomplete());
                }
                let state = ast
                    .items
                    .state_handles(callee.states)
                    .first()
                    .map(|&s| ast.items.state(s))
                    .ok_or_else(incomplete)?;
                if !state.return_type.is_valid() {
                    return Err(incomplete());
                }
                let return_carrier = if allow_proof_result {
                    comparison_scalar(declarations, state.return_type).ok()
                } else {
                    Some(comparison_scalar(declarations, state.return_type)?)
                };
                let parameters = ast.items.state_parameters(state.parameters);
                let actual = ast.expressions.expression_handles(call.arguments);
                if actual.len() != parameters.len() {
                    return Err(incomplete());
                }
                let mut arguments = Vec::with_capacity(actual.len());
                for (&argument, &parameter) in actual.iter().zip(parameters) {
                    let parameter = ast.items.state_parameter(parameter);
                    if let Ok(expected) = comparison_scalar(declarations, parameter.type_reference)
                    {
                        let (value, carrier) =
                            self.arithmetic_operand(declarations, argument, depth + 1)?;
                        if !carrier.compatible(expected) {
                            return Err(unavailable(
                                "a predicate whose clause operand types differ",
                            ));
                        }
                        arguments.push(value);
                    } else {
                        arguments.push(self.contract_argument(
                            declarations,
                            files,
                            argument,
                            depth + 1,
                        )?);
                    }
                }
                let conf_name = conformance
                    .alias
                    .as_ref()
                    .map(|id| id.as_str(ast))
                    .unwrap_or_else(|| conformance.trait_name.as_str(ast));
                let path = format!(
                    "{}::{conf_name}::{}",
                    file.logical_filename().map_err(unavailable)?,
                    callee.name.as_str(ast)
                );
                let identity = super::declarations::nominal_identity_from_parts(
                    file,
                    &path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                return Ok((
                    Expression::Call {
                        receiver: None,
                        target: PackageReviewContractCallTarget::Nominal(identity),
                        static_arguments: Vec::new(),
                        evidence_arguments: Vec::new(),
                        arguments,
                    },
                    return_carrier,
                ));
            }
            if let Some((trait_symbol, ordinal)) = syntax.resolved.trait_method(symbol) {
                let mut trait_owners = ast.root_item_handles().iter().copied().filter(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(trait_symbol)
                });
                let (Some(trait_handle), None) = (trait_owners.next(), trait_owners.next()) else {
                    return Err(incomplete());
                };
                let syntax_trees::item::Item::Trait(trait_def) = ast.root_item(trait_handle) else {
                    return Err(incomplete());
                };
                let sig_handle = *ast
                    .items
                    .state_signatures(trait_def.machines)
                    .get(ordinal as usize)
                    .ok_or_else(incomplete)?;
                let sig = ast.items.state_signature(sig_handle);
                let file = files
                    .file_at(trait_def.name.source_span())
                    .filter(|file| {
                        files.source_is_selected(file.source_id)
                            && (file.origin.is_toolchain() || file.package_identity.is_some())
                    })
                    .ok_or_else(incomplete)?;
                if public_contract && !trait_def.is_public && !file.origin.is_toolchain() {
                    return Err(incomplete());
                }
                if !sig.return_type.is_valid() {
                    return Err(incomplete());
                }
                let return_carrier = if allow_proof_result {
                    comparison_scalar(declarations, sig.return_type).ok()
                } else {
                    Some(comparison_scalar(declarations, sig.return_type)?)
                };
                let parameters = ast.items.state_parameters(sig.parameters);
                let actual = ast.expressions.expression_handles(call.arguments);
                if actual.len() != parameters.len() {
                    return Err(incomplete());
                }
                let mut arguments = Vec::with_capacity(actual.len());
                for (&argument, &parameter) in actual.iter().zip(parameters) {
                    let parameter = ast.items.state_parameter(parameter);
                    if let Ok(expected) = comparison_scalar(declarations, parameter.type_reference)
                    {
                        let (value, carrier) =
                            self.arithmetic_operand(declarations, argument, depth + 1)?;
                        if !carrier.compatible(expected) {
                            return Err(unavailable(
                                "a predicate whose clause operand types differ",
                            ));
                        }
                        arguments.push(value);
                    } else {
                        arguments.push(self.contract_argument(
                            declarations,
                            files,
                            argument,
                            depth + 1,
                        )?);
                    }
                }
                let path = format!(
                    "{}::{}::{}",
                    file.logical_filename().map_err(unavailable)?,
                    trait_def.name.as_str(ast),
                    sig.name.as_str(ast)
                );
                let identity = super::declarations::nominal_identity_from_parts(
                    file,
                    &path,
                    files.toolchain_source_identities().map_err(unavailable)?,
                )?;
                return Ok((
                    Expression::Call {
                        receiver: None,
                        target: PackageReviewContractCallTarget::Nominal(identity),
                        static_arguments: Vec::new(),
                        evidence_arguments: Vec::new(),
                        arguments,
                    },
                    return_carrier,
                ));
            }
            return Err(incomplete());
        }
        let callee = root_machine.unwrap();
        let file = files
            .file_at(callee.name.source_span())
            .filter(|file| {
                files.source_is_selected(file.source_id)
                    && (file.origin.is_toolchain() || file.package_identity.is_some())
            })
            .ok_or_else(incomplete)?;
        if callee.bodyless
            && file.origin.is_toolchain()
            && matches!(
                file.logical_filename().ok().as_deref(),
                Some("hardware/x86_64.omg" | "hardware/aarch64.omg")
            )
            && callee.name.as_str(ast) == "cpu_supports"
        {
            let actual = ast.expressions.expression_handles(call.arguments);
            let [argument] = actual else {
                return Err(incomplete());
            };
            let (parent, ordinal) = syntax
                .resolved
                .expression_symbol(&syntax.dense_index, *argument)
                .and_then(|sym| syntax.resolved.variant_owner(sym))
                .ok_or_else(incomplete)?;
            let mut data_owners = ast.root_item_handles().iter().copied().filter(|&item| {
                syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(parent)
            });
            let (Some(data_handle), None) = (data_owners.next(), data_owners.next()) else {
                return Err(incomplete());
            };
            let syntax_trees::item::Item::Data(feature_data) = ast.root_item(data_handle) else {
                return Err(incomplete());
            };
            let variant = ast
                .items
                .data_members(feature_data.members)
                .iter()
                .filter_map(|member| match member {
                    DataMember::Variant(variant) => Some(variant),
                    DataMember::Field(_) | DataMember::Retired(_) => None,
                })
                .nth(ordinal as usize)
                .ok_or_else(incomplete)?;
            let data_file = files
                .file_at(feature_data.name.source_span())
                .filter(|f| files.source_is_selected(f.source_id))
                .ok_or_else(incomplete)?;
            let data_path = format!(
                "{}::{}",
                data_file.logical_filename().map_err(unavailable)?,
                feature_data.name.as_str(ast)
            );
            let data_identity = super::declarations::nominal_identity_from_parts(
                data_file,
                &data_path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            let mut case_identity = data_identity.clone();
            case_identity.path.push_str("::");
            case_identity.path.push_str(variant.name.as_str(ast));
            let callee_path = format!(
                "{}::{}",
                file.logical_filename().map_err(unavailable)?,
                callee.name.as_str(ast)
            );
            let callee_identity = super::declarations::nominal_identity_from_parts(
                file,
                &callee_path,
                files.toolchain_source_identities().map_err(unavailable)?,
            )?;
            return Ok((
                Expression::Call {
                    receiver: None,
                    target: PackageReviewContractCallTarget::Nominal(callee_identity),
                    static_arguments: Vec::new(),
                    evidence_arguments: Vec::new(),
                    arguments: vec![Expression::Constructor {
                        data: data_identity,
                        case: Some(case_identity),
                        fields: Vec::new(),
                    }],
                },
                Some(OperandType::Boolean),
            ));
        }
        if callee.bodyless
            && file.origin.is_toolchain()
            && file.logical_filename().ok().as_deref() == Some("collections/byte_observation.omg")
        {
            use review_evidence::record::PackageReviewByteSequencePredicate;
            let predicate = match callee.name.as_str(ast) {
                "valid_utf8" => PackageReviewByteSequencePredicate::ValidUtf8,
                "no_nul" => PackageReviewByteSequencePredicate::NoNul,
                "ascii_only" => PackageReviewByteSequencePredicate::AsciiOnly,
                "non_empty" => PackageReviewByteSequencePredicate::NonEmpty,
                _ => return Err(incomplete()),
            };
            let actual = ast.expressions.expression_handles(call.arguments);
            let [argument] = actual else {
                return Err(incomplete());
            };
            let arg_expr = self.byte_slice_borrow_argument(declarations, *argument)?;
            return Ok((
                Expression::Call {
                    receiver: None,
                    target: PackageReviewContractCallTarget::ByteSequencePredicate(predicate),
                    static_arguments: Vec::new(),
                    evidence_arguments: Vec::new(),
                    arguments: vec![arg_expr],
                },
                Some(OperandType::Boolean),
            ));
        }
        if (callee.bodyless && !(allow_proof_result && file.origin.is_toolchain()))
            || callee.boundary
            || !callee.type_parameters.is_empty()
            || !callee.lifetime_parameters.is_empty()
            || (!callee.satisfies.is_empty() && !allow_proof_result)
            || !callee.conformance_bounds.is_empty()
            || (public_contract && !callee.is_public && !file.origin.is_toolchain())
        {
            return Err(incomplete());
        }
        let state = ast
            .items
            .state_handles(callee.states)
            .first()
            .map(|&state| ast.items.state(state))
            .ok_or_else(incomplete)?;
        if !state.return_type.is_valid() {
            return Err(incomplete());
        }
        let return_carrier = if allow_proof_result {
            comparison_scalar(declarations, state.return_type).ok()
        } else {
            Some(comparison_scalar(declarations, state.return_type)?)
        };
        let parameters = ast.items.state_parameters(state.parameters);
        let actual = ast.expressions.expression_handles(call.arguments);
        if actual.len() != parameters.len() {
            return Err(incomplete());
        }
        let mut arguments = Vec::with_capacity(actual.len());
        for (&argument, &parameter) in actual.iter().zip(parameters) {
            let parameter = ast.items.state_parameter(parameter);
            if parameter.is_const || parameter.is_mutable {
                return Err(incomplete());
            }
            if let Ok(expected) = comparison_scalar(declarations, parameter.type_reference) {
                let (value, carrier) = if allow_proof_result {
                    match self.arithmetic_operand(declarations, argument, depth + 1) {
                        Ok(pair) => pair,
                        Err(_) => (
                            self.contract_argument(declarations, files, argument, depth + 1)?,
                            expected,
                        ),
                    }
                } else {
                    self.arithmetic_operand(declarations, argument, depth + 1)?
                };
                if !carrier.compatible(expected) {
                    return Err(unavailable("a predicate whose clause operand types differ"));
                }
                arguments.push(value);
            } else if allow_proof_result {
                arguments.push(self.contract_argument(declarations, files, argument, depth + 1)?);
            } else {
                let value = self.non_scalar_argument(
                    declarations,
                    files,
                    argument,
                    parameter.type_reference,
                )?;
                arguments.push(value);
            }
        }
        let path = format!(
            "{}::{}",
            file.logical_filename().map_err(unavailable)?,
            callee.name.as_str(ast)
        );
        let identity = super::declarations::nominal_identity_from_parts(
            file,
            &path,
            files.toolchain_source_identities().map_err(unavailable)?,
        )?;
        Ok((
            Expression::Call {
                receiver: None,
                target: PackageReviewContractCallTarget::Nominal(identity),
                static_arguments: Vec::new(),
                evidence_arguments: Vec::new(),
                arguments,
            },
            return_carrier,
        ))
    }

    fn byte_slice_borrow_argument(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
    ) -> Result<Expression, Vec<Diagnostic>> {
        use language_core::ReferenceAccess;
        use review_evidence::record::PackageReviewReferenceAccess;

        let ast = &declarations.syntax.ast;
        let ExpressionNode::Borrow(borrow) = ast.expressions.expression(handle) else {
            let (place_expr, mut place_ref) = self.place_expression(declarations, handle)?;
            while let TypeReferenceNode::Constrained { base_type, .. } =
                ast.type_references.type_reference(place_ref)
            {
                place_ref = *base_type;
            }
            let TypeReferenceNode::Reference {
                access: ReferenceAccess::Shared,
                referee,
                ..
            } = ast.type_references.type_reference(place_ref)
            else {
                return Err(unavailable("a checked predicate operand"));
            };
            let mut slice_ref = *referee;
            while let TypeReferenceNode::Constrained { base_type, .. } =
                ast.type_references.type_reference(slice_ref)
            {
                slice_ref = *base_type;
            }
            let TypeReferenceNode::Slice { element_type } =
                ast.type_references.type_reference(slice_ref)
            else {
                return Err(unavailable("a checked predicate operand"));
            };
            if comparison_scalar(declarations, *element_type)?
                != OperandType::Integer(LandedIntegerType::U8)
            {
                return Err(unavailable("a checked predicate operand"));
            }
            return Ok(place_expr);
        };
        if borrow.access != ReferenceAccess::Shared {
            return Err(unavailable("a checked predicate operand"));
        }
        let target_expr = match ast.expressions.expression(borrow.target) {
            ExpressionNode::Indexed(indexed) => {
                let ExpressionNode::Range(range) = ast.expressions.expression(indexed.index) else {
                    return Err(unavailable("a checked predicate operand"));
                };
                if range.start.is_valid() || range.end.is_valid() || range.end_inclusive {
                    return Err(unavailable("a checked predicate operand"));
                }
                let (collection_expr, collection_ref) =
                    self.place_expression(declarations, indexed.collection)?;
                let element_type = match ast.type_references.type_reference(collection_ref) {
                    TypeReferenceNode::Slice { element_type }
                    | TypeReferenceNode::FixedArray { element_type, .. } => *element_type,
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => {
                        return Err(unavailable("a checked predicate operand"));
                    }
                };
                if comparison_scalar(declarations, element_type)?
                    != OperandType::Integer(LandedIntegerType::U8)
                {
                    return Err(unavailable("a checked predicate operand"));
                }
                Expression::Indexed {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    collection: Box::new(collection_expr),
                    index: Box::new(Expression::Range {
                        start: None,
                        end: None,
                        end_inclusive: false,
                    }),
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
            | ExpressionNode::ZeroValue(_) => {
                let (place_expr, place_ref) = self.place_expression(declarations, borrow.target)?;
                let TypeReferenceNode::Slice { element_type } =
                    ast.type_references.type_reference(place_ref)
                else {
                    return Err(unavailable("a checked predicate operand"));
                };
                if comparison_scalar(declarations, *element_type)?
                    != OperandType::Integer(LandedIntegerType::U8)
                {
                    return Err(unavailable("a checked predicate operand"));
                }
                place_expr
            }
        };
        Ok(Expression::Reference {
            access: PackageReviewReferenceAccess::Shared,
            target: Box::new(target_expr),
        })
    }

    fn non_scalar_argument(
        &self,
        declarations: &PackageDeclarations,
        files: &SourceMap,
        handle: ExpressionHandle,
        expected_type: TypeReferenceHandle,
    ) -> Result<Expression, Vec<Diagnostic>> {
        use language_core::ReferenceAccess;
        use review_evidence::record::PackageReviewReferenceAccess;

        let ast = &declarations.syntax.ast;
        let expected_canonical = super::callables::declared_type(
            declarations,
            files,
            expected_type,
            self.public_owner(),
        )?;
        if let ExpressionNode::Borrow(borrow) = ast.expressions.expression(handle) {
            if borrow.access != ReferenceAccess::Shared {
                return Err(unavailable("a checked predicate operand"));
            }
            let TypeReferenceNode::Reference {
                access: ReferenceAccess::Shared,
                referee,
                ..
            } = ast.type_references.type_reference(expected_type)
            else {
                return Err(unavailable("a predicate whose clause operand types differ"));
            };
            let (target_expr, target_ref) = self.place_expression(declarations, borrow.target)?;
            let actual_target = super::callables::declared_type(
                declarations,
                files,
                target_ref,
                self.public_owner(),
            )?;
            let expected_target = super::callables::declared_type(
                declarations,
                files,
                *referee,
                self.public_owner(),
            )?;
            if actual_target != expected_target {
                return Err(unavailable("a predicate whose clause operand types differ"));
            }
            return Ok(Expression::Reference {
                access: PackageReviewReferenceAccess::Shared,
                target: Box::new(target_expr),
            });
        }
        let (expr, actual_ref) = self.place_expression(declarations, handle)?;
        let actual_canonical =
            super::callables::declared_type(declarations, files, actual_ref, self.public_owner())?;
        if actual_canonical != expected_canonical {
            let shared_reborrow = matches!(
                (
                    ast.type_references.type_reference(actual_ref),
                    ast.type_references.type_reference(expected_type),
                ),
                (
                    TypeReferenceNode::Reference {
                        access: ReferenceAccess::Mutable,
                        referee: actual_referee,
                        ..
                    },
                    TypeReferenceNode::Reference {
                        access: ReferenceAccess::Shared,
                        referee: expected_referee,
                        ..
                    },
                ) if super::callables::declared_type(
                    declarations,
                    files,
                    *actual_referee,
                    self.public_owner(),
                )
                .ok()
                    == super::callables::declared_type(
                        declarations,
                        files,
                        *expected_referee,
                        self.public_owner(),
                    )
                    .ok()
            );
            if !shared_reborrow {
                return Err(unavailable("a predicate whose clause operand types differ"));
            }
        }
        Ok(expr)
    }

    fn place_expression(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
    ) -> Result<(Expression, TypeReferenceHandle), Vec<Diagnostic>> {
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let name = |expression| {
            if let ExpressionNode::Name {
                members,
                application: None,
            } = ast.expressions.expression(expression)
                && let [name] = ast.expressions.identifier_path_members(*members)
            {
                Some(name.as_str(ast))
            } else {
                None
            }
        };
        let mut root = handle;
        let mut fields = Vec::new();
        while let ExpressionNode::Member(field_handle) = ast.expressions.expression(root) {
            let field = ast.expressions.member(*field_handle);
            if fields.len() >= 64
                || field.qualifier.is_some()
                || field.position.is_some()
                || field.case_variant.is_some()
            {
                return Err(unavailable("a direct field path in a comparison"));
            }
            fields.push(field.member.as_str(ast));
            root = field.receiver;
        }
        let receiver = name(root).ok_or_else(|| unavailable("a checked predicate operand"))?;
        match self {
            Scope::Data(identity, data, _, files) => {
                let first_field = if receiver == "self" {
                    fields
                        .pop()
                        .ok_or_else(|| unavailable("the invariant receiver"))?
                } else {
                    receiver
                };
                let mut matching = ast
                    .items
                    .data_members(data.members)
                    .iter()
                    .flat_map(|declaration| {
                        let (case, members) = match declaration {
                            DataMember::Field(field) => (None, std::slice::from_ref(field)),
                            DataMember::Variant(variant) => (
                                Some(variant.name.as_str(ast)),
                                ast.items.data_payload_fields(variant.payload),
                            ),
                            DataMember::Retired(_) => (None, &[][..]),
                        };
                        members.iter().map(move |field| (case, field))
                    })
                    .filter(|(_, field)| field.name.as_str(ast) == first_field);
                let (Some((case, field)), None) = (matching.next(), matching.next()) else {
                    return Err(unavailable("the invariant field on its exact owner"));
                };
                let case_variant = case.map(|name| {
                    let mut variant = (*identity).clone();
                    variant.path.push_str("::");
                    variant.path.push_str(name);
                    variant
                });
                let mut member = case_variant.as_ref().unwrap_or(identity).clone();
                member.path.push_str("::");
                member.path.push_str(first_field);
                let mut current = Expression::Member {
                    receiver: Box::new(Expression::DomainSubject),
                    member,
                    case_variant,
                };
                let mut reference = field.type_reference;
                while let Some(next_field) = fields.pop() {
                    let (field_identity, case_variant, child) =
                        comparison_field(declarations, files, reference, next_field)?;
                    current = Expression::Member {
                        receiver: Box::new(current),
                        member: field_identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((current, reference))
            }
            Scope::Domain(domain, files) => {
                if receiver != "self" {
                    return Err(unavailable("the domain predicate receiver"));
                }
                let mut current = Expression::DomainSubject;
                let mut reference = domain.target_type;
                while let Some(next_field) = fields.pop() {
                    let (field_identity, case_variant, child) =
                        comparison_field(declarations, files, reference, next_field)?;
                    current = Expression::Member {
                        receiver: Box::new(current),
                        member: field_identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((current, reference))
            }
            Scope::Callable(state, kind, files, _, _, _, _arm_bindings, _) => {
                let (mut current, mut reference) =
                    comparison_binding(declarations, state, *kind, receiver)?;
                while let Some(next_field) = fields.pop() {
                    if syntax.type_reference_type(reference).is_none() {
                        return Err(unavailable("a checked field receiver"));
                    }
                    let mut owner = reference;
                    for _ in 0..8 {
                        match ast.type_references.type_reference(owner) {
                            TypeReferenceNode::Constrained { base_type, .. } => {
                                owner = *base_type;
                            }
                            TypeReferenceNode::Reference {
                                referee, access, ..
                            } => {
                                if *access == language_core::ReferenceAccess::WriteOnly {
                                    return Err(unavailable("a readable field receiver"));
                                }
                                owner = *referee;
                            }
                            TypeReferenceNode::FixedArray { .. }
                            | TypeReferenceNode::Slice { .. }
                            | TypeReferenceNode::Generic { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::Named(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => break,
                        }
                    }
                    let (field_identity, case_variant, child) =
                        comparison_field(declarations, files, owner, next_field)?;
                    current = Expression::Member {
                        receiver: Box::new(current),
                        member: field_identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((current, reference))
            }
            Scope::MathematicalDefinition(definition, _, files) => {
                let (mut current, mut reference) =
                    mathematical_binding(declarations, definition, receiver)?;
                while let Some(next_field) = fields.pop() {
                    if syntax.type_reference_type(reference).is_none() {
                        return Err(unavailable("a checked field receiver"));
                    }
                    let (field_identity, case_variant, child) =
                        comparison_field(declarations, files, reference, next_field)?;
                    current = Expression::Member {
                        receiver: Box::new(current),
                        member: field_identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((current, reference))
            }
        }
    }

    fn arithmetic_operand(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
        depth: usize,
    ) -> Result<(Expression, OperandType), Vec<Diagnostic>> {
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        if depth > 64 {
            return Err(unavailable("the complete predicate tree"));
        }
        match ast.expressions.expression(handle) {
            ExpressionNode::Name { .. } if declarations.is_address_bound(handle) => Ok((
                Expression::BuiltinTypeMember(symbols::BuiltinTypeMember::AddressBound),
                OperandType::MathematicalInteger,
            )),
            ExpressionNode::Call(call)
                if declarations.is_integer_embed(handle) || declarations.is_old(handle) =>
            {
                let [argument] = ast.expressions.expression_handles(call.arguments) else {
                    return Err(unavailable("the unary proof intrinsic operand"));
                };
                if call.receiver.is_valid()
                    || !call.lifetime_arguments.is_empty()
                    || !call.machine_arguments.is_empty()
                    || !call.evidence_arguments.is_empty()
                {
                    return Err(unavailable("the unary proof intrinsic signature"));
                }
                let (value, carrier) =
                    self.arithmetic_operand(declarations, *argument, depth + 1)?;
                let (builtin, result_type) = if declarations.is_old(handle) {
                    (symbols::BuiltinFunction::ContentOld, carrier)
                } else {
                    if !matches!(carrier, OperandType::Integer(_) | OperandType::Address) {
                        return Err(unavailable("a checked integer to embed"));
                    }
                    (
                        symbols::BuiltinFunction::IntegerEmbed,
                        OperandType::MathematicalInteger,
                    )
                };
                Ok((Expression::Call {
                    receiver: None,
                    target: review_evidence::record::PackageReviewContractCallTarget::BuiltinFunction(
                        builtin,
                    ),
                    static_arguments: Vec::new(),
                    evidence_arguments: Vec::new(),
                    arguments: vec![value],
                }, result_type))
            }
            ExpressionNode::Binary(binary) => {
                if binary.negation
                    || binary.policy != numerics::arithmetic::ArithmeticDomain::Exact
                    || syntax
                        .resolved
                        .call_route_for_expression(&syntax.dense_index, handle)
                        .is_some()
                {
                    return Err(unavailable("the checked arithmetic operator"));
                }
                let (operator, bitwise_only) = match binary.operator {
                    BinaryOperator::Add => (Comparison::Add, false),
                    BinaryOperator::Subtract => (Comparison::Subtract, false),
                    BinaryOperator::Multiply => (Comparison::Multiply, false),
                    BinaryOperator::Divide => (Comparison::Divide, false),
                    BinaryOperator::Modulo => (Comparison::Modulo, false),
                    BinaryOperator::BitwiseAnd => (Comparison::BitwiseAnd, true),
                    BinaryOperator::BitwiseOr => (Comparison::BitwiseOr, true),
                    BinaryOperator::BitwiseXor => (Comparison::BitwiseXor, true),
                    BinaryOperator::ShiftLeft => (Comparison::ShiftLeft, true),
                    BinaryOperator::ShiftRight => (Comparison::ShiftRight, true),
                    BinaryOperator::And
                    | BinaryOperator::Equal
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Or => return Err(unavailable("a checked predicate operand")),
                };
                let (left, left_type) =
                    self.arithmetic_operand(declarations, binary.left, depth + 1)?;
                let (right, right_type) =
                    self.arithmetic_operand(declarations, binary.right, depth + 1)?;
                let carrier = left_type
                    .arithmetic_result(right_type)
                    .filter(|carrier| !bitwise_only || matches!(carrier, OperandType::Integer(_)))
                    .ok_or_else(|| unavailable("the checked arithmetic carrier"))?;
                Ok((
                    Expression::Binary {
                        meaning: PackageReviewContractOperatorMeaning::Builtin,
                        operator,
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    carrier,
                ))
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::BitwiseNot => {
                let (value, carrier) =
                    self.arithmetic_operand(declarations, unary.operand, depth + 1)?;
                if !matches!(carrier, OperandType::Integer(_)) {
                    return Err(unavailable("the checked bitwise operand"));
                }
                Ok((
                    Expression::Unary {
                        operator: PackageReviewContractUnaryOperator::BitwiseNot,
                        operand: Box::new(value),
                    },
                    carrier,
                ))
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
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
            | ExpressionNode::ZeroValue(_) => self.operand(declarations, handle),
        }
    }

    fn operand(
        &self,
        declarations: &PackageDeclarations,
        handle: ExpressionHandle,
    ) -> Result<(Expression, OperandType), Vec<Diagnostic>> {
        let syntax = &declarations.syntax;
        let ast = &syntax.ast;
        let name = |expression| {
            if let ExpressionNode::Name {
                members,
                application: None,
            } = ast.expressions.expression(expression)
                && let [name] = ast.expressions.identifier_path_members(*members)
            {
                Some(name.as_str(ast))
            } else {
                None
            }
        };
        if matches!(
            ast.expressions.expression(handle),
            ExpressionNode::Membership(_)
        ) {
            let expr = self.predicate(declarations, handle, 0)?;
            return Ok((expr, OperandType::Boolean));
        }
        if let ExpressionNode::Call(call) = ast.expressions.expression(handle) {
            return self.machine_value_call(
                declarations,
                self.files(),
                self.public_owner().is_some(),
                handle,
                call,
                0,
            );
        }
        if let ExpressionNode::Indexed(indexed) = ast.expressions.expression(handle) {
            if syntax
                .resolved
                .call_route_for_expression(&syntax.dense_index, handle)
                .is_some()
            {
                return Err(unavailable("a checked predicate operand"));
            }
            let (collection_expr, mut collection_ref) =
                self.place_expression(declarations, indexed.collection)?;
            loop {
                match ast.type_references.type_reference(collection_ref) {
                    TypeReferenceNode::Reference {
                        referee, access, ..
                    } => {
                        if *access == language_core::ReferenceAccess::WriteOnly {
                            return Err(unavailable("a readable field receiver"));
                        }
                        collection_ref = *referee;
                    }
                    TypeReferenceNode::Constrained { base_type, .. } => {
                        collection_ref = *base_type;
                    }
                    TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => break,
                }
            }
            let element_type = match ast.type_references.type_reference(collection_ref) {
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type } => *element_type,
                TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => {
                    return Err(unavailable("a checked predicate operand"));
                }
            };
            let element_carrier = comparison_scalar(declarations, element_type)?;
            let (index_expr, index_carrier) =
                self.arithmetic_operand(declarations, indexed.index, 0)?;
            if !matches!(
                index_carrier,
                OperandType::Integer(_) | OperandType::Literal(_)
            ) {
                return Err(unavailable("a checked predicate operand"));
            }
            return Ok((
                Expression::Indexed {
                    meaning: PackageReviewContractOperatorMeaning::Builtin,
                    collection: Box::new(collection_expr),
                    index: Box::new(index_expr),
                },
                element_carrier,
            ));
        }
        if let ExpressionNode::Cast(cast_handle) = ast.expressions.expression(handle) {
            let cast = ast.expressions.cast(*cast_handle);
            use language_core::cast_form::{CastEntryKind, CastForm};
            if matches!(cast.form, CastForm::Entry(entry) if entry.kind == CastEntryKind::Remove)
                && let Scope::Callable(state, kind, files, public_owner, _, _, _, _) = self
                && let Some(subject) = name(cast.value)
            {
                let (value, reference) = comparison_binding(declarations, state, *kind, subject)?;
                return domain_removal(
                    declarations,
                    files,
                    *public_owner,
                    handle,
                    cast,
                    value,
                    reference,
                );
            }
            if cast.form == CastForm::Value
                && cast.semantic_domain.is_empty()
                && cast.semantic_domain_arguments.is_empty()
                && cast.target_type.is_valid()
            {
                use review_evidence::record::{
                    PackageReviewArithmeticDomain, PackageReviewCastForm, PackageReviewTypeIdentity,
                };
                let (value_expr, value_carrier) =
                    self.arithmetic_operand(declarations, cast.value, 0)?;
                let target_carrier = comparison_scalar(declarations, cast.target_type)?;
                let is_numeric = |carrier: OperandType| {
                    matches!(
                        carrier,
                        OperandType::Integer(_) | OperandType::Literal(_) | OperandType::Float(_)
                    )
                };
                if !is_numeric(value_carrier) || !is_numeric(target_carrier) {
                    return Err(unavailable("a checked predicate operand"));
                }
                let canonical = super::callables::declared_type(
                    declarations,
                    self.files(),
                    cast.target_type,
                    self.public_owner(),
                )?;
                let arithmetic_domain = match cast.domain {
                    numerics::arithmetic::ArithmeticDomain::Exact => {
                        PackageReviewArithmeticDomain::Exact
                    }
                    numerics::arithmetic::ArithmeticDomain::Wrapping => {
                        PackageReviewArithmeticDomain::Wrapping
                    }
                    numerics::arithmetic::ArithmeticDomain::Saturating => {
                        PackageReviewArithmeticDomain::Saturating
                    }
                    numerics::arithmetic::ArithmeticDomain::Trapping => {
                        PackageReviewArithmeticDomain::Trapping
                    }
                };
                return Ok((
                    Expression::Cast {
                        value: Box::new(value_expr),
                        target: PackageReviewTypeIdentity { canonical },
                        arithmetic_domain,
                        semantic_domain: None,
                        semantic_domain_arguments: Vec::new(),
                        form: PackageReviewCastForm::Value,
                    },
                    target_carrier,
                ));
            }
            return Err(unavailable("a checked predicate operand"));
        }
        // Keep the dereference in the review expression. A parameter's
        // reference identity and its current scalar contents are distinct.
        let dereferenced = match ast.expressions.expression(handle) {
            ExpressionNode::Unary(unary)
                if unary.operator == UnaryOperator::Dereference
                    && matches!(self, Scope::Callable(..))
                    && name(unary.operand).is_some() =>
            {
                Some(unary.operand)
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
        };
        let member = match ast.expressions.expression(dereferenced.unwrap_or(handle)) {
            ExpressionNode::Integer(value) => {
                let number = value
                    .value_bignum()
                    .ok_or_else(|| unavailable("an exact comparison literal"))?;
                let decimal = number.to_string();
                let carrier = match value.landing() {
                    Some(landing) if landing.landed_type.admits(&number) => {
                        OperandType::Integer(landing.landed_type)
                    }
                    Some(_) => return Err(unavailable("a representable comparison literal")),
                    None => OperandType::Literal(
                        decimal
                            .parse()
                            .map_err(|_| unavailable("a fixed comparison literal"))?,
                    ),
                };
                return Ok((Expression::Integer(decimal), carrier));
            }
            ExpressionNode::Boolean(value) => {
                return Ok((Expression::Boolean(*value), OperandType::Boolean));
            }
            ExpressionNode::Member(member_handle)
                if {
                    let member = ast.expressions.member(*member_handle);
                    member.qualifier.is_none()
                        && member.position.is_none()
                        && member.case_variant.is_none()
                } =>
            {
                let member = ast.expressions.member(*member_handle);
                Some((name(member.receiver), member.member.as_str(ast)))
            }
            ExpressionNode::Indexed(indexed)
                if dereferenced.is_none() && matches!(self, Scope::Callable(..)) =>
            {
                let Scope::Callable(state, kind, files, _, _, _, _, _) = self else {
                    unreachable!();
                };
                let (collection, collection_ref) =
                    callable_place(declarations, state, *kind, files, indexed.collection)?;
                let target = match ast.type_references.type_reference(collection_ref) {
                    TypeReferenceNode::Reference {
                        referee, access, ..
                    } => {
                        if *access == language_core::ReferenceAccess::WriteOnly {
                            return Err(unavailable("a readable indexed collection"));
                        }
                        *referee
                    }
                    TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::FixedArray { .. }
                    | TypeReferenceNode::Slice { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => collection_ref,
                };
                let element_type = match ast.type_references.type_reference(target) {
                    TypeReferenceNode::FixedArray { element_type, .. }
                    | TypeReferenceNode::Slice { element_type } => *element_type,
                    TypeReferenceNode::Reference { .. }
                    | TypeReferenceNode::Constrained { .. }
                    | TypeReferenceNode::Generic { .. }
                    | TypeReferenceNode::StaticSelection(_)
                    | TypeReferenceNode::ConstructorCarrier(_)
                    | TypeReferenceNode::Callable { .. }
                    | TypeReferenceNode::ConstExpression(_)
                    | TypeReferenceNode::Named(_)
                    | TypeReferenceNode::SomeOpening(_)
                    | TypeReferenceNode::Unit => {
                        return Err(unavailable("an indexed collection element type"));
                    }
                };
                let (index_expr, index_carrier) =
                    self.arithmetic_operand(declarations, indexed.index, 0)?;
                if !matches!(
                    index_carrier,
                    OperandType::Integer(_) | OperandType::Literal(_)
                ) {
                    return Err(unavailable("an integer collection index"));
                }
                return Ok((
                    Expression::Indexed {
                        meaning: PackageReviewContractOperatorMeaning::Builtin,
                        collection: Box::new(collection),
                        index: Box::new(index_expr),
                    },
                    comparison_scalar(declarations, element_type)?,
                ));
            }
            ExpressionNode::Name { .. } => None,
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
            | ExpressionNode::Membership(_)
            | ExpressionNode::Member(_)
            | ExpressionNode::Borrow(_)
            | ExpressionNode::Range(_)
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => {
                return Err(unavailable("a checked predicate operand"));
            }
        };
        match self {
            Scope::Data(_, data, _, files) => {
                if member.is_none() && dereferenced.is_none() {
                    if let Some(constant) =
                        constant_operand(declarations, files, self.public_owner(), handle)?
                    {
                        return Ok(constant);
                    }
                    if let Some(receiver) = name(handle)
                        && let Some((ordinal, type_reference)) =
                            ast.items
                                .type_parameters(data.type_parameters)
                                .iter()
                                .enumerate()
                                .find_map(|(ordinal, parameter)| {
                                    (parameter.name.as_str(ast) == receiver)
                                        .then_some((ordinal, &parameter.kind))
                                })
                                .and_then(|(ordinal, kind)| match kind {
                                    syntax_trees::item::TypeParameterKind::Const {
                                        type_reference,
                                    }
                                    | syntax_trees::item::TypeParameterKind::Value {
                                        type_reference,
                                    } => Some((ordinal, *type_reference)),
                                    syntax_trees::item::TypeParameterKind::Type
                                    | syntax_trees::item::TypeParameterKind::Implementation
                                    | syntax_trees::item::TypeParameterKind::Proof { .. }
                                    | syntax_trees::item::TypeParameterKind::Machine { .. }
                                    | syntax_trees::item::TypeParameterKind::Proposition {
                                        ..
                                    }
                                    | syntax_trees::item::TypeParameterKind::SomeType => None,
                                })
                    {
                        return Ok((
                            Expression::GenericBinder(ordinal as u32),
                            comparison_scalar(declarations, type_reference)?,
                        ));
                    }
                }
                let (expression, reference) = self.place_expression(declarations, handle)?;
                Ok((expression, comparison_scalar(declarations, reference)?))
            }
            Scope::MathematicalDefinition(definition, owner, files) => {
                let mut root = handle;
                let mut fields = Vec::new();
                while let ExpressionNode::Member(field_handle) = ast.expressions.expression(root) {
                    let field = ast.expressions.member(*field_handle);
                    if fields.len() >= 64
                        || field.qualifier.is_some()
                        || field.position.is_some()
                        || field.case_variant.is_some()
                    {
                        return Err(unavailable("a direct field path in a comparison"));
                    }
                    fields.push(field.member.as_str(ast));
                    root = field.receiver;
                }
                if fields.is_empty()
                    && let Some(constant) =
                        constant_operand(declarations, files, Some(*owner), root)?
                {
                    return Ok(constant);
                }
                let receiver = name(root)
                    .ok_or_else(|| unavailable("a complete public mathematical definition"))?;
                let (mut current, mut reference) =
                    mathematical_binding(declarations, definition, receiver)?;
                while let Some(next_field) = fields.pop() {
                    if syntax.type_reference_type(reference).is_none() {
                        return Err(unavailable("a checked field receiver"));
                    }
                    let (field_identity, case_variant, child) =
                        comparison_field(declarations, files, reference, next_field)?;
                    current = Expression::Member {
                        receiver: Box::new(current),
                        member: field_identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((current, comparison_scalar(declarations, reference)?))
            }
            Scope::Domain(domain, files) => {
                if member.is_none()
                    && dereferenced.is_none()
                    && let Some(constant) = constant_operand(
                        declarations,
                        files,
                        Some(domain.name.as_str(ast)),
                        handle,
                    )?
                {
                    return Ok(constant);
                }
                match member {
                    None if name(handle) == Some("self") => Ok((
                        Expression::DomainSubject,
                        comparison_scalar(declarations, domain.target_type)?,
                    )),
                    Some((Some("self"), field_name)) => {
                        let (field_identity, case_variant, field_type) =
                            comparison_field(declarations, files, domain.target_type, field_name)?;
                        Ok((
                            Expression::Member {
                                receiver: Box::new(Expression::DomainSubject),
                                member: field_identity,
                                case_variant,
                            },
                            comparison_scalar(declarations, field_type)?,
                        ))
                    }
                    _ => Err(unavailable("the domain predicate receiver")),
                }
            }
            Scope::Callable(
                state,
                kind,
                files,
                public_owner,
                owner_parameters,
                type_parameters,
                arm_bindings,
                owner_trait_arguments,
            ) => {
                let mut root = dereferenced.unwrap_or(handle);
                let mut fields = Vec::new();
                while let ExpressionNode::Member(field_handle) = ast.expressions.expression(root) {
                    let field = ast.expressions.member(*field_handle);
                    if fields.len() >= 64
                        || field.qualifier.is_some()
                        || field.position.is_some()
                        || field.case_variant.is_some()
                    {
                        return Err(unavailable("a direct field path in a comparison"));
                    }
                    fields.push(field.member.as_str(ast));
                    root = field.receiver;
                }
                if fields.is_empty()
                    && dereferenced.is_none()
                    && let Some(constant) =
                        constant_operand(declarations, files, *public_owner, root)?
                {
                    return Ok(constant);
                }
                let (mut parameter, mut reference) = if let ExpressionNode::SavedSubject(saved) =
                    ast.expressions.expression(root)
                {
                    let binding = arm_bindings
                        .iter()
                        .rev()
                        .find(|binding| binding.capture == saved.capture)
                        .ok_or_else(|| unavailable("a bound match subject in a comparison"))?;
                    let first_field = fields
                        .pop()
                        .ok_or_else(|| unavailable("a bound match payload field"))?;
                    let payload_field = ast
                        .items
                        .data_payload_fields(binding.payload)
                        .iter()
                        .find(|field| field.name.as_str(ast) == first_field)
                        .ok_or_else(|| unavailable("a bound match payload field"))?;
                    let mut field_identity = binding.case_identity.clone();
                    field_identity.path.push_str("::");
                    field_identity.path.push_str(first_field);
                    (
                        Expression::Member {
                            receiver: Box::new(Expression::SavedSubject {
                                depth: binding.depth,
                                case_component: saved.component
                                    == language_core::PatternComponent::Fields,
                                pattern_head: Some(binding.case_identity.clone()),
                            }),
                            member: field_identity,
                            case_variant: Some(binding.case_identity.clone()),
                        },
                        payload_field.type_reference,
                    )
                } else {
                    if dereferenced.is_none()
                        && let ExpressionNode::Indexed(indexed) = ast.expressions.expression(root)
                    {
                        if syntax
                            .resolved
                            .call_route_for_expression(&syntax.dense_index, root)
                            .is_some()
                        {
                            return Err(unavailable("a checked predicate operand"));
                        }
                        let (collection_expr, mut collection_ref) =
                            self.place_expression(declarations, indexed.collection)?;
                        for _ in 0..8 {
                            match ast.type_references.type_reference(collection_ref) {
                                TypeReferenceNode::Constrained { base_type, .. } => {
                                    collection_ref = *base_type;
                                }
                                TypeReferenceNode::Reference {
                                    referee, access, ..
                                } if *access != language_core::ReferenceAccess::WriteOnly => {
                                    collection_ref = *referee;
                                }
                                TypeReferenceNode::Reference { .. }
                                | TypeReferenceNode::FixedArray { .. }
                                | TypeReferenceNode::Slice { .. }
                                | TypeReferenceNode::Generic { .. }
                                | TypeReferenceNode::StaticSelection(_)
                                | TypeReferenceNode::ConstructorCarrier(_)
                                | TypeReferenceNode::Callable { .. }
                                | TypeReferenceNode::ConstExpression(_)
                                | TypeReferenceNode::Named(_)
                                | TypeReferenceNode::SomeOpening(_)
                                | TypeReferenceNode::Unit => break,
                            }
                        }
                        let element_type = match ast.type_references.type_reference(collection_ref)
                        {
                            TypeReferenceNode::FixedArray { element_type, .. }
                            | TypeReferenceNode::Slice { element_type } => *element_type,
                            TypeReferenceNode::Reference { .. }
                            | TypeReferenceNode::Constrained { .. }
                            | TypeReferenceNode::Generic { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::Named(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => {
                                return Err(unavailable("a checked predicate operand"));
                            }
                        };
                        let (index_expr, index_carrier) =
                            self.arithmetic_operand(declarations, indexed.index, 0)?;
                        if !matches!(
                            index_carrier,
                            OperandType::Integer(_) | OperandType::Literal(_)
                        ) {
                            return Err(unavailable("a checked predicate operand"));
                        }
                        (
                            Expression::Indexed {
                                meaning: PackageReviewContractOperatorMeaning::Builtin,
                                collection: Box::new(collection_expr),
                                index: Box::new(index_expr),
                            },
                            element_type,
                        )
                    } else {
                        let receiver = name(root)
                            .ok_or_else(|| unavailable("the parameter of a comparison"))?;
                        if fields.is_empty()
                            && dereferenced.is_none()
                            && let Some((ordinal, type_reference)) = owner_parameters
                                .iter()
                                .chain(type_parameters.iter())
                                .enumerate()
                                .find_map(|(ordinal, parameter)| {
                                    (parameter.name.as_str(ast) == receiver)
                                        .then_some((ordinal, &parameter.kind))
                                })
                                .and_then(|(ordinal, kind)| match kind {
                                    syntax_trees::item::TypeParameterKind::Const {
                                        type_reference,
                                    }
                                    | syntax_trees::item::TypeParameterKind::Value {
                                        type_reference,
                                    } => Some((ordinal, *type_reference)),
                                    syntax_trees::item::TypeParameterKind::Type
                                    | syntax_trees::item::TypeParameterKind::Implementation
                                    | syntax_trees::item::TypeParameterKind::Proof { .. }
                                    | syntax_trees::item::TypeParameterKind::Machine { .. }
                                    | syntax_trees::item::TypeParameterKind::Proposition {
                                        ..
                                    }
                                    | syntax_trees::item::TypeParameterKind::SomeType => None,
                                })
                        {
                            if ordinal < owner_parameters.len() && !owner_trait_arguments.is_empty()
                            {
                                let Some(&arg_ref) = owner_trait_arguments.get(ordinal) else {
                                    return Err(unavailable(
                                        "a concrete owner const argument for inherited requirement",
                                    ));
                                };
                                let syntax_trees::types::TypeReferenceNode::ConstExpression(
                                    expr_handle,
                                ) = ast.type_references.type_reference(arg_ref)
                                else {
                                    return Err(unavailable(
                                        "a concrete owner const argument for inherited requirement",
                                    ));
                                };
                                let witness_scope = Scope::Callable(
                                    state,
                                    *kind,
                                    files,
                                    *public_owner,
                                    &[],
                                    &[],
                                    &[],
                                    &[],
                                );
                                let (expr, _carrier) = witness_scope.arithmetic_operand(
                                    declarations,
                                    *expr_handle,
                                    0,
                                )?;
                                return Ok((
                                    expr,
                                    comparison_scalar(declarations, type_reference)?,
                                ));
                            }
                            return Ok((
                                Expression::GenericBinder(ordinal as u32),
                                comparison_scalar(declarations, type_reference)?,
                            ));
                        }
                        comparison_binding(declarations, state, *kind, receiver)?
                    }
                };
                if dereferenced.is_some() {
                    let TypeReferenceNode::Reference {
                        access, referee, ..
                    } = ast.type_references.type_reference(reference)
                    else {
                        return Err(unavailable("a reference parameter for dereference"));
                    };
                    if *access == language_core::ReferenceAccess::WriteOnly {
                        return Err(unavailable("a readable comparison parameter"));
                    }
                    return Ok((
                        Expression::Unary {
                            operator: PackageReviewContractUnaryOperator::Dereference,
                            operand: Box::new(parameter),
                        },
                        comparison_scalar(declarations, *referee)?,
                    ));
                }
                while let Some(field) = fields.pop() {
                    if syntax.type_reference_type(reference).is_none() {
                        return Err(unavailable("a checked field receiver"));
                    }
                    let mut owner = reference;
                    for _ in 0..8 {
                        match ast.type_references.type_reference(owner) {
                            TypeReferenceNode::Constrained { base_type, .. } => {
                                owner = *base_type;
                            }
                            TypeReferenceNode::Reference {
                                referee, access, ..
                            } => {
                                if *access == language_core::ReferenceAccess::WriteOnly {
                                    return Err(unavailable("a readable field receiver"));
                                }
                                owner = *referee;
                            }
                            TypeReferenceNode::FixedArray { .. }
                            | TypeReferenceNode::Slice { .. }
                            | TypeReferenceNode::Generic { .. }
                            | TypeReferenceNode::StaticSelection(_)
                            | TypeReferenceNode::ConstructorCarrier(_)
                            | TypeReferenceNode::Callable { .. }
                            | TypeReferenceNode::ConstExpression(_)
                            | TypeReferenceNode::Named(_)
                            | TypeReferenceNode::SomeOpening(_)
                            | TypeReferenceNode::Unit => break,
                        }
                    }
                    if field == "length"
                        && fields.is_empty()
                        && matches!(
                            ast.type_references.type_reference(owner),
                            TypeReferenceNode::FixedArray { .. } | TypeReferenceNode::Slice { .. }
                        )
                    {
                        return Ok((
                            Expression::CollectionLength {
                                collection: Box::new(parameter),
                            },
                            OperandType::Integer(LandedIntegerType::U64),
                        ));
                    }
                    let (identity, case_variant, child) =
                        comparison_field(declarations, files, owner, field)?;
                    parameter = Expression::Member {
                        receiver: Box::new(parameter),
                        member: identity,
                        case_variant,
                    };
                    reference = child;
                }
                Ok((parameter, comparison_scalar(declarations, reference)?))
            }
        }
    }
}

fn callable_place(
    declarations: &PackageDeclarations,
    state: &State,
    kind: PackageReviewContractKind,
    files: &SourceMap,
    handle: ExpressionHandle,
) -> Result<(Expression, TypeReferenceHandle), Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    let mut root = handle;
    let mut fields = Vec::new();
    while let ExpressionNode::Member(field_handle) = ast.expressions.expression(root) {
        let field = ast.expressions.member(*field_handle);
        if fields.len() >= 64
            || field.qualifier.is_some()
            || field.position.is_some()
            || field.case_variant.is_some()
        {
            return Err(unavailable("a direct field path in a comparison"));
        }
        fields.push(field.member.as_str(ast));
        root = field.receiver;
    }
    let ExpressionNode::Name {
        members,
        application: None,
    } = ast.expressions.expression(root)
    else {
        return Err(unavailable("the parameter of a comparison"));
    };
    let [receiver] = ast.expressions.identifier_path_members(*members) else {
        return Err(unavailable("the parameter of a comparison"));
    };
    let (mut expression, mut reference) =
        comparison_binding(declarations, state, kind, receiver.as_str(ast))?;
    while let Some(field) = fields.pop() {
        let owner = match ast.type_references.type_reference(reference) {
            TypeReferenceNode::Reference {
                referee, access, ..
            } => {
                if *access == language_core::ReferenceAccess::WriteOnly {
                    return Err(unavailable("a readable field receiver"));
                }
                *referee
            }
            TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => reference,
        };
        let (identity, case_variant, child) = comparison_field(declarations, files, owner, field)?;
        expression = Expression::Member {
            receiver: Box::new(expression),
            member: identity,
            case_variant,
        };
        reference = child;
    }
    Ok((expression, reference))
}

fn constant_operand(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    public_owner: Option<&str>,
    handle: ExpressionHandle,
) -> Result<Option<(Expression, OperandType)>, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let Some(symbol) = syntax
        .resolved
        .expression_symbol(&syntax.dense_index, handle)
    else {
        return Ok(None);
    };
    let mut matches = ast
        .root_item_handles()
        .iter()
        .copied()
        .filter(|&item| syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(symbol));
    let (Some(item_handle), None) = (matches.next(), matches.next()) else {
        return Ok(None);
    };
    let syntax_trees::item::Item::Const(definition) = ast.root_item(item_handle) else {
        return Ok(None);
    };
    let _file = files
        .file_at(definition.declaration.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .ok_or_else(|| unavailable("a checked constant declaration"))?;
    let carrier = comparison_scalar(declarations, definition.type_reference)?;
    if let OperandType::Float(format) = carrier {
        use numeric_literals::FloatFormat;
        use review_evidence::record::PackageReviewFloatLiteral;
        let ExpressionNode::Float(spelling) = ast.expressions.expression(definition.value()) else {
            return Err(unavailable("the evaluated constant in a predicate"));
        };
        let literal = spelling
            .literal(ast)
            .ok_or_else(|| unavailable("the floating constant literal"))?;
        let value = match format {
            FloatFormat::F32 => PackageReviewFloatLiteral::F32(literal.f32_bits()),
            FloatFormat::F64 => PackageReviewFloatLiteral::F64(literal.value_f64().to_bits()),
        };
        return Ok(Some((Expression::Float(value), carrier)));
    }
    let canonical = super::callables::declared_type(
        declarations,
        files,
        definition.type_reference,
        public_owner,
    )?;
    let meaning = match (ast.expressions.expression(definition.value()), carrier) {
        (ExpressionNode::Integer(literal), OperandType::Integer(landed)) => {
            let number = literal
                .value_bignum()
                .ok_or_else(|| unavailable("an exact constant literal"))?;
            if !landed.admits(&number) {
                return Err(unavailable("a representable constant literal"));
            }
            PackageReviewConstMeaning::Evaluated(number.to_string())
        }
        (ExpressionNode::Boolean(value), OperandType::Boolean) => {
            PackageReviewConstMeaning::Evaluated(value.to_string())
        }
        (_, OperandType::Integer(_)) => {
            if let Some(number) = super::extent::evaluate_exact_integer_constant(
                declarations,
                files,
                public_owner,
                definition.value(),
                0,
            ) {
                if !super::extent::fixed_integer_admits_i128(&canonical, number) {
                    return Err(unavailable("a representable constant literal"));
                }
                PackageReviewConstMeaning::Evaluated(number.to_string())
            } else {
                let owner_path = public_owner.unwrap_or("");
                let expr = super::extent::target_dependent_const_expression(
                    declarations,
                    files,
                    owner_path,
                    definition.value(),
                    0,
                )
                .map_err(|_| unavailable("the evaluated constant in a predicate"))?;
                PackageReviewConstMeaning::TargetDependent(expr)
            }
        }
        _ => {
            let owner_path = public_owner.unwrap_or("");
            let expr = super::extent::target_dependent_const_expression(
                declarations,
                files,
                owner_path,
                definition.value(),
                0,
            )
            .map_err(|_| unavailable("the evaluated constant in a predicate"))?;
            PackageReviewConstMeaning::TargetDependent(expr)
        }
    };
    Ok(Some((
        Expression::Constant {
            declared_type: PackageReviewTypeIdentity { canonical },
            meaning: Box::new(meaning),
        },
        carrier,
    )))
}

fn comparison_binding(
    declarations: &PackageDeclarations,
    state: &State,
    kind: PackageReviewContractKind,
    receiver: &str,
) -> Result<(Expression, TypeReferenceHandle), Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    Ok(
        if kind == PackageReviewContractKind::Ensures
            && receiver == "result"
            && state.return_type.is_valid()
        {
            (Expression::Result, state.return_type)
        } else {
            let mut parameters = ast
                .items
                .state_parameters(state.parameters)
                .iter()
                .enumerate()
                .filter_map(|(ordinal, &handle)| {
                    let parameter = ast.items.state_parameter(handle);
                    (parameter.name.as_str(ast) == receiver)
                        .then_some((ordinal, parameter.type_reference))
                });
            let (Some((position, reference)), None) = (parameters.next(), parameters.next()) else {
                return Err(unavailable("one matching comparison parameter"));
            };
            (
                Expression::Parameter(
                    position
                        .try_into()
                        .map_err(|_| unavailable("the parameter ordinal"))?,
                ),
                reference,
            )
        },
    )
}

fn primitive_operand_type(name: &str) -> Option<OperandType> {
    match name {
        _ if name
            .strip_prefix("bool")
            .and_then(numerics::integer_carrier::positive_decimal_width)
            .is_some() =>
        {
            Some(OperandType::Boolean)
        }
        "address" => Some(OperandType::Address),
        "f32" => Some(OperandType::Float(numeric_literals::FloatFormat::F32)),
        "f64" => Some(OperandType::Float(numeric_literals::FloatFormat::F64)),
        _ => LandedIntegerType::from_name(name).map(OperandType::Integer),
    }
}

fn comparison_scalar(
    declarations: &PackageDeclarations,
    reference: TypeReferenceHandle,
) -> Result<OperandType, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;

    // Domain membership is retained by the signature. For comparison
    // require each constraint to preserve the exact checked carrier.
    let mut reference = reference;
    while let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = ast.type_references.type_reference(reference)
    {
        if constraints.is_empty()
            || syntax.type_reference_type(reference).is_none()
            || syntax.type_reference_type(reference) != syntax.type_reference_type(*base_type)
        {
            return Err(unavailable("the constrained comparison carrier"));
        }
        reference = *base_type;
    }
    // The checked signature retains the carrier width. The comparison
    // observes truth for both decimal and applied Boolean spellings.
    let pool = &syntax.typed.type_pool;
    let carrier = syntax.type_reference_type(reference);
    if let Some(row) = carrier.and_then(|ty| pool.row(ty))
        && (row.is_truth_only_boolean() || row.boolean_width().is_some())
    {
        return Ok(OperandType::Boolean);
    }
    let TypeReferenceNode::Named(identifier) = ast.type_references.type_reference(reference) else {
        return Err(unavailable("a scalar comparison carrier"));
    };
    let Some(carrier) = carrier else {
        let name = identifier.as_str(ast);
        let is_unshadowed_builtin = syntax
            .resolved
            .type_symbol(&syntax.dense_index, reference)
            .is_some_and(|symbol| {
                !ast.root_item_handles().iter().any(|&item| {
                    syntax.resolved.item_symbol(&syntax.dense_index, item) == Some(symbol)
                })
            });
        if !is_unshadowed_builtin {
            return Err(unavailable("a typed comparison carrier"));
        }
        return primitive_operand_type(name)
            .ok_or_else(|| unavailable("a typed comparison carrier"));
    };
    if identifier.as_str(ast) == "address" && pool.is_integer(carrier) {
        return Ok(OperandType::Address);
    }
    match pool.scalar_name(carrier).as_deref() {
        Some("f32") => Ok(OperandType::Float(numeric_literals::FloatFormat::F32)),
        Some("f64") => Ok(OperandType::Float(numeric_literals::FloatFormat::F64)),
        Some(name) => LandedIntegerType::from_name(name)
            .map(OperandType::Integer)
            .ok_or_else(|| unavailable("a built-in comparison carrier")),
        None => Err(unavailable("a built-in comparison carrier")),
    }
}

fn domain_removal(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    public_owner: Option<&str>,
    handle: ExpressionHandle,
    cast: &syntax_trees::expression::TableCastExpression,
    value: Expression,
    reference: TypeReferenceHandle,
) -> Result<(Expression, OperandType), Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    use language_core::cast_form::{CastEntryKind, CastForm};
    use review_evidence::record::{
        PackageReviewArithmeticDomain, PackageReviewCastForm, PackageReviewTypeIdentity,
    };
    let incomplete = || unavailable("the exact domain removal in a comparison");
    if !matches!(cast.form, CastForm::Entry(entry) if entry.kind == CastEntryKind::Remove)
        || !cast.semantic_domain_arguments.is_empty()
        || cast.domain != numerics::arithmetic::ArithmeticDomain::Exact
    {
        return Err(incomplete());
    }
    if !reference.is_valid() {
        return Err(incomplete());
    }
    let TypeReferenceNode::Constrained { constraints, .. } =
        ast.type_references.type_reference(reference)
    else {
        return Err(incomplete());
    };
    let symbol = syntax
        .resolved
        .expression_symbol(&syntax.dense_index, handle)
        .ok_or_else(incomplete)?;
    if ast.type_references.constraints(*constraints).len() != 1
        || syntax
            .resolved
            .constraint_domain(&syntax.dense_index, reference, 0)
            != Some(symbol)
    {
        return Err(incomplete());
    }
    let mut owners =
        ast.root_item_handles().iter().copied().filter(|&owner| {
            syntax.resolved.item_symbol(&syntax.dense_index, owner) == Some(symbol)
        });
    let (Some(owner), None) = (owners.next(), owners.next()) else {
        return Err(incomplete());
    };
    let syntax_trees::item::Item::Domain(domain) = ast.root_item(owner) else {
        return Err(incomplete());
    };
    let file = files
        .file_at(domain.name.source_span())
        .filter(|file| {
            files.source_is_selected(file.source_id)
                && (file.origin.is_toolchain() || file.package_identity.is_some())
        })
        .ok_or_else(incomplete)?;
    if let Some(owner_name) = public_owner
        && !domain.is_public
        && !file.origin.is_toolchain()
    {
        return Err(unavailable(format!(
            "private declaration `{}` in the public contract of `{owner_name}`",
            domain.name.as_str(ast)
        )));
    }
    let path = format!(
        "{}::{}",
        file.logical_filename().map_err(unavailable)?,
        domain.name.as_str(ast)
    );
    let identity = super::declarations::nominal_identity_from_parts(
        file,
        &path,
        files.toolchain_source_identities().map_err(unavailable)?,
    )?;
    let carrier = comparison_scalar(declarations, reference)?;
    let OperandType::Integer(integer) = carrier else {
        return Err(incomplete());
    };
    Ok((
        Expression::Cast {
            value: Box::new(value),
            target: PackageReviewTypeIdentity {
                canonical: application_identity::type_identity::compiler_type_identity(
                    &integer.name(),
                ),
            },
            arithmetic_domain: PackageReviewArithmeticDomain::Exact,
            semantic_domain: Some(identity),
            semantic_domain_arguments: Vec::new(),
            form: PackageReviewCastForm::RemoveDomain,
        },
        carrier,
    ))
}

fn comparison_field(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    mut owner: TypeReferenceHandle,
    field: &str,
) -> Result<
    (
        PackageReviewNominalIdentity,
        Option<PackageReviewNominalIdentity>,
        TypeReferenceHandle,
    ),
    Vec<Diagnostic>,
> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let incomplete = || unavailable("the comparison field on its checked owner");
    let mut data = None;
    for _ in 0..16 {
        match ast.type_references.type_reference(owner) {
            TypeReferenceNode::Constrained { base_type, .. } => {
                owner = *base_type;
                continue;
            }
            TypeReferenceNode::Reference {
                referee, access, ..
            } if *access != language_core::ReferenceAccess::WriteOnly => {
                owner = *referee;
                continue;
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
        let symbol = syntax
            .resolved
            .type_symbol(&syntax.dense_index, owner)
            .ok_or_else(incomplete)?;
        let mut owners = ast.root_item_handles().iter().copied().filter(|&handle| {
            syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
        });
        let (Some(handle), None) = (owners.next(), owners.next()) else {
            return Err(incomplete());
        };
        match ast.root_item(handle) {
            syntax_trees::item::Item::TypeAlias(alias) => {
                owner = alias.expansion;
                continue;
            }
            syntax_trees::item::Item::Data(definition) => {
                if definition.supply_mode == language_core::DataSupplyMode::BoundaryOpaque
                    && definition.name.as_str(ast) == "LayoutStorage"
                    && files
                        .file_at(definition.name.source_span())
                        .is_some_and(|file| file.origin.is_toolchain())
                    && let TypeReferenceNode::Generic { arguments, .. } =
                        ast.type_references.type_reference(owner)
                    && let [subject, _policy] =
                        ast.type_references.type_reference_handles(*arguments)
                {
                    owner = *subject;
                    continue;
                }
                data = Some(definition);
                break;
            }
            syntax_trees::item::Item::Capability(_)
            | syntax_trees::item::Item::Conformance(_)
            | syntax_trees::item::Item::Const(_)
            | syntax_trees::item::Item::Domain(_)
            | syntax_trees::item::Item::Measure(_)
            | syntax_trees::item::Item::Package(_)
            | syntax_trees::item::Item::Use(_)
            | syntax_trees::item::Item::Machine(_)
            | syntax_trees::item::Item::Trait(_) => return Err(incomplete()),
        }
    }
    let Some(data) = data else {
        return Err(incomplete());
    };
    if data.generic_instance.is_some() {
        return Err(incomplete());
    }
    let mut fields = ast
        .items
        .data_members(data.members)
        .iter()
        .flat_map(|member| {
            let (case_name, members) = match member {
                DataMember::Field(value) => (None, std::slice::from_ref(value)),
                DataMember::Variant(variant) => (
                    Some(variant.name.as_str(ast)),
                    ast.items.data_payload_fields(variant.payload),
                ),
                DataMember::Retired(_) => (None, &[][..]),
            };
            members.iter().map(move |value| (case_name, value))
        })
        .filter(|(_, value)| value.name.as_str(ast) == field && value.mathematical_type.is_none());
    let (Some((case_name, value)), None) = (fields.next(), fields.next()) else {
        return Err(incomplete());
    };
    let file = files
        .file_at(data.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .ok_or_else(incomplete)?;
    let data_path = format!(
        "{}::{}",
        file.logical_filename().map_err(unavailable)?,
        data.name.as_str(ast)
    );
    let data_identity = super::declarations::nominal_identity_from_parts(
        file,
        &data_path,
        files.toolchain_source_identities().map_err(unavailable)?,
    )?;
    let case_variant = case_name.map(|variant_name| {
        let mut variant = data_identity.clone();
        variant.path.push_str("::");
        variant.path.push_str(variant_name);
        variant
    });
    let mut identity = case_variant.as_ref().unwrap_or(&data_identity).clone();
    identity.path.push_str("::");
    identity.path.push_str(field);
    let mut field_type = value.type_reference;
    if let TypeReferenceNode::Generic { arguments, .. } = ast.type_references.type_reference(owner)
        && let TypeReferenceNode::Named(param_name) = ast.type_references.type_reference(field_type)
    {
        let type_args = ast.type_references.type_reference_handles(*arguments);
        if let Some(position) = ast
            .items
            .type_parameters(data.type_parameters)
            .iter()
            .position(|param| param.name.as_str(ast) == param_name.as_str(ast))
            && let Some(&substituted) = type_args.get(position)
        {
            field_type = substituted;
        }
    }
    Ok((identity, case_variant, field_type))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OperandType {
    MathematicalInteger,
    Float(numeric_literals::FloatFormat),
    Address,
    Integer(LandedIntegerType),
    Literal(i128), // Unsuffixed integer literal; joins a peer carrier if representable.
    Boolean,
}

impl OperandType {
    // An untyped literal can join an established carrier. A runtime integer
    // enters a mathematical term only through the resolved embedding.
    fn arithmetic_result(self, other: Self) -> Option<Self> {
        let carrier = match (self, other) {
            (Self::Literal(_), carrier) => carrier,
            (carrier, _) => carrier,
        };
        (matches!(carrier, Self::Integer(_) | Self::MathematicalInteger) && self.compatible(other))
            .then_some(carrier)
    }

    fn float_format(self) -> Option<numeric_literals::FloatFormat> {
        match self {
            Self::Float(format) => Some(format),
            Self::MathematicalInteger
            | Self::Address
            | Self::Integer(_)
            | Self::Literal(_)
            | Self::Boolean => None,
        }
    }

    fn comparable(self, other: Self) -> bool {
        if self.compatible(other) {
            return true;
        }
        let is_integer = |carrier: Self| {
            matches!(
                carrier,
                Self::Integer(_) | Self::Address | Self::MathematicalInteger | Self::Literal(_)
            )
        };
        is_integer(self) && is_integer(other)
    }

    fn compatible(self, other: Self) -> bool {
        match (self, other) {
            (Self::Literal(_), Self::MathematicalInteger)
            | (Self::MathematicalInteger, Self::Literal(_)) => true,
            (Self::Literal(value), Self::Address) | (Self::Address, Self::Literal(value)) => {
                u64::try_from(value).is_ok()
            }
            (Self::Literal(value), Self::Integer(carrier))
            | (Self::Integer(carrier), Self::Literal(value)) => carrier.admits_i128(value),
            (Self::Literal(left), Self::Literal(right)) => {
                u64::try_from(left).is_ok() && u64::try_from(right).is_ok()
            }
            _ => self == other,
        }
    }
}

fn mathematical_binding(
    declarations: &PackageDeclarations,
    definition: &syntax_trees::item::MathematicalDefinition,
    receiver: &str,
) -> Result<(Expression, TypeReferenceHandle), Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    for (index, &parameter_handle) in ast
        .items
        .mathematical_parameters(definition.parameters)
        .iter()
        .enumerate()
    {
        let parameter = ast.items.mathematical_parameter(parameter_handle);
        if parameter.name.as_str(ast) == receiver {
            let syntax_trees::item::MathematicalTypeNode::Ordinary(type_ref) =
                ast.items.mathematical_type(parameter.ty)
            else {
                return Err(unavailable("a complete public mathematical definition"));
            };
            let parameter_index = u32::try_from(index)
                .map_err(|_| unavailable("a complete public mathematical definition"))?;
            return Ok((Expression::Parameter(parameter_index), *type_ref));
        }
    }
    Err(unavailable("a complete public mathematical definition"))
}

#[cfg(test)]
mod tests {
    use super::has_unconditional_route;
    use semantic_vocabulary::CrashCause::{Abort, Trap};
    use terminal_psi::{CrashRouteBucket, CrashRouteGuard};

    #[test]
    fn unguarded_crash_requires_one_matching_checked_route() {
        let route = CrashRouteBucket {
            cause: Trap,
            alternatives: vec![CrashRouteGuard::Truth],
        };
        let checked = Some(std::slice::from_ref(&route));
        assert!(has_unconditional_route(checked, Trap));
        assert!(!has_unconditional_route(checked, Abort));
        assert!(!has_unconditional_route(None, Trap));
        assert!(!has_unconditional_route(
            Some(&[route.clone(), route]),
            Trap
        ));
        assert!(!has_unconditional_route(
            Some(&[CrashRouteBucket {
                cause: Trap,
                alternatives: Vec::new()
            }]),
            Trap,
        ));
    }
}
