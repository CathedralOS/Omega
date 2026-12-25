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

mod calls_and_arguments;
mod operands;
mod predicates;

use operands::*;

#[derive(Clone)]
struct MatchArmCaptureBinding {
    capture: arena::Handle<syntax_trees::expression::MatchSubjectCapture>,
    depth: u32,
    case_identity: PackageReviewNominalIdentity,
    payload: arena::HandleSpan<syntax_trees::item::DataField>,
}

#[derive(Clone)]
struct CaseGuard {
    subject: Expression,
    case: PackageReviewNominalIdentity,
}

#[derive(Clone, Copy)]
enum ScopeKind<'a> {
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

struct Scope<'a> {
    kind: ScopeKind<'a>,
    case_guards: &'a [CaseGuard],
}

fn collect_case_guards(expression: &Expression, out: &mut Vec<CaseGuard>) {
    if let Expression::CaseMembership { subject, case } = expression {
        out.push(CaseGuard {
            subject: (**subject).clone(),
            case: case.clone(),
        });
    } else if let Expression::Binary {
        operator: Comparison::And,
        left,
        right,
        ..
    } = expression
    {
        collect_case_guards(left, out);
        collect_case_guards(right, out);
    }
}

pub(super) fn mathematical_definition_body(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner: &str,
    definition: &syntax_trees::item::MathematicalDefinition,
    body: ExpressionHandle,
) -> Result<Expression, Vec<Diagnostic>> {
    let scope = Scope::new(ScopeKind::MathematicalDefinition(definition, owner, files));
    scope.predicate(declarations, body, 0)
}

pub(super) fn domain_facts(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    domain: &DomainDefinition,
) -> Result<Vec<Fact>, Vec<Diagnostic>> {
    let scope = Scope::new(ScopeKind::Domain(domain, files));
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
    let scope = Scope::new(ScopeKind::Data(identity, data, owner, files));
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
    let scope = Scope::new(ScopeKind::Callable(
        state,
        PackageReviewContractKind::Requires,
        files,
        owner,
        owner_parameters,
        type_parameters,
        &[],
        &[],
    ));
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
        let initial_guards: Vec<CaseGuard> = result_case_identity
            .as_ref()
            .map(|result_case| {
                vec![CaseGuard {
                    subject: Expression::Result,
                    case: result_case.result_case.clone(),
                }]
            })
            .unwrap_or_default();
        let scope = Scope {
            kind: ScopeKind::Callable(
                state,
                kind,
                files,
                owner,
                owner_parameters,
                type_parameters,
                &[],
                owner_trait_arguments,
            ),
            case_guards: &initial_guards,
        };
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
    fn new(kind: ScopeKind<'a>) -> Self {
        Self {
            kind,
            case_guards: &[],
        }
    }

    fn with_case_guards<'b>(&self, case_guards: &'b [CaseGuard]) -> Scope<'b>
    where
        'a: 'b,
    {
        Scope {
            kind: self.kind,
            case_guards,
        }
    }

    fn active_case_for(&self, subject: &Expression) -> Option<&PackageReviewNominalIdentity> {
        self.case_guards
            .iter()
            .rev()
            .find_map(|guard| (guard.subject == *subject).then_some(&guard.case))
    }

    fn files(&self) -> &'a SourceMap {
        match self.kind {
            ScopeKind::Data(_, _, _, files)
            | ScopeKind::Domain(_, files)
            | ScopeKind::Callable(_, _, files, _, _, _, _, _)
            | ScopeKind::MathematicalDefinition(_, _, files) => files,
        }
    }

    fn public_owner(&self) -> Option<&'a str> {
        match self.kind {
            ScopeKind::Data(identity, _, _, _) => Some(identity.path.as_str()),
            ScopeKind::Domain(..) => None,
            ScopeKind::Callable(_, _, _, public_owner, _, _, _, _) => public_owner,
            ScopeKind::MathematicalDefinition(_, owner, _) => Some(owner),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{CaseGuard, collect_case_guards, has_unconditional_route};
    use review_evidence::record::{
        PackageReviewContractBinaryOperator, PackageReviewContractExpression,
        PackageReviewContractOperatorMeaning, PackageReviewContractUnaryOperator,
        PackageReviewNominalIdentity, PackageReviewNominalOwner,
    };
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

    #[test]
    fn collect_case_guards_propagates_conjunctions_and_blocks_disjunctions_and_negations() {
        let package_owner = PackageReviewNominalOwner::Package(
            semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]).unwrap(),
        );
        let complete_case = PackageReviewNominalIdentity {
            owner: package_owner,
            path: "console.omg::LineReadResult::LineComplete".into(),
        };
        let error_case = PackageReviewNominalIdentity {
            owner: package_owner,
            path: "console.omg::LineReadResult::Error".into(),
        };
        let complete_membership = PackageReviewContractExpression::CaseMembership {
            subject: Box::new(PackageReviewContractExpression::Result),
            case: complete_case.clone(),
        };
        let error_membership = PackageReviewContractExpression::CaseMembership {
            subject: Box::new(PackageReviewContractExpression::Result),
            case: error_case.clone(),
        };
        let conjunction = PackageReviewContractExpression::Binary {
            meaning: PackageReviewContractOperatorMeaning::Builtin,
            operator: PackageReviewContractBinaryOperator::And,
            left: Box::new(complete_membership.clone()),
            right: Box::new(PackageReviewContractExpression::Boolean(true)),
        };
        let mut conjunctive_guards: Vec<CaseGuard> = Vec::new();
        collect_case_guards(&conjunction, &mut conjunctive_guards);
        assert_eq!(conjunctive_guards.len(), 1);
        assert_eq!(
            conjunctive_guards[0].subject,
            PackageReviewContractExpression::Result
        );
        assert_eq!(conjunctive_guards[0].case, complete_case);

        let disjunction = PackageReviewContractExpression::Binary {
            meaning: PackageReviewContractOperatorMeaning::Builtin,
            operator: PackageReviewContractBinaryOperator::Or,
            left: Box::new(complete_membership.clone()),
            right: Box::new(error_membership),
        };
        let mut disjunctive_guards: Vec<CaseGuard> = Vec::new();
        collect_case_guards(&disjunction, &mut disjunctive_guards);
        assert!(disjunctive_guards.is_empty());

        let negated = PackageReviewContractExpression::Unary {
            operator: PackageReviewContractUnaryOperator::LogicalNot,
            operand: Box::new(complete_membership),
        };
        let mut negated_guards: Vec<CaseGuard> = Vec::new();
        collect_case_guards(&negated, &mut negated_guards);
        assert!(negated_guards.is_empty());
    }
}
