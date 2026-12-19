// We approve published declarations for compile-time evaluation and Build
// entry against their exact artifact, target, providers, and package selection
// permissions, issuing a receipt that the interpreter verifies on entry.
use declaration_scope::DeclarationSelectionAuthority;
use declaration_scope::require_declaration_selection as require_selection;
use psi_provider_selections::AdmittedProviderSelections;
use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
#[cfg(test)]
use semantic_vocabulary::compiler_evaluation::{
    CompilerEvaluationDeclaration, CompilerEvaluationEffects,
};
use terminal_psi::{ProofApplicationScope, ProofDeclarationId, TargetMachineCallable};
use terminal_semantics::evaluation_scope::{
    compiler_invocation_scope, declaration, evaluation_declaration,
};

#[derive(Debug, Clone)]
pub struct AdmittedCompilerEvaluation {
    providers: AdmittedProviderSelections, // Bound to `artifact`; checked before admission.
    artifact: terminal_codec::TerminalExecutionIdentity, // Exact artifact custody identity.
    target: Option<String>,
    declaration: ProofDeclarationId, // Resolved target-scope root declaration.
    requester: DeclarationCustody,
}

impl AdmittedCompilerEvaluation {
    pub const fn requester(&self) -> DeclarationCustody {
        self.requester
    }
    pub fn target(&self) -> Option<&str> {
        self.target.as_deref()
    }
    pub fn providers(&self) -> &AdmittedProviderSelections {
        &self.providers
    }
    pub fn require_invocation<'code, 'target>(
        &self,
        artifact: impl Into<terminal_codec::TerminalExecutionView<'code>>,
        target: impl Into<Option<&'target str>>,
        entry: TargetMachineCallable,
    ) -> Result<(), String> {
        let target = target.into();
        let artifact = artifact.into();
        let declaration = artifact
            .module()
            .scalars
            .scalar_applications
            .proof_scope
            .callable_declaration(entry);
        if self.artifact != artifact.custody_identity()
            || self.target.as_deref() != target
            || declaration != Some(self.declaration)
        {
            return Err(
                "compiler-evaluation admission names a different artifact, target or invocation"
                    .into(),
            );
        }
        Ok(())
    }
}

/// Grants permission to select unowned source inside one private evaluation;
/// does not confer ownership, package dependencies, or execution rights.
pub trait InvocationSourceSelection {
    fn allows_selection(
        &self,
        artifact: terminal_codec::TerminalExecutionView<'_>,
        requester: Option<ProofDeclarationId>,
        declaration: ProofDeclarationId,
    ) -> bool;

    fn allows_supplied_library(
        &self,
        _artifact: terminal_codec::TerminalExecutionView<'_>,
        _requester: Option<ProofDeclarationId>,
        _declaration: ProofDeclarationId,
    ) -> bool {
        false
    }
}

pub fn admit_compiler_evaluation<'code, 'target>(
    artifact: impl Into<terminal_codec::TerminalExecutionView<'code>>,
    target: impl Into<Option<&'target str>>,
    root: ProofDeclarationId,
    providers: AdmittedProviderSelections,
    requester: DeclarationCustody,
    authority: Option<&dyn DeclarationSelectionAuthority>,
) -> Result<AdmittedCompilerEvaluation, String> {
    admit_compiler_evaluation_with_source_consent(
        artifact, target, root, providers, requester, authority, None,
    )
}

pub fn admit_compiler_evaluation_with_source_consent<'code, 'target>(
    artifact: impl Into<terminal_codec::TerminalExecutionView<'code>>,
    target: impl Into<Option<&'target str>>,
    root: ProofDeclarationId,
    providers: AdmittedProviderSelections,
    requester: DeclarationCustody,
    authority: Option<&dyn DeclarationSelectionAuthority>,
    source_consent: Option<&dyn InvocationSourceSelection>,
) -> Result<AdmittedCompilerEvaluation, String> {
    let artifact = artifact.into();
    let target = target.into();
    if providers.execution_identity() != &artifact.custody_identity() {
        return Err("compiler-evaluation provider installation names a different artifact".into());
    }
    let scope = &artifact.module().scalars.scalar_applications.proof_scope;
    let root = scope
        .plan
        .callable(root)
        .ok_or("compiler-evaluation declaration has no body in the requested target scope")?;
    let root_facts = evaluation_declaration(scope, root)?;
    if root_facts.entry_requires {
        return Err(format!(
            "machine `{}` has an authored `requires` premise; no checked invocation proof for that premise",
            root_facts.name
        ));
    }
    terminal_semantics::evaluation_crashes::require_crash_free_evaluation(artifact.module(), root)?;
    let invocation = compiler_invocation_scope(scope, target, providers.providers(), root)?;
    for (_, owner) in scope.pending_evaluation_conditions.iter() {
        if owner.0 == 0 || invocation.dependencies.contains(owner) {
            return Err("constant invocation retains a pending target proof condition in its demanded closure; it cannot establish its own pending target condition".into());
        }
    }
    let selection_violation = require_invocation_selections(
        artifact.module(),
        &invocation.closure,
        root,
        requester,
        authority,
        |(requester, owner, _)| {
            require_invocation_selection(
                requester,
                owner,
                authority,
                source_consent.map(|consent| (artifact, consent)),
            )
        },
    )
    .err();
    invocation.require_hermetic(scope, &root_facts.name, selection_violation.as_deref())?;
    Ok(AdmittedCompilerEvaluation {
        providers,
        artifact: artifact.custody_identity(),
        target: target.map(str::to_owned),
        declaration: root,
        requester,
    })
}

/// Checks package-selection permissions for a Build entry without requiring
/// compile-time purity (Build host effects are checked separately).
pub fn admit_declaration_selections(
    artifact: terminal_codec::TerminalExecutionView<'_>,
    target: Option<&str>,
    entry: TargetMachineCallable,
    providers: &AdmittedProviderSelections,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
    authority: Option<&dyn DeclarationSelectionAuthority>,
) -> Result<CapturedBuildSelections, String> {
    if providers.execution_identity() != &artifact.custody_identity() {
        return Err(
            "declaration admission provider installation names a different artifact".into(),
        );
    }
    let scope = &artifact.module().scalars.scalar_applications.proof_scope;
    let root = scope
        .callable_declaration(entry)
        .ok_or("declaration admission entry lost its retained declaration")?;
    let root = scope
        .plan
        .callable(root)
        .ok_or("declaration admission entry has no selected target body")?;
    let invocation = compiler_invocation_scope(scope, target, providers.providers(), root)?;
    let requester = match package {
        Some(key) => DeclarationCustody::Package(key),
        None => match declaration(scope, root)?.custody {
            custody @ (DeclarationCustody::UnownedUser
            | DeclarationCustody::Toolchain
            | DeclarationCustody::ToolchainContract) => custody,
            DeclarationCustody::Package(_) | DeclarationCustody::Missing => {
                return Err("Build entry has no admitted package or captured source".into());
            }
        },
    };
    let mut captured = CapturedBuildSelections::default();
    let mut requests = Vec::new();
    require_invocation_selections(
        artifact.module(),
        &invocation.closure,
        root,
        requester,
        authority,
        |(from, to, ordinal)| {
            if package.is_none()
                && from.0 == DeclarationCustody::UnownedUser
                && matches!(
                    to.0,
                    DeclarationCustody::UnownedUser
                        | DeclarationCustody::Toolchain
                        | DeclarationCustody::Package(_)
                )
            {
                if let Some(caller) = from.1 {
                    requests.push((caller, ordinal, to.1));
                } else if to.1 == root && to.0 == DeclarationCustody::UnownedUser {
                    captured.entry = Some(entry);
                } else {
                    return Err("captured Build root changed its declaration".into());
                }
                Ok(())
            } else {
                require_selection(from.0, to.0, authority)
            }
        },
    )?;
    captured.calls = build_calls(artifact.module(), requests)?;
    Ok(captured)
}

/// Unowned source selections that the caller must verify before running Build.
#[must_use]
#[derive(Default)]
pub struct CapturedBuildSelections {
    pub entry: Option<TargetMachineCallable>, // Set when the Build entry itself is unowned user source.
    pub calls: Vec<CapturedCall>, // Site-scoped unowned call targets (`None` site means dynamic machine value).
}

type DeclarationSelection = (
    (DeclarationCustody, Option<ProofDeclarationId>),
    (DeclarationCustody, ProofDeclarationId),
    Option<usize>,
);

fn require_scope_selections(
    scope: &ProofApplicationScope,
    closure: &proof_applications::ProofApplicationReachability<ProofDeclarationId>,
    root: ProofDeclarationId,
    requester: DeclarationCustody,
    authority: Option<&dyn DeclarationSelectionAuthority>,
    mut select: impl FnMut(DeclarationSelection) -> Result<(), String>,
) -> Result<(), String> {
    select((
        (requester, None),
        (declaration(scope, root)?.custody, root),
        None,
    ))?;
    for &machine in &closure.machines {
        let facts = declaration(scope, machine)?;
        for request in facts.selections.as_ref().map_err(Clone::clone)? {
            require_selection(
                DeclarationCustody::Package(request.requester),
                DeclarationCustody::Package(request.owner),
                authority,
            )?;
        }
    }
    Ok(())
}

fn require_invocation_selections(
    module: &terminal_psi::TerminalModule,
    closure: &proof_applications::ProofApplicationReachability<ProofDeclarationId>,
    root: ProofDeclarationId,
    requester: DeclarationCustody,
    authority: Option<&dyn DeclarationSelectionAuthority>,
    mut select: impl FnMut(DeclarationSelection) -> Result<(), String>,
) -> Result<(), String> {
    let scope = &module.scalars.scalar_applications.proof_scope;
    require_scope_selections(scope, closure, root, requester, authority, &mut select)?;
    let has_ordinal_call = closure
        .invocations
        .iter()
        .any(|edge| !edge.provider && !edge.static_delegation && edge.call_ordinal.is_some());
    let selected = if has_ordinal_call {
        selected_call_request_sources(module, closure)?
    } else {
        Vec::new()
    };
    for edge in &closure.invocations {
        if !edge.provider && !edge.static_delegation {
            let source = declaration(scope, edge.source.machine())?;
            let target = declaration(scope, edge.target.machine())?;
            if let Some(ordinal) = edge.call_ordinal
                && !selected.is_empty()
            {
                let key = (edge.source.machine(), ordinal);
                if let Ok(position) =
                    lookup_sorted_by_key(&selected, &key, |(caller, ordinal, _, _)| {
                        (*caller, *ordinal)
                    })
                {
                    let (_, _, callee, supplier) = selected[position];
                    if callee != edge.target.machine() {
                        return Err("selected invocation names another canonical call".into());
                    }
                    let (DeclarationCustody::Package(caller), DeclarationCustody::Package(body)) =
                        (source.custody, target.custody)
                    else {
                        return Err("selected invocation lost its exact package custody".into());
                    };
                    let requests = source.selections.as_ref().map_err(Clone::clone)?;
                    for request in [
                        semantic_vocabulary::compiler_evaluation::DeclarationAuthorityRequest {
                            requester: caller,
                            owner: supplier,
                        },
                        semantic_vocabulary::compiler_evaluation::DeclarationAuthorityRequest {
                            requester: supplier,
                            owner: body,
                        },
                    ] {
                        if lookup_sorted_by_key(
                            requests,
                            &(request.requester, request.owner),
                            |request| (request.requester, request.owner),
                        )
                        .is_err()
                        {
                            return Err("selected invocation lost its supplier's admitted source-selection requests".into());
                        }
                    }
                    // Both requester->supplier and supplier->body edges were
                    // already checked above; do not charge this resolved call
                    // as a direct caller->body dependency.
                    continue;
                }
            }
            select((
                (source.custody, Some(edge.source.machine())),
                (target.custody, edge.target.machine()),
                edge.call_ordinal,
            ))?;
        }
    }
    Ok(())
}

// Resolves each required unowned Build selection to its call site so consent
// stays scoped to the exact site rather than the target declaration.
fn build_calls(
    module: &terminal_psi::TerminalModule,
    mut requests: Vec<(ProofDeclarationId, Option<usize>, ProofDeclarationId)>,
) -> Result<Vec<CapturedCall>, String> {
    use semantic_vocabulary::{CallableInvocationSite, InvocationSite};
    if requests.is_empty() {
        return Ok(Vec::new());
    }
    let scope = &module.scalars.scalar_applications.proof_scope;
    let mut callables = scope
        .callables
        .iter()
        .filter_map(|(_, row)| match row {
            terminal_psi::ProofCallableAssociation::Callable {
                declaration,
                callable,
            } => Some((*declaration, *callable)),
            _ => None,
        })
        .collect::<Vec<_>>();
    if callables.len() > 1 && !callables.is_sorted_by_key(|&(declaration, _)| declaration) {
        callables.sort_unstable_by_key(|&(declaration, _)| declaration);
    }
    let callable = |id| {
        let first = first_sorted_index_by(&callables, |&(declaration, _)| declaration < id);
        let &(declaration, callable) = callables.get(first)?;
        (declaration == id && callables.get(first + 1).is_none_or(|row| row.0 != id))
            .then_some(callable)
    };
    if requests.len() > 1 {
        if !requests.is_sorted() {
            requests.sort_unstable();
        }
        requests.dedup();
    }
    let mut result = Vec::with_capacity(requests.len());
    for group in requests.chunk_by(|a, b| a.0 == b.0) {
        let Some(TargetMachineCallable::Machine(caller)) = callable(group[0].0) else {
            return Err("captured Build source has no unique calling machine".into());
        };
        let machine = module
            .machine(caller)
            .ok_or("captured Build caller has no body")?;
        let sites = machine
            .module_invocations()
            .map(|call| {
                (
                    call.site,
                    TargetMachineCallable::Machine(call.inputs.callee),
                )
            })
            .chain(
                machine
                    .boundary_invocations()
                    .map(|call| (call.site, TargetMachineCallable::Boundary(call.boundary))),
            )
            .collect::<Vec<_>>();
        let mut group_dynamic_rows: Option<Vec<&[ProofDeclarationId]>> = None;
        for &(_, ordinal, declaration) in group {
            let target = callable(declaration)
                .ok_or("captured Build call has no unique target declaration")?;
            let site = if let Some(ordinal) = ordinal {
                let &(site, selected) = sites
                    .get(ordinal)
                    .ok_or("captured Build call has no emitted occurrence")?;
                if selected != target {
                    return Err("captured Build call selects a different declaration at its emitted occurrence".into());
                }
                Some(match site {
                    InvocationSite::Cleanup {
                        edge,
                        action_ordinal,
                    } => CallableInvocationSite::CleanupAction {
                        edge,
                        action_ordinal,
                    },
                    InvocationSite::Operation(_)
                    | InvocationSite::InvokeNoNormal(_)
                    | InvocationSite::ExternalCompletion(_) => {
                        CallableInvocationSite::Invocation(site)
                    }
                })
            } else {
                // Cleanup and indirect targets have no call ordinal: record
                // every matching cleanup action, and emit a `None` site if the
                // target is also used as a machine value.
                let dynamic_rows = group_dynamic_rows.get_or_insert_with(|| {
                    scope
                        .plan
                        .machines
                        .iter()
                        .filter(|(_, row)| row.machine == group[0].0)
                        .map(|(_, row)| scope.plan.symbols.span_or_empty(row.dynamic_realizations))
                        .collect()
                });
                let target_is_dynamic = dynamic_rows.iter().any(|span| span.contains(&declaration));
                let mut cleanup = false;
                for &(ref site, selected) in &sites {
                    if selected == target
                        && let InvocationSite::Cleanup {
                            edge,
                            action_ordinal,
                        } = *site
                    {
                        result.push((
                            caller,
                            Some(CallableInvocationSite::CleanupAction {
                                edge,
                                action_ordinal,
                            }),
                            target,
                        ));
                        cleanup = true;
                    }
                }
                if !target_is_dynamic && cleanup {
                    continue;
                }
                if !target_is_dynamic {
                    return Err(
                        "captured Build selection has neither a cleanup action nor a machine value"
                            .into(),
                    );
                }
                None
            };
            result.push((caller, site, target));
        }
    }
    Ok(result)
}

type CapturedCall = (
    semantic_vocabulary::MachineId,
    Option<semantic_vocabulary::CallableInvocationSite>,
    TargetMachineCallable,
);

// Collects cross-package trait-dispatched calls in the same order as source
// summaries (direct calls before boundary calls), matching each to its supplier.
fn selected_call_request_sources(
    module: &terminal_psi::TerminalModule,
    closure: &proof_applications::ProofApplicationReachability<ProofDeclarationId>,
) -> Result<
    Vec<(
        ProofDeclarationId,
        usize,
        ProofDeclarationId,
        semantic_vocabulary::PackageKeyIdentity,
    )>,
    String,
> {
    use terminal_semantics::closed_conformances::{
        declaration_package, dispatch_application, dispatch_applications,
    };
    let scope = &module.scalars.scalar_applications.proof_scope;
    let mut declarations = scope
        .callables
        .iter()
        .filter_map(|(_, row)| match row {
            terminal_psi::ProofCallableAssociation::Callable {
                declaration,
                callable: TargetMachineCallable::Machine(machine),
            } => Some((*machine, *declaration)),
            terminal_psi::ProofCallableAssociation::Callable {
                callable: TargetMachineCallable::Boundary(_),
                ..
            }
            | terminal_psi::ProofCallableAssociation::Missing => None,
        })
        .collect::<Vec<_>>();
    if declarations.len() > 1 {
        if !declarations.is_sorted() {
            declarations.sort_unstable();
        }
        if declarations.windows(2).any(|rows| rows[0].0 == rows[1].0) {
            return Err("selected invocation has ambiguous emitted declaration custody".into());
        }
    }
    let mut bodies = declarations
        .iter()
        .map(|(machine, declaration)| (*declaration, *machine))
        .collect::<Vec<_>>();
    if bodies.len() > 1 {
        if !bodies.is_sorted() {
            bodies.sort_unstable();
        }
        if bodies.windows(2).any(|rows| rows[0].0 == rows[1].0) {
            return Err("selected invocation has competing body associations".into());
        }
    }
    let mut custodies = closure
        .machines
        .iter()
        .map(|&declaration_id| {
            declaration(scope, declaration_id).map(|facts| (declaration_id, facts.custody))
        })
        .collect::<Result<Vec<_>, _>>()?;
    if custodies.len() > 1 && !custodies.is_sorted_by_key(|(declaration, _)| *declaration) {
        custodies.sort_unstable_by_key(|(declaration, _)| *declaration);
    }
    let custody = |declaration| {
        lookup_sorted_by_key(&custodies, &declaration, |(declared, _)| *declared)
            .map(|position| custodies[position].1)
            .map_err(|_| "selected invocation has no reached declaration custody")
    };
    let applications = dispatch_applications(module);
    let mut selected = Vec::new();
    for &caller in &closure.machines {
        let position = lookup_sorted_by_key(&bodies, &caller, |(declaration, _)| *declaration)
            .map_err(|_| "selected invocation lost its canonical caller")?;
        let machine = module
            .machine(bodies[position].1)
            .ok_or("selected invocation lost its caller body")?;
        let before = selected.len();
        for (ordinal, call) in machine.module_invocations().enumerate() {
            let Some(required) = call.inputs.required_contract else {
                continue;
            };
            let public = module
                .invocation_machine_contract(call.inputs.callee, Some(required))
                .ok_or("selected invocation lost its exact public/body association")?;
            let dispatch = public
                .selected_application
                .as_ref()
                .ok_or("selected invocation lost its closed application")?;
            let application =
                dispatch_application(&applications, machine.id, dispatch, call.inputs.callee)
                    .map_err(str::to_owned)?;
            let position =
                lookup_sorted_by_key(&declarations, &call.inputs.callee, |(machine, _)| *machine)
                    .map_err(|_| "selected invocation lost its callee declaration")?;
            let target = declarations[position].1;
            if let (DeclarationCustody::Package(source), DeclarationCustody::Package(body)) =
                (custody(caller)?, custody(target)?)
                && source != body
            {
                selected.push((
                    caller,
                    ordinal,
                    target,
                    source,
                    body,
                    application.declaration_identity,
                ));
            }
        }
        if selected.len() != before {
            let requests = declaration(scope, caller)?
                .selections
                .as_ref()
                .map_err(Clone::clone)?;
            if requests.windows(2).any(|pair| {
                (pair[0].requester, pair[0].owner) >= (pair[1].requester, pair[1].owner)
            }) {
                return Err("selected invocation requests are not in canonical order".into());
            }
        }
    }
    if selected.is_empty() {
        return Ok(Vec::new());
    }
    let mut identities = selected
        .iter()
        .map(|(_, _, _, _, _, identity)| *identity)
        .collect::<Vec<_>>();
    if identities.len() > 1 {
        if !identities.is_sorted() {
            identities.sort_unstable();
        }
        identities.dedup();
    }
    let packages = identities
        .into_iter()
        .map(|identity| {
            declaration_package(module, identity)
                .map(|package| (identity, package))
                .map_err(str::to_owned)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut requests = Vec::with_capacity(selected.len());
    for (caller, ordinal, target, source, body, identity) in selected {
        let position = lookup_sorted_by_key(&packages, &identity, |(identity, _)| *identity)
            .map_err(|_| "selected invocation lost its declaration package")?;
        if let Some(package) = packages[position].1
            && source != package
            && body != package
        {
            requests.push((caller, ordinal, target, package));
        }
    }
    if requests.len() > 1 && !requests.is_sorted() {
        requests.sort_unstable();
    }
    Ok(requests)
}

#[test]
fn declaration_admission_preserves_authority_without_a_pure_effect_floor() {
    use proof_applications::ProofApplicationReachability;
    use semantic_vocabulary::compiler_evaluation::DeclarationAuthorityRequest;
    let root = ProofDeclarationId(1);
    let package = semantic_vocabulary::PackageKeyIdentity::from_digest([1; 32]).unwrap();
    let other = semantic_vocabulary::PackageKeyIdentity::from_digest([2; 32]).unwrap();
    let facts = CompilerEvaluationDeclaration {
        name: "build".into(),
        custody: DeclarationCustody::Package(package),
        effects: CompilerEvaluationEffects {
            services: vec!["explicit host service".into()],
            may_suspend: true,
            may_block: false,
        },
        local_terminates: false,
        entry_requires: false,
        linear_carrier: None,
        invocation_refusal: None,
        selections: Ok(Vec::new()),
    };
    let closure = ProofApplicationReachability {
        machines: vec![root],
        calls: Vec::new(),
        invocations: Vec::new(),
    };
    // Checks root ownership and source selection requests without call edges.
    let scope_for = |facts: Result<CompilerEvaluationDeclaration, String>| {
        let mut scope = ProofApplicationScope::default();
        scope
            .callable_headers
            .insert(terminal_psi::ProofCallableHeader {
                declaration: root,
                compiler_evaluation: facts,
                ..Default::default()
            });
        scope
    };
    let check = |facts| {
        require_scope_selections(
            &scope_for(facts),
            &closure,
            root,
            DeclarationCustody::Package(package),
            None,
            |(from, to, _)| require_invocation_selection(from, to, None, None),
        )
    };
    assert!(check(Ok(facts.clone())).is_ok());
    let mut host_call = facts.clone();
    let reason = "proof scope needs the actual selected boundary correspondence";
    host_call.invocation_refusal = Some(reason.into());
    assert!(check(Ok(host_call.clone())).is_ok());
    assert_eq!(
        evaluation_declaration(&scope_for(Ok(host_call)), root).unwrap_err(),
        reason,
    );
    let mut foreign = facts.clone();
    foreign.selections = Ok(vec![DeclarationAuthorityRequest {
        requester: package,
        owner: other,
    }]);
    assert!(
        check(Ok(foreign))
            .unwrap_err()
            .contains("dependency selection authority")
    );
    let mut missing = facts.clone();
    missing.custody = DeclarationCustody::Missing;
    assert!(check(Ok(missing)).unwrap_err().contains("provenance"));
    assert_eq!(
        check(Err("lost declaration facts".into())).unwrap_err(),
        "lost declaration facts"
    );
    let invocation = terminal_semantics::evaluation_scope::CompilerInvocationScope {
        selected: Vec::new(),
        closure,
        dependencies: vec![root],
    };
    assert!(
        invocation
            .require_hermetic(&scope_for(Ok(facts)), "build", None)
            .is_err()
    );
}

fn require_invocation_selection(
    requester: (DeclarationCustody, Option<ProofDeclarationId>),
    owner: (DeclarationCustody, ProofDeclarationId),
    authority: Option<&dyn DeclarationSelectionAuthority>,
    source_consent: Option<(
        terminal_codec::TerminalExecutionView<'_>,
        &dyn InvocationSourceSelection,
    )>,
) -> Result<(), String> {
    if requester.0 == DeclarationCustody::UnownedUser
        && source_consent.is_some_and(|(artifact, consent)| {
            artifact.module().identities.invocation_scope().is_some()
                && match owner.0 {
                    DeclarationCustody::UnownedUser => {
                        consent.allows_selection(artifact, requester.1, owner.1)
                    }
                    DeclarationCustody::Package(_) => {
                        consent.allows_supplied_library(artifact, requester.1, owner.1)
                    }
                    DeclarationCustody::Toolchain
                    | DeclarationCustody::ToolchainContract
                    | DeclarationCustody::Missing => false,
                }
        })
    {
        return Ok(());
    }
    require_selection(requester.0, owner.0, authority)
}

// Endpoint checks handle small or boundary-hit slices before binary search.
fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

fn lookup_sorted_by_key<T, K: Ord>(
    slice: &[T],
    target: &K,
    mut key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match key(first).cmp(target) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match key(&slice[last_index]).cmp(target) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                Err(1)
            } else {
                match slice[1..last_index].binary_search_by_key(target, key) {
                    Ok(offset) => Ok(1 + offset),
                    Err(offset) => Err(1 + offset),
                }
            }
        }
    }
}
