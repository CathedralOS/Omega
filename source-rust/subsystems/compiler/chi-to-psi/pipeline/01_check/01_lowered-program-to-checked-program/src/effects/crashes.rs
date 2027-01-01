// Forms CrashCoverage goals for crash terminators, trapping ops, CPU-feature traps, and callee routes, and eliminates proved-impossible routes on undeclared wrappers.

use arena::IdTable;
use semantic_vocabulary::{
    BlockId, CrashCause, InvocationSite, MachineId, ObligationId, OperationId, Proposition,
    ScalarType, ValueId,
};
use terminal_check_tables::obligations::CrashSite;
use terminal_check_tables::{Checked, Construct, MachineTables, RefusalReason};
use terminal_psi::{
    CrashRouteBucket, CrashRouteGuard, TerminalMachine, TerminalModule, Terminator,
};

use crate::places::Storage;
use crate::refusal;
use terminal_semantics::descriptor_results::DescriptorAnalysis;

/// The storage a crash goal reads, and the descriptor results it reads with.
type Observed<'s, 'a> = (&'s Storage<'a>, &'s mut DescriptorAnalysis<'a>);

// Restates the machine's published coverage over entry storage (`entry_goal`,
// so unread elements keep their formal form) and combines it with the site's
// guard: `Path` (path decisions already known before a Crash terminator),
// `Route` (implication from a callee/fault predicate—kept strict via plain
// `substitute` so dropping an alternative can never under-approximate a crash),
// or `Unless` (definedness-or-coverage for a TrappingInteger operation).
pub(crate) fn coverage_goal<'a>(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    (storage, references): Observed<'_, 'a>,
    tables: &MachineTables,
    types: &IdTable<ValueId, ScalarType>,
    id: MachineId,
    obligation: ObligationId,
    site: CrashSite,
    cause: CrashCause,
) -> Checked<Proposition> {
    let concerns = Construct::Obligation(obligation);
    let coverage = crate::entry_goal(
        &coverage(&lowered.contract.crash_routes, cause),
        &mut storage.at_entry(references, tables),
    )
    .map_err(|unbound| unbound.refusal(id, concerns))?;
    // An unconditional coverage holds whatever a call's route says, so the
    // route need not be restated over the caller's storage.
    let covered = coverage == Proposition::Truth;
    let guard = match site {
        CrashSite::Block(block) => block_site(
            module,
            lowered,
            (storage, &mut *references),
            tables,
            id,
            concerns,
            block,
            cause,
            covered,
        )?,
        CrashSite::Operation(operation) => operation_site(
            module,
            lowered,
            (storage, &mut *references),
            tables,
            types,
            id,
            concerns,
            operation,
            cause,
            covered,
        )?,
    };
    Ok(compose_goal(guard, coverage))
}

fn compose_goal(guard: Guard, coverage: Proposition) -> Proposition {
    match guard {
        Guard::Unless(completes) => match coverage {
            Proposition::Truth => Proposition::Truth,
            Proposition::Falsehood => completes,
            coverage @ Proposition::Atom(_)
            | coverage @ Proposition::CpuSupports(_)
            | coverage @ Proposition::Equal(..)
            | coverage @ Proposition::LessThan(..)
            | coverage @ Proposition::LessOrEqual(..)
            | coverage @ Proposition::IntegerMathEqual(..)
            | coverage @ Proposition::IntegerMathLessThan(..)
            | coverage @ Proposition::IntegerMathLessOrEqual(..)
            | coverage @ Proposition::IeeeFloatComparison { .. }
            | coverage @ Proposition::ScalarIeeeFloatComparison { .. }
            | coverage @ Proposition::StructuralCaseMembership { .. }
            | coverage @ Proposition::Conjunction(_)
            | coverage @ Proposition::Disjunction(_)
            | coverage @ Proposition::Implication { .. }
            | coverage @ Proposition::ContentConservation(_)
            | coverage @ Proposition::FloatIntegerConversion(_)
            | coverage @ Proposition::IeeeFloatIntegerExact { .. }
            | coverage @ Proposition::IntegerIeeeFloatExact { .. }
            | coverage @ Proposition::DeclarationIdentity(_)
            | coverage @ Proposition::IsMere(_)
            | coverage @ Proposition::Squash(_)
            | coverage @ Proposition::Boxed(_)
            | coverage @ Proposition::Universal { .. }
            | coverage @ Proposition::PortWritten { .. }
            | coverage @ Proposition::ModelSpecificWritten { .. } => {
                Proposition::Disjunction(vec![completes, coverage])
            }
        },
        Guard::Path(mut parts) => {
            if coverage != Proposition::Truth {
                parts.push(coverage);
            }
            match parts.len() {
                0 => Proposition::Truth,
                1 => parts.remove(0),
                _ => Proposition::Conjunction(parts),
            }
        }
        Guard::Route(route) => match (route, coverage) {
            (Proposition::Falsehood, _) | (_, Proposition::Truth) => Proposition::Truth,
            (Proposition::Truth, coverage) => coverage,
            (route, coverage) => Proposition::Implication {
                premise: Box::new(route),
                conclusion: Box::new(coverage),
            },
        },
    }
}

/// What a crash site's guard is.
#[derive(Clone)]
enum Guard {
    /// A `Crash` terminator's clauses: path decisions known before it.
    Path(Vec<Proposition>),
    /// A callee route restated over actuals or an instruction fault predicate.
    Route(Proposition),
    /// A Trapping operation's: it crashes unless this holds.
    Unless(Proposition),
}

/// A callee's guard for `cause`: the disjunction of its published
/// alternatives, when it may crash with that cause at all.
fn route(routes: &[CrashRouteBucket], cause: CrashCause) -> Option<Proposition> {
    routes
        .iter()
        .find(|bucket| bucket.cause == cause)
        .map(coverage_of_bucket)
}

/// A trapping primitive supplies its definedness guard; other operations
/// use their exact invocation row and public crash contract.
fn operation_site<'a>(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    observed: Observed<'_, 'a>,
    tables: &MachineTables,
    types: &IdTable<ValueId, ScalarType>,
    id: MachineId,
    concerns: Construct,
    operation: OperationId,
    cause: CrashCause,
    covered: bool,
) -> Checked<Guard> {
    let found = lowered
        .blocks
        .iter()
        .flat_map(|block| &block.operations)
        .find(|found| found.id == operation)
        .ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                concerns,
                "crash coverage names no operation in this machine",
            )
        })?;
    if cause == CrashCause::Trap {
        let mut requirements = Vec::new();
        for &(site, feature, policy) in &tables.cpu_obligations {
            if site != operation {
                continue;
            }
            if policy == language_core::cpu_features::CpuFeaturePolicy::Disabled {
                return Err(refusal(
                    RefusalReason::Unsupported,
                    id,
                    concerns,
                    "instruction requires a disabled CPU feature",
                ));
            }
            // Each missing extension is independently sufficient to fault on its ISA.
            // Guarding with the ISA baseline lets portable cross-arch wrappers write
            // `(sse2 && !x86_ext) || (neon && !arm_ext)` while remaining implied by
            // single-arch `!cpu_supports(feature)` routes.
            let baseline = match feature {
                language_core::cpu_features::CpuFeature::X86_64(_) => {
                    language_core::cpu_features::CpuFeature::X86_64(
                        language_core::cpu_features::X86TargetFeature::Sse2,
                    )
                }
                language_core::cpu_features::CpuFeature::Aarch64(_) => {
                    language_core::cpu_features::CpuFeature::Aarch64(
                        language_core::cpu_features::Aarch64TargetFeature::Neon,
                    )
                }
            };
            let missing = Proposition::Implication {
                premise: Box::new(Proposition::CpuSupports(feature)),
                conclusion: Box::new(Proposition::Falsehood),
            };
            // A runtime override can make the baseline feature itself a requirement.
            // Guarding its absence with its presence would make the trap impossible.
            requirements.push(if feature == baseline {
                missing
            } else {
                Proposition::Conjunction(vec![Proposition::CpuSupports(baseline), missing])
            });
        }
        if !requirements.is_empty() {
            return Ok(Guard::Route(if requirements.len() == 1 {
                requirements.remove(0)
            } else {
                Proposition::Disjunction(requirements)
            }));
        }
    }
    if let Some(semantics) = terminal_semantics::trapping_integer_semantics(found, types)
        .map_err(crate::semantics_refusal(id, found.id))?
    {
        if cause != CrashCause::Trap {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                id,
                concerns,
                "a trapping primitive has only the Trap crash cause",
            ));
        }
        return semantics
            .completes()
            .kernel_proposition()
            .map(Guard::Unless)
            .map_err(crate::semantics_refusal(id, found.id));
    }
    call_site(
        module,
        lowered,
        observed,
        tables,
        id,
        concerns,
        InvocationSite::Operation(operation),
        cause,
        covered,
    )
}

/// Use the same actual invocation, public contract and actual binding as call
/// requirements. The call's retained crash continuations are checked against
/// that contract when the call is admitted (`minted`); the route is judged
/// from the contract itself, where each storage observation can be read.
fn call_site<'a>(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    observed: Observed<'_, 'a>,
    tables: &MachineTables,
    id: MachineId,
    concerns: Construct,
    site: InvocationSite,
    cause: CrashCause,
    covered: bool,
) -> Checked<Guard> {
    let refuse = || {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "the invocation is not a call that may crash with this cause",
        )
    };
    let mut rows = tables
        .invocations
        .iter()
        .filter(|(_, row)| row.site == site);
    let (Some((invocation, row)), None) = (rows.next(), rows.next()) else {
        return Err(refuse());
    };
    let call = crate::call_contracts::invocation(module, lowered, tables, invocation, row)?;
    let guard = route(call.contract.crash_routes, cause).ok_or_else(refuse)?;
    if guard == Proposition::Falsehood || covered {
        return Ok(Guard::Route(guard));
    }
    crate::at_call_actuals(
        observed,
        tables,
        (invocation, row, &call),
        id,
        concerns,
        &guard,
        crate::CallClauseMode::Direct,
    )
    .map(Guard::Route)
}

/// The guard of a block site: a `Crash` terminator's clauses, or a no-normal
/// call's callee route.
fn block_site<'a>(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    observed: Observed<'_, 'a>,
    tables: &MachineTables,
    id: MachineId,
    concerns: Construct,
    site: BlockId,
    cause: CrashCause,
    covered: bool,
) -> Checked<Guard> {
    let block = crate::arrivals::block(lowered, site).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "the crash site is past the end",
        )
    })?;
    match &block.terminator {
        Terminator::Crash {
            cause: crashes,
            site_guard,
            ..
        } if *crashes == cause => Ok(Guard::Path(
            site_guard
                .iter()
                .map(|term| term.proposition().clone())
                .collect(),
        )),
        Terminator::InvokeNoNormal { edge, .. } => call_site(
            module,
            lowered,
            observed,
            tables,
            id,
            concerns,
            InvocationSite::InvokeNoNormal(*edge),
            cause,
            covered,
        ),
        Terminator::ExternalCompletion { edge, .. } => call_site(
            module,
            lowered,
            observed,
            tables,
            id,
            concerns,
            InvocationSite::ExternalCompletion(*edge),
            cause,
            covered,
        ),
        Terminator::EliminateEmpty { .. }
        | Terminator::Jump { .. }
        | Terminator::Conditional { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "the site does not crash with this cause",
        )),
    }
}

/// The disjunction of the alternatives a machine's published `routes` hold
/// for `cause`: `Truth` when one is unconditional, `Falsehood` when there are
/// none.
fn coverage(routes: &[CrashRouteBucket], cause: CrashCause) -> Proposition {
    routes
        .iter()
        .find(|bucket| bucket.cause == cause)
        .map_or(Proposition::Falsehood, coverage_of_bucket)
}

fn coverage_of_bucket(bucket: &CrashRouteBucket) -> Proposition {
    if bucket
        .alternatives
        .iter()
        .any(|alternative| matches!(alternative, CrashRouteGuard::Truth))
    {
        return Proposition::Truth;
    }
    match bucket.alternatives.as_slice() {
        [] => Proposition::Falsehood,
        [CrashRouteGuard::Predicate(term)] => term.proposition().clone(),
        alternatives => {
            let mut props = Vec::with_capacity(alternatives.len());
            for alternative in alternatives {
                if let CrashRouteGuard::Predicate(term) = alternative {
                    props.push(term.proposition().clone());
                }
            }
            Proposition::Disjunction(props)
        }
    }
}

/// Propagate selected static callback contracts through checked wrappers and
/// eliminate proved-impossible crash routes on compiler-synthesized evaluation
/// wrappers that carry no authored crash clause (`declared_crash_routes == None`).
///
/// Fixed authored routes are never narrowed from private bodies here (`wiki/spec/language/state_contracts.md#explicit-call-contracts`).
/// Constant initializers, const arguments, array extents, and `@const-invocation`
/// wrappers have no user-written `crashes` syntax; stage 05 publishes every
/// syntactically reached cause on them as `Truth` so build-time admission can
/// diagnose genuinely possible crashes. When every crash site of a cause in
/// such a wrapper is proved impossible under its actual arguments and branch
/// guards (for example `guarded(3u8)` against `crashes? Trap x == 0` or an
/// unreachable `match false` arm), remove that cause (or narrow it to
/// `Falsehood` while callers retain a `CrashCoverage` obligation) before final
/// kernel-certified discharge.
pub(crate) fn specialize_crash_routes(
    scope: &mut crate::formation::ContractCheckingScope<'_>,
    unreached: &crate::discharge::Unreached,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let order = callees_first(scope.source())?;
    if order.is_empty() {
        return Ok(());
    }
    let callers = IncomingCalls::index(scope.source());
    let mut next = 0;
    let mut carried: Option<(terminal_semantics::ReusableModuleAnalyses, Vec<usize>)> = None;
    while next < order.len() {
        let analyses = std::sync::OnceLock::new();
        if let Some((previous, dirty)) = carried.take() {
            let source = scope.source();
            let rebound =
                terminal_semantics::ModuleAnalyses::from_reusable(&source.module, previous, &dirty)
                    .map(|rows| rows.with_nominal_calls(&source.nominal_calls));
            let _ = analyses.set(rebound);
        }
        let mut published = None;
        let mut failed = None;
        while next < order.len() {
            let id = order[next];
            next += 1;
            let incoming = match terminal_check_tables::row(&callers, id, id, Construct::Machine) {
                Ok(incoming) => incoming,
                Err(error) => {
                    failed = Some(error);
                    break;
                }
            };
            let module = &scope.source().module;
            let machine = crate::terminal_machine(&module.machines, id, id)?;
            if machine.declared_crash_routes.is_some() {
                // Authored routes only change through callback projection.
                // Allocate a candidate only when a bucket actually changes.
                let mut proposed = None;
                for (slot, bucket) in machine.crash_routes.iter().enumerate() {
                    if let Some(projected) =
                        terminal_semantics::calls::operational_dependencies::callback_crash_route_in_module(
                            module, machine, bucket,
                        )
                        && projected != *bucket
                    {
                        proposed.get_or_insert_with(|| machine.contract.clone()).crash_routes[slot] = projected;
                    }
                }
                if let Some(proposed) = proposed
                    && crate::formation::contract(module, id, &proposed, activity).is_ok()
                {
                    published = Some((id, proposed.crash_routes, incoming));
                    break;
                }
                continue;
            }
            match narrow_undeclared_machine(
                scope,
                &analyses,
                id,
                incoming,
                unreached,
                inhabitation,
                activity,
            ) {
                Ok(Some(routes)) => {
                    published = Some((id, routes, incoming));
                    break;
                }
                Ok(None) => {}
                Err(error) => {
                    failed = Some(error);
                    break;
                }
            }
        }
        // Publication rewrites the callee contract and the crash continuations
        // at its incoming sites. Detach before taking the mutable module borrow.
        let detached = analyses.into_inner();
        if next < order.len()
            && let Some((id, _, incoming)) = &published
            && let Some(Ok(rows)) = detached
            && let Some(slot) = rows.machine_slots().slot(*id)
        {
            let mut dirty = incoming
                .sites
                .iter()
                .map(|site| site.machine)
                .collect::<Vec<_>>();
            dirty.push(slot);
            dirty.sort_unstable();
            dirty.dedup();
            carried = Some((rows.into_reusable(), dirty));
        }
        if let Some(error) = failed {
            return Err(error);
        }
        if let Some((id, routes, incoming)) = published {
            scope.publish_crash_routes(id, routes, incoming, activity)?;
        }
    }
    Ok(())
}

/// Whether `machine` is a compiler-synthesized body with no authored crash
/// clause and at least one unconditional (`Truth`) route from stage 05.
fn has_undeclared_unconditional_route(machine: &TerminalMachine) -> bool {
    !machine.blocks.is_empty()
        && machine.contract.declared_crash_routes.is_none()
        && !machine.contract.declared_must_crash
        && machine
            .contract
            .crash_routes
            .iter()
            .any(|bucket| bucket.alternatives.contains(&CrashRouteGuard::Truth))
}

fn may_specialize(machine: &TerminalMachine) -> bool {
    has_undeclared_unconditional_route(machine)
        || machine
            .closed_reach_application
            .as_ref()
            .is_some_and(|application| {
                !machine.crash_routes.is_empty()
                    && application
                        .crash_dependencies
                        .iter()
                        .any(|dependency| !dependency.concrete && !dependency.parameters.is_empty())
            })
}

/// Eligible wrappers in postorder (callees before callers) so a
/// constant initializer's eliminated cause reaches its `@const-invocation`
/// caller in the same pass.
fn callees_first(
    elaboration: &terminal_check_tables::program::Elaboration,
) -> Checked<Vec<MachineId>> {
    use terminal_check_tables::edges::Callee;
    use terminal_psi::TargetMachineCallable;

    if !elaboration.module.machines.iter().any(may_specialize) {
        return Ok(Vec::new());
    }
    let tables = &elaboration.tables.machines;
    let mut eligible = tables.map(|_, _| false);
    let mut roots = Vec::new();
    for machine in &elaboration.module.machines {
        if may_specialize(machine)
            && let Some(slot) = eligible.get_mut(machine.id)
        {
            *slot = true;
            roots.push(machine.id);
        }
    }
    if roots.is_empty() {
        return Ok(Vec::new());
    }
    let direct_callees = |id: MachineId| -> Checked<Vec<MachineId>> {
        let machine_tables = terminal_check_tables::row(tables, id, id, Construct::Machine)?;
        let mut called = Vec::new();
        for row in machine_tables.invocations.values() {
            if let Callee::Declared(TargetMachineCallable::Machine(callee)) = row.callee
                && callee != id
                && !called.contains(&callee)
            {
                called.push(callee);
            }
        }
        Ok(called)
    };
    let mut seen = tables.map(|_, _| false);
    let mut order = Vec::with_capacity(roots.len());
    for root in roots {
        if seen.get(root) != Some(&false) {
            continue;
        }
        *seen.get_mut(root).expect("root is in tables") = true;
        let mut open = vec![(root, direct_callees(root)?)];
        while let Some((id, pending)) = open.last_mut() {
            let id = *id;
            match pending.pop() {
                Some(callee) => {
                    if let Some(reached) = seen.get_mut(callee)
                        && !std::mem::replace(reached, true)
                    {
                        open.push((callee, direct_callees(callee)?));
                    }
                }
                None => {
                    open.pop();
                    if eligible.get(id) == Some(&true) {
                        order.push(id);
                    }
                }
            }
        }
    }
    Ok(order)
}

#[derive(Default)]
pub(crate) struct IncomingCalls {
    called: bool,           // True if any invocation row in the module targets this machine.
    sites: Vec<CallerSite>, // Direct call/InvokeNoNormal sites whose crash_continuations mirror this machine's routes.
}

struct CallerSite {
    machine: usize,           // Index into TerminalModule::machines.
    block: usize,             // Index into caller.blocks.
    operation: Option<usize>, // Some(op_idx) for a Call* operation, None for InvokeNoNormal terminator.
}

impl IncomingCalls {
    fn index(
        elaboration: &terminal_check_tables::program::Elaboration,
    ) -> IdTable<MachineId, Self> {
        use terminal_check_tables::edges::Callee;
        use terminal_psi::TargetMachineCallable;

        let tables = &elaboration.tables.machines;
        let mut incoming = tables.map(|_, _| Self::default());
        for machine in tables.values() {
            for row in machine.invocations.values() {
                if let Callee::Declared(TargetMachineCallable::Machine(callee)) = row.callee
                    && let Some(calls) = incoming.get_mut(callee)
                {
                    calls.called = true;
                }
            }
        }

        for (machine, caller) in elaboration.module.machines.iter().enumerate() {
            if tables.get(caller.id).is_none() {
                continue;
            }
            for (block, body) in caller.blocks.iter().enumerate() {
                for (operation, entry) in body.operations.iter().enumerate() {
                    if let Some(call) = entry.module_invocation()
                        && call.required_contract.is_none()
                        && let Some(calls) = incoming.get_mut(call.callee)
                    {
                        calls.sites.push(CallerSite {
                            machine,
                            block,
                            operation: Some(operation),
                        });
                    }
                }
                if let Some(call) = body.terminator.module_invocation()
                    && call.required_contract.is_none()
                    && let Some(calls) = incoming.get_mut(call.callee)
                {
                    calls.sites.push(CallerSite {
                        machine,
                        block,
                        operation: None,
                    });
                }
            }
        }
        incoming
    }

    pub(crate) fn caller_machines(&self, module: &TerminalModule) -> Vec<MachineId> {
        self.sites
            .iter()
            .map(|site| module.machines[site.machine].id)
            .collect()
    }
}

fn narrow_undeclared_machine<'module>(
    scope: &'module crate::formation::ContractCheckingScope<'_>,
    analyses: &std::sync::OnceLock<crate::InferenceAnalyses<'module>>,
    id: MachineId,
    incoming: &IncomingCalls,
    unreached: &crate::discharge::Unreached,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<Option<Vec<CrashRouteBucket>>> {
    use terminal_check_tables::obligations::ObligationKind;
    use terminal_psi::CrashPredicateTerm;

    let elaboration = scope.source();
    let module = &elaboration.module;
    let lowered = crate::terminal_machine(&module.machines, id, id)?;
    if !has_undeclared_unconditional_route(lowered) {
        return Ok(None);
    }

    let original =
        terminal_check_tables::row(&elaboration.tables.machines, id, id, Construct::Machine)?;
    let mut scratch = original.clone();
    let (_, narrowed, _) = crate::discharge::with_prepared_machine(
        scope.formed(),
        None,
        None,
        Some(analyses.get_or_init(|| {
            crate::formation::ContractCheckingScope::build_analyses(
                module,
                &elaboration.nominal_calls,
            )
        })),
        false,
        id,
        &mut scratch,
        inhabitation,
        crate::minted::ClaimRows::Alone,
        |mut machine, scratch| {
            let beyond = unreached.values(lowered, scratch);
            let call_witnesses = unreached.call_witnesses(lowered, scratch);
            let (_, reusable_knowledge) = machine.check_joins(
                scratch,
                None,
                None,
                &beyond,
                crate::equality::LawScope {
                    instances: &[],
                    identities: None,
                },
                true,
                None,
                activity,
            )?;
            let mut sites = Vec::new();
            for (obligation, row) in scratch.obligations.iter() {
                if let ObligationKind::CrashCoverage { site, cause } = row.kind {
                    let concerns = Construct::Obligation(obligation);
                    let guard = match site {
                        CrashSite::Block(block) => block_site(
                            module,
                            lowered,
                            (machine.storage, machine.references),
                            scratch,
                            id,
                            concerns,
                            block,
                            cause,
                            false,
                        ),
                        CrashSite::Operation(operation) => operation_site(
                            module,
                            lowered,
                            (machine.storage, machine.references),
                            scratch,
                            machine.types,
                            id,
                            concerns,
                            operation,
                            cause,
                            false,
                        ),
                    };
                    let guard = match guard {
                        Ok(guard) => Some(guard),
                        Err(refusal) if matches!(refusal.reason, RefusalReason::Unproved(_)) => {
                            None
                        }
                        Err(refusal) => return Err(refusal),
                    };
                    sites.push((obligation, row.created_at, cause, guard));
                }
            }
            let mut knowledge = match reusable_knowledge {
                Some(index) => index,
                None => crate::KnowledgeIndex::new(machine.graph, scratch)?,
            };
            let mut alternatives: Vec<(CrashCause, CrashRouteGuard)> = Vec::new();
            for bucket in &lowered.contract.crash_routes {
                if !bucket.alternatives.contains(&CrashRouteGuard::Truth) {
                    for guard in &bucket.alternatives {
                        alternatives.push((bucket.cause, guard.clone()));
                    }
                    continue;
                }
                let mut keep_truth = false;
                for &(obligation, created_at, cause, ref guard) in &sites {
                    if cause != bucket.cause {
                        continue;
                    }
                    let Some(guard) = guard else {
                        keep_truth = true;
                        break;
                    };
                    let impossible_goal = compose_goal(guard.clone(), Proposition::Falsehood);
                    if crate::discharge::decide_indexed(
                        &mut crate::discharge::DecisionContext {
                            context: machine.context,
                            graph: machine.graph,
                            tables: scratch,
                            knowledge: &mut knowledge,
                            id,
                            activity,
                            verified_goals: None,
                        },
                        crate::discharge::ObligationTarget {
                            obligation,
                            point: created_at,
                            goal: impossible_goal,
                            unreached: &beyond,
                        },
                        &call_witnesses,
                        None,
                    )
                    .is_err()
                    {
                        keep_truth = true;
                        break;
                    }
                }
                if keep_truth {
                    alternatives.push((bucket.cause, CrashRouteGuard::Truth));
                } else if incoming.called {
                    alternatives.push((
                        bucket.cause,
                        CrashRouteGuard::Predicate(CrashPredicateTerm::new(Proposition::Falsehood)),
                    ));
                }
            }
            let candidate_routes = terminal_codec::contract_forms::routes(alternatives);
            if candidate_routes == lowered.contract.crash_routes {
                return Ok(None);
            }
            let mut proposed = lowered.contract.clone();
            proposed.crash_routes = candidate_routes.clone();
            if crate::formation::contract(module, id, &proposed, activity).is_err() {
                return Ok(None);
            }
            Ok(Some(candidate_routes))
        },
    )?;
    Ok(narrowed)
}

pub(crate) fn publish_routes(
    elaboration: &mut terminal_check_tables::program::Elaboration,
    id: MachineId,
    routes: Vec<CrashRouteBucket>,
    incoming: &IncomingCalls,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    use terminal_psi::OperationKind;

    let lowered = crate::terminal_machine(&elaboration.module.machines, id, id)?;
    let mut proposed = lowered.contract.clone();
    proposed.crash_routes = routes.clone();
    crate::formation::contract(&elaboration.module, id, &proposed, activity)?;

    // Recompute every caller's substituted crash continuations before mutating
    // the module so any un-substitutable call leaves the module untouched.
    let mut updates = Vec::with_capacity(incoming.sites.len());
    for site in &incoming.sites {
        let caller = &elaboration.module.machines[site.machine];
        let caller_tables = elaboration
            .tables
            .machines
            .get(caller.id)
            .expect("indexed caller");
        let block = &caller.blocks[site.block];
        let call = match site.operation {
            Some(position) => block.operations[position].module_invocation(),
            None => block.terminator.module_invocation(),
        }
        .expect("crash elimination preserves call sites");
        let places = terminal_codec::contract_forms::call_storage(
            &elaboration.module.types.structural_types,
            |place| caller.structural_place_type(place),
            |value| caller_tables.values.get(value).map(|row| row.scalar_type),
            call.structural_arguments,
        );
        let Ok(substituted) =
            terminal_codec::contract_forms::substituted_routes(&routes, call.arguments, &places)
        else {
            return Ok(());
        };
        updates.push(substituted);
    }

    let position = usize::try_from(id.get() - 1).map_err(|_| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Machine,
            "undeclared crash machine identity is out of range",
        )
    })?;
    let target_machine = elaboration
        .module
        .machines
        .get_mut(position)
        .filter(|machine| machine.id == id)
        .ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Machine,
                "undeclared crash machine is absent from the module",
            )
        })?;
    target_machine.contract.crash_routes = routes;

    for (site, routes) in incoming.sites.iter().zip(updates) {
        let block = &mut elaboration.module.machines[site.machine].blocks[site.block];
        let continuations = match site.operation {
            Some(position) => match &mut block.operations[position].kind {
                OperationKind::Call {
                    crash_continuations,
                    ..
                }
                | OperationKind::CallUnit {
                    crash_continuations,
                    ..
                }
                | OperationKind::CallStructuralScalar {
                    crash_continuations,
                    ..
                }
                | OperationKind::CallStructural {
                    crash_continuations,
                    ..
                }
                | OperationKind::CallStructuralWithScalarArguments {
                    crash_continuations,
                    ..
                } => crash_continuations,
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. }
                | OperationKind::AtomicFence { .. } => unreachable!("indexed direct call"),
            },
            None => match &mut block.terminator {
                Terminator::InvokeNoNormal {
                    crash_continuations,
                    ..
                } => crash_continuations,
                Terminator::EliminateEmpty { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => unreachable!("indexed no-normal call"),
            },
        };
        *continuations = routes.into();
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn route_and_coverage_short_circuit_unconditional_buckets() {
        let routes = vec![
            CrashRouteBucket {
                cause: CrashCause::Trap,
                alternatives: vec![CrashRouteGuard::Truth],
            },
            CrashRouteBucket {
                cause: CrashCause::Abort,
                alternatives: Vec::new(),
            },
        ];
        assert_eq!(route(&routes, CrashCause::Trap), Some(Proposition::Truth));
        assert_eq!(coverage(&routes, CrashCause::Trap), Proposition::Truth);
        assert_eq!(
            route(&routes, CrashCause::Abort),
            Some(Proposition::Falsehood)
        );
        assert_eq!(coverage(&[], CrashCause::Abort), Proposition::Falsehood);
        assert_eq!(route(&[], CrashCause::Abort), None);

        assert_eq!(
            compose_goal(Guard::Unless(Proposition::Falsehood), Proposition::Truth),
            Proposition::Truth
        );
        assert_eq!(
            compose_goal(Guard::Route(Proposition::Falsehood), Proposition::Falsehood),
            Proposition::Truth
        );
    }
}
