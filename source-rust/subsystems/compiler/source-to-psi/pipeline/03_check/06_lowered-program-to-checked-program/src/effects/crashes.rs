/*
The goal of a crash site's `CrashCoverage` obligation.

`wiki/spec/terminal-psi/calls_and_outcomes.md`, "Crash": "The verifier proves
every site guard from independent entry/CFG facts and checks same-cause
coverage: the published route is `Truth`, or the guard set contains a
canonical predicate from that route." `wiki/spec/language/effects.md`: "For
each derived site guard `D`, the same-cause published guards `C_i` must
satisfy `D implies OR_i(C_i)`."

So the goal is the site guard's clauses together with the disjunction of the
machine's published alternatives for that cause, proved from the knowledge
available before the site, which includes the guard's own path decisions.
Proving the disjunction from everything known at the site proves the
implication from the guard. A machine that publishes no route for the cause
owes `Falsehood`: the site must be shown unreachable, which this prover does
not do, so such a site is unproved.

At a call site (an `InvokeNoNormal` terminator, or a `Call` or `CallUnit`
operation whose callee may return and crash) the guard is the callee's
published route for the cause, restated over the call's actuals with the
binding its `requires` clauses use (`at_call_actuals`), so a guard over a
formal's field or element reads that storage of the actual when the call is
made ("borrowed observations still use their appropriate storage
revisions", fact_validity.md). The call
crashes with that cause only when one of its alternatives holds ("Entry-only
call-ceiling coverage proves the same-cause union of published
alternatives", fact_validity.md). Unlike a `Crash` terminator's guard it is
not a path decision, so it is not among the facts before the call, and the
goal is the implication from that route to the caller's coverage. When the
caller's own requirement contradicts the route (`requires d != 0` against a
callee route `d == 0`), the implication holds however little the caller
publishes, `crashes none` included: the call never crashes with that cause.
An unconditional callee route is `Truth`, and the goal is the coverage
itself.

The coverage is the machine's own published route, a clause over its
invocation entry, so it is restated over this machine's entry storage
(`Storage::at_entry`) in the form its `requires` premises take
(`entry_goal`): an element no operation reads keeps its form over the formal.
The call's route is a premise and keeps plain `substitute`, which refuses
what it cannot state: dropping one of its alternatives would assume the call
crashes less often than its callee publishes.

A Trapping operation (`TrappingInteger`) is its own `Trap` site
(`wiki/spec/language/numeric_values.md`, "Overflow policies"): it crashes
exactly where the Exact primitive it names is undefined. Its guard is that
negated condition, which Terminal semantics states. The goal is the
implication from the guard to the coverage, stated as "the primitive is
defined, or the coverage holds": a machine that publishes no `Trap` route
owes the definedness itself ("Path facts that disprove the predicate remove
the route", "Policy operators"), and an unconditional route owes nothing.
*/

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

#[allow(clippy::too_many_arguments)]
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
            coverage => Proposition::Disjunction(vec![completes, coverage]),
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
    /// A call's: the callee's route for the cause, with the call's actuals.
    Route(Proposition),
    /// A Trapping operation's: it crashes unless this holds.
    Unless(Proposition),
}

/// A callee's guard for `cause`: the disjunction of its published
/// alternatives, when it may crash with that cause at all.
fn route(routes: &[CrashRouteBucket], cause: CrashCause) -> Option<Proposition> {
    routes
        .iter()
        .any(|bucket| bucket.cause == cause)
        .then(|| coverage(routes, cause))
}

/// A trapping primitive supplies its definedness guard; other operations
/// use their exact invocation row and public crash contract.
#[allow(clippy::too_many_arguments)]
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
#[allow(clippy::too_many_arguments)]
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
        |clause, bindings| crate::substitute(clause, bindings),
    )
    .map(Guard::Route)
}

/// The guard of a block site: a `Crash` terminator's clauses, or a no-normal
/// call's callee route.
#[allow(clippy::too_many_arguments)]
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
        _ => Err(refusal(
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
    let published = routes.iter().find(|bucket| bucket.cause == cause);
    match published {
        None => Proposition::Falsehood,
        Some(bucket) => {
            let mut alternatives = Vec::with_capacity(bucket.alternatives.len());
            let mut unconditional = false;
            for alternative in &bucket.alternatives {
                match alternative {
                    CrashRouteGuard::Truth => unconditional = true,
                    CrashRouteGuard::Predicate(term) => {
                        alternatives.push(term.proposition().clone());
                    }
                }
            }
            if unconditional {
                Proposition::Truth
            } else {
                match alternatives.len() {
                    0 => Proposition::Falsehood,
                    1 => alternatives.remove(0),
                    _ => Proposition::Disjunction(alternatives),
                }
            }
        }
    }
}
