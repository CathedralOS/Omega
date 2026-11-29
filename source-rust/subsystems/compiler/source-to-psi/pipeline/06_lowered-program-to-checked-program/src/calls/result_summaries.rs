/*
A caller in the same package may rely on what a private helper's body returns,
not only on the `ensures` its author wrote. For example, a helper that widens
its `u16` input under `requires narrow >= 300 && narrow <= 500` and declares no
guarantee still returns a value between 300 and 500, and its caller may pass
that value to a machine that requires exactly that range.

state_contracts.md, "Local call summaries" (decision
`callee-result-body-summary`): "An exact checked call inside the same
fingerprinted verification unit may use the callee's written contract plus
checked body-derived result and state facts. A written `ensures` is a minimum
guarantee, not an instruction to forget stronger local facts." And: "Derive
and check a reusable summary against the body; each call substitutes its
evaluated actual arguments and establishes the entry conditions."

The summary is one more `ensures` clause of the helper, over its formals and
`result`: what every normal return establishes. Each return is described in
those names, as the comparisons known there that name `result` (`describe`,
the description a private helper's arrivals get in the other direction) and
the literal bounds the prover finds for the returned value. The clause keeps
each comparison every return's description holds and the widest of the
returns' bounds. It is added only after the prover and the kernel have
decided it on every normal return; it then owes one `NormalGuarantee` per
return and one `PublishedGuarantee` like an authored clause, and reaches
callers as ordinary `CalleeGuarantee` knowledge under the call's actuals.
Describing a return is inference, never evidence.

An equation that contains partial arithmetic also retains that arithmetic's
canonical formation conditions. A normal successor of a trapping operation
can establish them even when the entry does not. The complete proposal must
be proved at every normal return and formed before publication; the result
equation cannot supply its own missing condition. A part with a partial term
that has no canonical condition is not proposed at all.

Which machines get one is elaboration's decision (`Elaboration::local_results`):
private machines whose bodies the compilation reads, in the subject package or
in a dependency. Only a machine's own package can call it, so no other
verification unit can, and importing a package does not change which calls are
inside its unit. A public machine, a requirement, a selected implementation and
a Build selection keep their written contract. The private machines nested
in a selected implementation are summarized in its conformance witness, where
the implementation's calls to them are exact checked calls.

Helpers are summarized callees first, so a helper's summary can use those of
the helpers it calls. Nothing is assumed around a call cycle: a summary enters
a contract only once it is proved, so a machine never reads its own, and
"assuming a proposed summary around a cycle is not a proof" cannot happen.

Summaries run before input inference and once more after it
(`discharge`). A helper that omits `requires` is first summarized under
no input, and what it returns because of the input its callers establish is
a further clause the second run adds; a clause already in the contract is
not added again.

Limits. Only a scalar result is summarized: what it equals, what bounds it,
how it relates to a scalar formal, and what forms those comparisons. A
helper whose returns differ is summarized by what they share, never by one
alternative per return: a helper that returns its input inside `[20, 60]`
and 40 otherwise is known to return a value in `[20, 60]`, not `value` or
40. A caller's proof splits at most once over a disjunction, and an inferred
input condition described from one could not be proved again at its own
arrival (`pass/calls/private_arrival_guarded_helper_range_exit` was rejected
there when alternatives were kept). Storage a helper writes through a
borrowed formal gets no summary.
*/

use rayon::prelude::*;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, EdgeId, IntegerType, IntegerValue, MachineId, ObligationId,
    PlaceId, Proposition, ScalarTerm, ScalarType, StructuralCaseId, ValueId,
};
use terminal_check_tables::edges::Callee;
use terminal_check_tables::obligations::{ObligationKind, ObligationRow};
use terminal_check_tables::{Checked, Construct, ProgramPoint, RefusalReason};
use terminal_check_tables::{
    names::{ClauseText, Piece},
    program::{Elaboration, SourceOrigin, Unpositioned},
};
use terminal_psi::{ContractClause, TerminalMachine, TerminalMachineResult, Terminator};
use terminal_semantics::CanonicalScalarGoal;

use crate::{
    Bindings, Unbound, decide, entry_inputs, hypotheses, joins, prove, refusal,
    returned_for_result, terminal_machine,
};

/// Adds a proved result summary to the contract of each machine in
/// `Elaboration::local_results` that has one, callees first.
pub(crate) fn infer(
    scope: &mut crate::ReplayScope<'_>,
    unreached: &mut crate::Unreached,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    activity: &mut crate::ProofSearchActivity,
    only_changed: bool,
) -> Checked<()> {
    let elaboration = scope.source();
    if elaboration.local_results.is_empty() {
        return Ok(());
    }
    let mut machines = callees_first(elaboration)?;
    let called = directly_called_machines(elaboration)?;
    machines.retain(|&machine| called.contains(machine));
    if only_changed {
        let affected = affected_callers(scope, unreached)?;
        machines.retain(|&machine| affected.contains(machine));
    }
    let workers = worker_budget::current_workers();
    let mut remaining = machines.as_slice();
    let mut window = 1;
    let mut visited = arena::IdSet::new();
    let mut stale_callers = arena::IdSet::new();
    while !remaining.is_empty() {
        let analyses = terminal_semantics::ModuleAnalyses::new(&scope.source().module);
        // Unreached results and proof allowance can change without changing
        // the module. Rebuild its indices only after publishing a contract.
        let publication = loop {
            let Some((&first, rest)) = remaining.split_first() else {
                break None;
            };

            // A larger body can take longer than all of its predecessors put
            // together. Start it in a fresh batch so that a cheap helper which
            // publishes a summary cannot make us prepare that body twice.
            let values = |id| {
                scope
                    .source()
                    .tables
                    .machines
                    .get(id)
                    .expect("postorder visits machines with tables")
                    .values
                    .len()
            };
            let capacity = values(first)
                .checked_next_power_of_two()
                .unwrap_or(usize::MAX);
            let width = 1 + rest
                .iter()
                .take(window - 1)
                .take_while(|&&id| values(id) <= capacity)
                .count();
            let batch = &remaining[..width];
            // Every job in this batch sees the same module. A published contract
            // ends the batch before any later job can consume these indices.
            let evaluate = |&id: &MachineId| {
                let mut searched = activity.continuation();
                let mut beyond = false;
                let proposal = summarize(
                    scope,
                    &analyses,
                    id,
                    unreached,
                    inhabitation,
                    &mut beyond,
                    &mut searched,
                );
                (proposal, beyond, searched)
            };
            let mut proposals = if width == 1 {
                vec![evaluate(&first)]
            } else {
                batch.par_iter().map(evaluate).collect()
            };
            for (_, _, searched) in &mut proposals {
                activity.record_continuation_work(searched);
            }
            let mut consumed = 0;
            let mut publication = None;
            for (&id, (proposal, beyond, searched)) in batch.iter().zip(proposals) {
                consumed += 1;
                visited.insert(id);
                // A search can consume the allowance for later goals even when
                // it proposes no fact. Keep only the prefix checked under the
                // same contracts, unreached values and remaining proof budget.
                let spent = activity.finish_continuation(searched);
                let newly_unreached = beyond && unreached.mark_result(id);
                if let Some(proposal) = proposal? {
                    publication = Some((id, proposal));
                    break;
                }
                if newly_unreached || spent {
                    break;
                }
            }
            remaining = &remaining[consumed..];
            // Grow the read-only batch while inputs stay stable. After a
            // conflict, limit lookahead to the prefix that actually survived.
            window = if consumed == width {
                (window * 2).min(workers)
            } else {
                consumed
            };
            if publication.is_some() {
                break publication;
            }
        };
        if let Some((id, proposal)) = publication {
            scope.summarize(id, proposal.summary, &proposal.exits, activity)?;
            // Later callers see this guarantee on their first visit. Only an
            // already visited caller (including recursion) could have missed it.
            if !only_changed {
                for &caller in scope.callers_of(id) {
                    if visited.contains(caller) {
                        stale_callers.insert(caller);
                    }
                }
            }
        }
    }
    if !only_changed {
        scope.changed_contracts.union_with(&stale_callers);
    }
    Ok(())
}

/// Only a direct call inside this verification unit can consume a private
/// helper's inferred result summary. An uncalled helper (such as a loop member
/// reached only by internal jumps) has no consumer for a summary.
fn directly_called_machines(elaboration: &Elaboration) -> Checked<arena::IdSet<MachineId>> {
    let mut called = arena::IdSet::new();
    for (id, tables) in elaboration.tables.machines.iter() {
        for call in tables.invocations.values() {
            if let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
                call.callee
            {
                if elaboration.tables.machines.get(callee).is_none() {
                    return Err(foreign(id, "a call names a machine past the module"));
                }
                called.insert(callee);
            }
        }
    }
    Ok(called)
}

/// Inputs and results can strengthen a caller through any chain of direct
/// calls. Bodies outside that chain have exactly the premises seen on the
/// first pass. A selected call reads the callable type's written contract.
fn affected_callers(
    scope: &crate::ReplayScope<'_>,
    unreached: &crate::Unreached,
) -> Checked<arena::IdSet<MachineId>> {
    let machines = &scope.source().tables.machines;
    let mut callers = machines.map(|_, _| Vec::new());
    let mut affected = arena::IdSet::new();
    let mut pending = Vec::new();
    for (id, tables) in machines.iter() {
        if scope.changed_contracts.contains(id)
            || unreached.results.get(id) == Some(&true)
            || unreached
                .formals
                .get(id)
                .is_some_and(|formals| !formals.is_empty())
        {
            affected.insert(id);
            pending.push(id);
        }
        for call in tables.invocations.values() {
            if let Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) =
                call.callee
            {
                callers
                    .get_mut(callee)
                    .ok_or_else(|| foreign(id, "a call names a machine past the module"))?
                    .push(id);
            }
        }
    }
    while let Some(machine) = pending.pop() {
        for &caller in callers.get(machine).expect("affected machines have tables") {
            if affected.insert(caller) {
                pending.push(caller);
            }
        }
    }
    Ok(affected)
}

fn foreign(id: MachineId, detail: &str) -> terminal_check_tables::Refusal {
    refusal(
        RefusalReason::ForeignIdentity,
        id,
        Construct::Machine,
        detail,
    )
}

/// Keep the result proof only after final discharge has matched every receipt
/// to the actual normal return. The inference candidate itself proves nothing.
pub(crate) fn checked_results(
    inferred: Vec<(MachineId, u32, ContractClause)>,
    program: &Elaboration,
    discharge: &crate::Discharge,
) -> Checked<Vec<terminal_psi::InvocationPrivateResult>> {
    let mut rows = Vec::with_capacity(inferred.len());
    for (id, ordinal, clause) in inferred {
        let missing = || foreign(id, "an inferred result lost its checked return evidence");
        let machine = program.module.machine(id).ok_or_else(missing)?;
        let tables = program.tables.machines.get(id).ok_or_else(missing)?;
        let checked = &discharge.machines.get(id).ok_or_else(missing)?.verdicts;
        let published = clause.obligation;
        let stated = tables.obligations.get(published).ok_or_else(missing)?;
        if machine.ensures.get(ordinal as usize) != Some(&clause)
            || stated.kind != (ObligationKind::PublishedGuarantee { clause: ordinal })
            || stated.created_at != ProgramPoint::BlockEntry(machine.entry)
        {
            return Err(missing());
        }
        let Some(Ok(crate::Discharged::EveryExit(exits))) = checked.get(published) else {
            return Err(missing());
        };
        let mut proved = Vec::with_capacity(exits.len());
        for &receipt in exits {
            let row = tables.obligations.get(receipt).ok_or_else(missing)?;
            let ObligationKind::NormalGuarantee {
                exit,
                clause,
                published: owner,
            } = row.kind
            else {
                return Err(missing());
            };
            if owner != published
                || clause != ordinal
                || row.created_at != ProgramPoint::Edge(exit)
                || !matches!(
                    checked.get(receipt),
                    Some(Ok(crate::Discharged::Certificate(_)))
                )
            {
                return Err(missing());
            }
            proved.push((exit, receipt));
        }
        proved.sort_unstable_by_key(|row| row.0);
        if proved.is_empty() || proved.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(missing());
        }
        let mut returns = Vec::with_capacity(proved.len());
        for block in &machine.blocks {
            if let Terminator::Return { edge, value, .. } = block.terminator {
                let index = proved
                    .binary_search_by_key(&edge, |row| row.0)
                    .map_err(|_| missing())?;
                returns.push((edge, value, proved[index].1));
            }
        }
        if returns.len() != proved.len() {
            return Err(missing());
        }
        rows.push(terminal_psi::InvocationPrivateResult {
            machine: id,
            ordinal,
            clause,
            returns,
        });
    }
    Ok(rows)
}

/// The machines `id` calls directly, in invocation order.
fn callees(elaboration: &Elaboration, id: MachineId) -> Checked<Vec<MachineId>> {
    Ok(
        terminal_check_tables::row(&elaboration.tables.machines, id, id, Construct::Machine)?
            .invocations
            .values()
            .filter_map(|call| match call.callee {
                Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee)) => {
                    Some(callee)
                }
                Callee::Selected { .. }
                | Callee::Declared(semantic_vocabulary::TargetMachineCallable::Boundary(_)) => None,
            })
            .collect(),
    )
}

/// The summarized machines, each after every machine it calls that is not
/// still open when it is reached (depth-first postorder). A call cycle is
/// thereby cut at the member reached first.
fn callees_first(elaboration: &Elaboration) -> Checked<Vec<MachineId>> {
    let machines = &elaboration.tables.machines;
    let mut local = machines.map(|_, _| false);
    for id in &elaboration.local_results {
        *local
            .get_mut(*id)
            .ok_or_else(|| foreign(*id, "a summarized machine is past the module"))? = true;
    }
    let mut seen = machines.map(|_, _| false);
    let mut order = Vec::with_capacity(elaboration.local_results.len());
    for root in &elaboration.local_results {
        if seen.get(*root) != Some(&false) {
            continue;
        }
        *seen.get_mut(*root).expect("the root was read above") = true;
        let mut open = vec![(*root, callees(elaboration, *root)?)];
        while let Some((id, pending)) = open.last_mut() {
            let id = *id;
            match pending.pop() {
                Some(callee) => {
                    let reached = seen
                        .get_mut(callee)
                        .ok_or_else(|| foreign(id, "a call names a machine past the module"))?;
                    if !std::mem::replace(reached, true) {
                        open.push((callee, callees(elaboration, callee)?));
                    }
                }
                None => {
                    open.pop();
                    if local.get(id) == Some(&true) {
                        order.push(id);
                    }
                }
            }
        }
    }
    Ok(order)
}

/// A return's names on the caller's side of the contract: a scalar formal is
/// itself, and the returned value is `result`. Nothing else the body computed
/// has a name there.
struct Returned<'a> {
    lowered: &'a TerminalMachine,
    value: ValueId,
    result: &'a ScalarTerm,
}

impl Bindings for Returned<'_> {
    type Error = Unbound;
    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Unbound> {
        if self
            .lowered
            .parameters
            .iter()
            .any(|formal| formal.id == id && formal.scalar_type == scalar_type)
        {
            return Ok(ScalarTerm::value(id, scalar_type));
        }
        if id == self.value && self.result.scalar_type() == scalar_type {
            return Ok(self.result.clone());
        }
        Err(Unbound::Unproved(
            "a value of the body is neither a formal nor the returned value",
        ))
    }
    fn field(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        Err(Unbound::Unproved("storage has no name in a result summary"))
    }
    fn case(
        &mut self,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Unbound> {
        Err(Unbound::Unproved("a case has no name in a result summary"))
    }
}

/// The parts of one return's description a summary keeps: each comparison
/// that names `result`, and names it only as a whole operand. A return's
/// guarantee replaces `result` there and nowhere deeper
/// (`returned_for_result`), so a comparison that names it inside a term could
/// not be proved on any return. A part about the formals alone, and a
/// disjunction, are the return's path condition and stay behind (see the
/// limits above).
fn about_result(description: Proposition, result: ValueId) -> Vec<Proposition> {
    let whole = |term: &ScalarTerm| {
        matches!(term, ScalarTerm::Value { .. }) || !term.any_value_id(|value| value == result)
    };
    let parts = match description {
        Proposition::Conjunction(parts) => parts,
        other => vec![other],
    };
    parts
        .into_iter()
        .filter(|part| match part {
            Proposition::Equal(left, right)
            | Proposition::LessThan(left, right)
            | Proposition::LessOrEqual(left, right) => {
                whole(left) && whole(right) && part.any_value_id(|value| value == result)
            }
            _ => false,
        })
        .collect()
}

/// A return can choose among several exact scalar values even if no single
/// value is common to all exits. A literal, a formal or a target observation
/// names a whole value and adds no arithmetic formation condition.
fn result_choice(parts: &[Proposition], result: &ScalarTerm) -> Option<Proposition> {
    parts.iter().find_map(|part| {
        let Proposition::Equal(left, right) = part else {
            return None;
        };
        let value = if left == result {
            right
        } else if right == result {
            left
        } else {
            return None;
        };
        (value != result
            && matches!(
                value,
                ScalarTerm::Integer { .. }
                    | ScalarTerm::Value { .. }
                    | ScalarTerm::Application { .. }
            ))
        .then(|| part.clone())
    })
}

/// The bound every return seen so far satisfies, after one more return whose
/// own bound is `next`: the one further out in the direction `outward`
/// (`Less` for a lower bound). `Some(None)` before any return; `None` once a
/// return has no bound, or two bounds cannot be compared.
pub(crate) fn widest(
    so_far: Option<Option<IntegerValue>>,
    next: Option<IntegerValue>,
    integer: IntegerType,
    outward: std::cmp::Ordering,
) -> Option<Option<IntegerValue>> {
    let next = next?;
    Some(Some(match so_far? {
        None => next,
        Some(held) => match integer.compare(next, held)? {
            ordering if ordering == outward => next,
            _ => held,
        },
    }))
}

/// A normal return can establish the conditions that made its computation
/// complete. Keep those conditions beside each proposed part; an equation
/// alone cannot make its own partial terms safe. These remain a proposal
/// until every return proves the whole conjunction below.
///
/// A part whose partial term has no canonical formation condition is left
/// out, which only weakens the proposal: `result == (x & 32) as u8 as u64`
/// casts a mask, not a value or literal, and the cast's representability
/// is stated only over those (`CanonicalScalarGoal`). The returned value's
/// literal bounds still cross, and a caller that needs the equation itself
/// does not get it.
fn with_formation_conditions(parts: Vec<Proposition>) -> Vec<Proposition> {
    let mut formed = Vec::with_capacity(parts.len());
    for part in parts {
        let mut conditions = Vec::new();
        let mut unformed = false;
        part.visit_scalar_terms(|term| {
            match CanonicalScalarGoal::for_term(term)
                .and_then(|goal| goal.map(|goal| goal.kernel_proposition()).transpose())
            {
                Ok(Some(Proposition::Truth) | None) => {}
                Ok(Some(condition)) => conditions.push(condition),
                Err(_) => unformed = true,
            }
        });
        if !unformed {
            formed.extend(conditions);
            formed.push(part);
        }
    }
    formed
}

struct ResultProposal {
    summary: Proposition,
    exits: Vec<(EdgeId, ValueId)>,
}

fn summarize<'module>(
    scope: &'module crate::ReplayScope<'_>,
    analyses: &crate::InferenceAnalyses<'module>,
    id: MachineId,
    unreached: &crate::Unreached,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    result_beyond: &mut bool,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<Option<ResultProposal>> {
    let elaboration = scope.source();
    let module = &elaboration.module;
    let lowered = terminal_machine(&module.machines, id, id)?;
    let TerminalMachineResult::Scalar(declared) = &lowered.result else {
        return Ok(None);
    };
    // Callable values cross the result boundary with their contract type.
    // They have no mathematical equality to strengthen with a body summary.
    if matches!(declared.scalar_type, ScalarType::Callable(_)) {
        return Ok(None);
    }
    let result = ScalarTerm::value(declared.id, declared.scalar_type);
    let exits: Vec<(EdgeId, ValueId)> = lowered
        .blocks
        .iter()
        .filter_map(|block| match &block.terminator {
            Terminator::Return { edge, value, .. } => Some((*edge, *value)),
            _ => None,
        })
        .collect();
    if exits.is_empty() {
        return Ok(None);
    }
    // One machine's construction scratch, as private-input description
    // uses: the evidence tables stay without knowledge until discharge.
    let original =
        terminal_check_tables::row(&elaboration.tables.machines, id, id, Construct::Machine)?;
    let mut scratch = original.clone();
    let (prepared, beyond) = crate::with_prepared_machine(
        scope.formed(),
        Some(analyses),
        id,
        &mut scratch,
        inhabitation,
        crate::minted::ClaimRows::Deferred,
        |mut machine, scratch| machine.replay_joins(scratch, unreached, activity),
    )?;
    // The identities the summary's rows take once it is added: its published
    // row, then one guarantee per return.
    let first = scratch.obligations.len() as u64 + 1;
    let row_identity = |offset: usize| {
        ObligationId::new(first + offset as u64)
            .ok_or_else(|| foreign(id, "a summary obligation identity overflows"))
    };
    // What every return establishes: a comparison each return's description
    // holds, and the widest of the returns' literal bounds.
    let mut common: Option<Vec<Proposition>> = None;
    let mut choices = Some(Vec::new());
    let mut lowest = Some(None);
    let mut highest = Some(None);
    for (edge, value) in &exits {
        let point = ProgramPoint::Edge(*edge);
        let known =
            entry_inputs::known_at(&scratch, &prepared.graph, &prepared.context, id, point)?;
        let parts = about_result(
            entry_inputs::describe(
                &known,
                &prepared.context,
                &[(result.clone(), *value)],
                &mut Returned {
                    lowered,
                    value: *value,
                    result: &result,
                },
            ),
            declared.id,
        );
        // What the returned value is bounded by, where the prover can say:
        // a cast, a sum or a shift of bounded formals has no fact of its own
        // to project, only the bounds its definition gives it.
        if let ScalarType::Integer(integer) = declared.scalar_type {
            let Ok(known) = hypotheses(&prepared.graph, &scratch, id, row_identity(0)?, point)
            else {
                return Ok(None);
            };
            let mut prover = prove::Prover::new(
                &prepared.context,
                &known.assumptions,
                &known.axioms,
                &scratch.values,
                activity,
            );
            // A caller's goal on this result then depends on an operation
            // the integer rules do not reach, whatever is described of it.
            if prover.value_beyond_rules(*value, &beyond) {
                *result_beyond = true;
            }
            let (lower, upper) = prover.literal_bounds(*value);
            lowest = widest(lowest, lower, integer, std::cmp::Ordering::Less);
            highest = widest(highest, upper, integer, std::cmp::Ordering::Greater);
        }
        if let Some(values) = &mut choices {
            if let Some(value) = result_choice(&parts, &result) {
                values.push(value);
            } else {
                choices = None;
            }
        }
        common = Some(match common {
            None => parts,
            Some(mut common) => {
                common.retain(|part| parts.contains(part));
                common
            }
        });
    }
    let mut parts = common.unwrap_or_default();
    if let ScalarType::Integer(integer) = declared.scalar_type {
        let literal = |value| ScalarTerm::Integer {
            scalar_type: integer,
            value,
        };
        if let Some(Some(lower)) = lowest {
            parts.push(Proposition::LessOrEqual(literal(lower), result.clone()));
        }
        if let Some(Some(upper)) = highest {
            parts.push(Proposition::LessOrEqual(result.clone(), literal(upper)));
        }
    }
    if parts.is_empty()
        && let Some(values) = choices
    {
        parts.push(joins::connective(values, false));
    }
    let Ok(summary) = entry_inputs::canonical(joins::connective(parts, true), id) else {
        return Ok(None);
    };
    let parts = match summary {
        Proposition::Conjunction(parts) => parts,
        other => vec![other],
    };
    let summary = entry_inputs::canonical(
        joins::connective(with_formation_conditions(parts), true),
        id,
    )?;
    if matches!(summary, Proposition::Truth | Proposition::Falsehood)
        || lowered
            .contract
            .ensures
            .iter()
            .any(|clause| clause.proposition == summary)
    {
        return Ok(None);
    }
    // Derived, now checked: the clause is added only when every normal
    // return establishes it by a certificate the kernel accepts. A return
    // that does not leaves the machine with its written contract.
    for (index, (edge, value)) in exits.iter().enumerate() {
        let goal = returned_for_result(&summary, declared.id, *value);
        if decide(
            &prepared.context,
            &prepared.graph,
            &scratch,
            id,
            row_identity(index + 1)?,
            ProgramPoint::Edge(*edge),
            goal,
            &beyond,
            activity,
        )
        .is_err()
        {
            return Ok(None);
        }
    }
    Ok(Some(ResultProposal { summary, exits }))
}

pub(crate) fn publish(
    elaboration: &mut Elaboration,
    id: MachineId,
    summary: Proposition,
    exits: &[(EdgeId, ValueId)],
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let lowered = terminal_machine(&elaboration.module.machines, id, id)?;
    let entry = lowered.entry;
    let clause = crate::position(lowered.contract.ensures.len(), id)?;
    // Later callers consume this guarantee during the same inference pass.
    // Proving its truth does not excuse an unformed term in the guarantee.
    let mut proposed = lowered.contract.clone();
    proposed.ensures.push(ContractClause {
        obligation: ObligationId::new(1).expect("nonzero diagnostic identity"),
        proposition: summary.clone(),
    });
    crate::formation::contract(&elaboration.module, id, &proposed, activity)?;
    let tables = elaboration
        .tables
        .machines
        .get_mut(id)
        .ok_or_else(|| foreign(id, "a summarized machine has no tables"))?;
    let sources = elaboration
        .sources
        .get_mut(id)
        .ok_or_else(|| foreign(id, "a summarized machine has no source correspondence"))?;
    let mut returns = Vec::with_capacity(exits.len());
    for (edge, _) in exits {
        returns.push(*terminal_check_tables::row(
            &sources.edges,
            *edge,
            id,
            Construct::Edge(*edge),
        )?);
    }
    let mut mint = |kind, created_at, source: SourceOrigin| {
        let obligation = tables.obligations.push(ObligationRow { kind, created_at });
        if sources.obligations.push(source) == obligation {
            Ok(obligation)
        } else {
            Err(foreign(
                id,
                "a summary obligation and its source correspondence have different identities",
            ))
        }
    };
    let published = mint(
        ObligationKind::PublishedGuarantee { clause },
        ProgramPoint::BlockEntry(entry),
        SourceOrigin::Unpositioned(Unpositioned::MachineEntry),
    )?;
    for ((edge, _), source) in exits.iter().zip(returns) {
        mint(
            ObligationKind::NormalGuarantee {
                exit: *edge,
                clause,
                published,
            },
            ProgramPoint::Edge(*edge),
            source,
        )?;
    }
    usize::try_from(id.get() - 1)
        .ok()
        .and_then(|position| elaboration.module.machines.get_mut(position))
        .filter(|machine| machine.id == id)
        .ok_or_else(|| foreign(id, "a summarized machine is not at its position"))?
        .contract
        .ensures
        .push(ContractClause {
            obligation: published,
            proposition: summary,
        });
    // An inferred clause has no authored text; the position keeps every
    // authored clause's diagnostic aligned.
    if let Some(names) = elaboration.names.get_mut(id) {
        names
            .ensures
            .push(ClauseText::from(vec![Piece::Text(String::from(
                "inferred result summary",
            ))]));
    }
    Ok(())
}
