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
those names, using the comparisons known about those inputs and `result` (`describe`,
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

A normal return can establish comparisons between immutable scalar inputs,
including when the machine returns Unit. A scalar result can also establish
its value, bounds and relation to an input. A helper whose returns differ is summarized by what they share, never by one
alternative per return: a helper that returns its input inside `[20, 60]`
and 40 otherwise is known to return a value in `[20, 60]`, not `value` or
40. A caller's proof splits at most once over a disjunction, and an inferred
input condition described from one could not be proved again at its own
arrival (`pass/calls/private_arrival_guarded_helper_range_exit` was rejected
there when alternatives were kept). Storage a helper writes through an
exclusive-borrow (`@mutable` or `@write`) formal is summarized by the scalar
and field facts every normal return establishes on that formal.
*/

use semantic_vocabulary::{
    CanonicalStructuralPathSegment, EdgeId, IntegerType, IntegerValue, MachineId, ObligationId,
    PlaceId, Proposition, ScalarTerm, ScalarType, StructuralCaseId, ValueId,
};
use terminal_check_tables::edges::{Callee, Destination};
use terminal_check_tables::obligations::{ObligationKind, ObligationRow};
use terminal_check_tables::{Checked, Construct, ProgramPoint, RefusalReason};
use terminal_check_tables::{
    names::{ClauseText, Piece},
    program::{Elaboration, SourceOrigin, Unpositioned},
};
use terminal_psi::{ContractClause, InvocationReturnValue, TerminalMachine, TerminalMachineResult};
use terminal_semantics::CanonicalScalarGoal;

use crate::{
    Bindings, Unbound, entry_inputs, joins, prove, refusal, returned_for_result, terminal_machine,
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
    // Only direct callers can use a summary, and at least one normal
    // exit must establish a fact about the result, an immutable input, or
    // storage written through an exclusive-borrow formal.
    machines.retain(|&machine| {
        !scope.callers_of(machine).is_empty()
            && scope
                .source()
                .module
                .machine(machine)
                .is_some_and(|lowered| {
                    let has_writable_borrowed_formal =
                        lowered.structural_parameters.iter().any(|formal| {
                            matches!(
                                formal.access,
                                terminal_psi::exclusive_borrow_pair_pattern!()
                            )
                        });
                    let eligible =
                        matches!(
                            &lowered.result,
                            TerminalMachineResult::Scalar(declared)
                                if !matches!(declared.scalar_type, ScalarType::Callable(_))
                        ) || matches!(&lowered.result, TerminalMachineResult::Structural(_))
                            || !lowered.parameters.is_empty()
                            || has_writable_borrowed_formal;
                    eligible
                        && lowered
                            .blocks
                            .iter()
                            .any(|block| InvocationReturnValue::at(&block.terminator).is_some())
                })
    });
    let mut dirty = arena::IdSet::new();
    if only_changed {
        let (affected, seeds) = affected_callers_and_seeds(scope, unreached);
        dirty = seeds;
        machines.retain(|&machine| affected.contains(machine));
    }
    let mut indirect = arena::IdSet::new();
    for (id, tables) in scope.source().tables.machines.iter() {
        if tables
            .invocations
            .values()
            .any(|call| matches!(call.callee, Callee::Selected { .. }))
        {
            mark_callers(scope, id, &mut indirect);
        }
    }
    let mut visited = arena::IdSet::new();
    let mut stale_callers = arena::IdSet::new();
    let parallel = worker_budget::current_workers() > 1 && activity.has_constant_search_budget();
    if parallel {
        use rayon::prelude::*;
        let mut pending = machines;
        while !pending.is_empty() {
            // Collect a maximal independent wave: no machine in `wave` has a
            // callee in `wave` or an earlier unscheduled callee in `next`.
            // At most one `indirect` machine may start a wave (so it sees all
            // earlier summaries); non-`indirect` unblocked machines after it
            // are independent of it and can share the same wave.
            let mut wave = Vec::new();
            let mut next = Vec::new();
            let mut blocked = arena::IdSet::new();
            let mut wave_has_indirect = false;
            for id in pending {
                let is_indirect = indirect.contains(id);
                if !blocked.contains(id)
                    && (!is_indirect || (wave.is_empty() && !wave_has_indirect))
                {
                    wave.push(id);
                    mark_callers(scope, id, &mut blocked);
                    if is_indirect {
                        wave_has_indirect = true;
                    }
                } else {
                    next.push(id);
                    mark_callers(scope, id, &mut blocked);
                }
            }
            pending = next;
            if only_changed {
                wave.retain(|&id| dirty.contains(id));
                if wave.is_empty() {
                    continue;
                }
            }
            for &id in &wave {
                visited.insert(id);
            }
            let (reusable, invalidated) = scope.take_reusable_analyses();
            let analyses = crate::ReplayScope::build_analyses(
                &scope.source().module,
                &scope.source().nominal_calls,
                reusable,
                &invalidated,
            );
            let evaluated: Vec<_> = if wave.len() >= 2 && activity.has_constant_search_budget() {
                let scope_ref: &crate::ReplayScope<'_> = scope;
                let unreached_ref: &crate::Unreached = unreached;
                let tables = &scope_ref.source().tables.machines;
                // Schedule larger machines first (LPT) so dominant bodies start
                // immediately on workers, then restore wave order before
                // recording continuations and publishing proposals.
                let mut jobs: Vec<(usize, MachineId)> = wave.into_iter().enumerate().collect();
                jobs.sort_unstable_by(|&(a_ord, a_id), &(b_ord, b_id)| {
                    let a_len = tables.get(a_id).map_or(0, |t| t.obligations.len());
                    let b_len = tables.get(b_id).map_or(0, |t| t.obligations.len());
                    (b_len, a_ord).cmp(&(a_len, b_ord))
                });
                let mut done: Vec<_> = jobs
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|(ord, id)| {
                        let mut beyond = false;
                        let mut witnesses = Vec::new();
                        let mut local_activity = activity.continuation();
                        let proposal = summarize(
                            scope_ref,
                            &analyses,
                            id,
                            unreached_ref,
                            inhabitation,
                            &mut beyond,
                            &mut witnesses,
                            &mut local_activity,
                        );
                        (ord, id, beyond, witnesses, proposal, local_activity)
                    })
                    .collect();
                done.sort_unstable_by_key(|(ord, ..)| *ord);
                done.into_iter()
                    .map(|(_, id, beyond, witnesses, proposal, local_activity)| {
                        (id, beyond, witnesses, proposal, local_activity)
                    })
                    .collect()
            } else {
                wave.into_iter()
                    .map(|id| {
                        let mut beyond = false;
                        let mut witnesses = Vec::new();
                        let mut local_activity = activity.continuation();
                        let proposal = summarize(
                            scope,
                            &analyses,
                            id,
                            unreached,
                            inhabitation,
                            &mut beyond,
                            &mut witnesses,
                            &mut local_activity,
                        );
                        (id, beyond, witnesses, proposal, local_activity)
                    })
                    .collect()
            };
            if let Ok(analyses) = analyses {
                scope.put_reusable_analyses(analyses.into_reusable());
            }
            let mut publications = Vec::new();
            let mut evaluated = evaluated;
            for (_, _, _, _, local_activity) in &mut evaluated {
                activity.record_continuation_work(local_activity);
            }
            for (id, beyond, witnesses, proposals, local_activity) in evaluated {
                activity.finish_continuation(local_activity);
                let proposals = proposals?;
                let unreached_changed = unreached.set_result(id, beyond);
                unreached.set_witnesses(id, witnesses);
                if !proposals.is_empty() || unreached_changed {
                    if only_changed {
                        for &caller in scope.callers_of(id) {
                            dirty.insert(caller);
                        }
                    } else {
                        for &caller in scope.callers_of(id) {
                            if visited.contains(caller) {
                                stale_callers.insert(caller);
                            }
                        }
                    }
                }
                if !proposals.is_empty() {
                    publications.extend(proposals);
                }
            }
            scope.summarize_batch(publications)?;
        }
    } else {
        let mut remaining = machines.into_iter().peekable();
        while let Some(&first) = remaining.peek() {
            if only_changed && !dirty.contains(first) {
                remaining.next();
                continue;
            }
            // A descriptor row includes the scalar postconditions of its callees.
            // One immutable revision serves the whole wave, until the next machine
            // can observe a proposed contract via a direct or indirect call.
            let (reusable, invalidated) = scope.take_reusable_analyses();
            let analyses = crate::ReplayScope::build_analyses(
                &scope.source().module,
                &scope.source().nominal_calls,
                reusable,
                &invalidated,
            );
            let mut dependent = arena::IdSet::new();
            let mut publications = Vec::new();
            while let Some(&id) = remaining.peek() {
                if only_changed && !dirty.contains(id) {
                    remaining.next();
                    continue;
                }
                if !publications.is_empty() && (dependent.contains(id) || indirect.contains(id)) {
                    break;
                }
                remaining.next();
                visited.insert(id);
                let mut beyond = false;
                let mut witnesses = Vec::new();
                // Proof searches share an exhaustion allowance. Advance it in the
                // original postorder, including formation, before the next search.
                let proposals = summarize(
                    scope,
                    &analyses,
                    id,
                    unreached,
                    inhabitation,
                    &mut beyond,
                    &mut witnesses,
                    activity,
                )?;
                let unreached_changed = unreached.set_result(id, beyond);
                unreached.set_witnesses(id, witnesses);
                if !proposals.is_empty() || unreached_changed {
                    if only_changed {
                        for &caller in scope.callers_of(id) {
                            dirty.insert(caller);
                        }
                    } else {
                        for &caller in scope.callers_of(id) {
                            if visited.contains(caller) {
                                stale_callers.insert(caller);
                            }
                        }
                    }
                }
                if !proposals.is_empty() {
                    mark_callers(scope, id, &mut dependent);
                    publications.extend(proposals);
                }
            }
            if let Ok(analyses) = analyses {
                scope.put_reusable_analyses(analyses.into_reusable());
            }
            scope.summarize_batch(publications)?;
        }
    }
    if !only_changed {
        scope.changed_contracts.union_with(&stale_callers);
    }
    Ok(())
}

/// Include transitive callers because storage replay also follows their callees.
fn mark_callers(
    scope: &crate::ReplayScope<'_>,
    root: MachineId,
    marked: &mut arena::IdSet<MachineId>,
) {
    let mut pending = vec![root];
    while let Some(id) = pending.pop() {
        if marked.insert(id) {
            pending.extend_from_slice(scope.callers_of(id));
        }
    }
}
/// Inputs and results can strengthen a caller through any chain of direct
/// calls. Bodies outside that chain have exactly the premises seen on the
/// first pass. A selected call reads the callable type's written contract.
/// Returns `(transitive_cone, direct_seeds)` so pass 2 only evaluates a caller
/// once one of its callees actually publishes a new summary or changes its
/// unreached result status.
fn affected_callers_and_seeds(
    scope: &crate::ReplayScope<'_>,
    unreached: &crate::Unreached,
) -> (arena::IdSet<MachineId>, arena::IdSet<MachineId>) {
    let machines = &scope.source().tables.machines;
    let mut seeds = arena::IdSet::new();
    let mut affected = arena::IdSet::new();
    let mut pending = Vec::new();
    for (id, _) in machines.iter() {
        if scope.changed_contracts.contains(id)
            || unreached.results.get(id) == Some(&true)
            || unreached
                .formals
                .get(id)
                .is_some_and(|formals| !formals.is_empty())
        {
            seeds.insert(id);
            affected.insert(id);
            pending.push(id);
        }
    }
    while let Some(machine) = pending.pop() {
        for &caller in scope.callers_of(machine) {
            if affected.insert(caller) {
                pending.push(caller);
            }
        }
    }
    (affected, seeds)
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
            if let Some((edge, value)) = InvocationReturnValue::at(&block.terminator) {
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
pub(crate) fn callees_first(elaboration: &Elaboration) -> Checked<Vec<MachineId>> {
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
/// itself, the returned value is `result`, and a value the body read from a
/// structural input is the observation of that input a `requires` clause
/// already states, such as `row.cells[idx]`. Nothing else the body computed
/// has a name there.
struct Returned<'a, 'known> {
    lowered: &'a TerminalMachine,
    returned: Option<(ValueId, &'a ScalarTerm)>,
    /// What each input observation of the `requires` clauses holds at this
    /// return (`input_observations`).
    observed: &'a [(ScalarTerm, ScalarTerm)],
    known: &'a crate::known::Known<'known>,
    context: &'a semantic_vocabulary::PropositionContext,
    denotation: crate::known::TransportInputs,
}

impl<'a, 'known> Returned<'a, 'known> {
    /// The names of a return that states nothing of `result` or of storage.
    fn formals(
        lowered: &'a TerminalMachine,
        known: &'a crate::known::Known<'known>,
        context: &'a semantic_vocabulary::PropositionContext,
    ) -> Self {
        Self {
            lowered,
            returned: None,
            observed: &[],
            known,
            context,
            denotation: crate::known::TransportInputs::new(known.equations.len()),
        }
    }
}

/// The observations of structural inputs that a summary may name, each with
/// the term a guarantee would read for it at the return over `edge`: those
/// the machine's `requires` clauses state, and each scalar field of a record
/// input the machine cannot change, such as `frame.tag` of a validity test
/// `valid(frame: Frame) -> bool { frame.tag == 165u8 }`. A summary may relate
/// `result` to these and to nothing else in storage: the caller binds an
/// input's fields at the call exactly as it does for a written `ensures`.
fn input_observations(
    lowered: &TerminalMachine,
    types: &[terminal_psi::StructuralTypeDeclaration],
    returned: &mut dyn Bindings<Error = Unbound>,
) -> Vec<(ScalarTerm, ScalarTerm)> {
    let mut terms = Vec::new();
    for formal in &lowered.structural_parameters {
        if matches!(
            formal.access,
            terminal_psi::StructuralAccess::Owned | terminal_psi::StructuralAccess::SharedBorrow
        ) {
            immutable_field_terms(types, formal.place, formal.structural_type, &mut terms);
        }
    }
    for clause in &lowered.contract.requires {
        clause.visit_scalar_terms(|term| {
            if matches!(
                term,
                ScalarTerm::IntegerField { .. }
                    | ScalarTerm::BooleanField { .. }
                    | ScalarTerm::StructuralRead { .. }
            ) && !terms.contains(term)
            {
                terms.push(term.clone());
            }
        });
    }
    terms
        .into_iter()
        .filter_map(|term| match crate::bound(&term, &mut *returned) {
            // A cell selected by another input, such as `c.row.cells[c.idx]`,
            // is held at the return as the read of that cell over the input
            // as it arrived, not as one value of the body.
            Ok(held @ (ScalarTerm::Value { .. } | ScalarTerm::StructuralRead { .. }))
                if held.scalar_type() == term.scalar_type() =>
            {
                Some((held, term))
            }
            _ => None,
        })
        .collect()
}

/// The integer and Boolean fields of a record input, through nested records
/// up to a small depth, as the terms a contract names them by.
fn immutable_field_terms(
    types: &[terminal_psi::StructuralTypeDeclaration],
    root: PlaceId,
    structural_type: semantic_vocabulary::StructuralTypeId,
    terms: &mut Vec<ScalarTerm>,
) {
    const MAXIMUM_DEPTH: usize = 4;
    let mut pending = vec![(structural_type, Vec::new())];
    while let Some((structural_type, path)) = pending.pop() {
        let Some(terminal_psi::StructuralTypeShape::Record { fields, .. }) =
            terminal_psi::find_structural_type(types, structural_type)
                .map(|declaration| &declaration.shape)
        else {
            continue;
        };
        for field in fields {
            if field.relevance.is_erased() {
                continue;
            }
            let mut field_path: Vec<CanonicalStructuralPathSegment> = path.clone();
            field_path.push(CanonicalStructuralPathSegment::Field(field.id));
            let term = match field.field_type {
                terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(scalar_type)) => {
                    ScalarTerm::IntegerField {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root,
                        path: field_path,
                        scalar_type,
                    }
                }
                terminal_psi::StructuralFieldType::Scalar(ScalarType::Boolean) => {
                    ScalarTerm::boolean_field_path(root, field_path)
                }
                terminal_psi::StructuralFieldType::Structural(nested)
                    if path.len() < MAXIMUM_DEPTH =>
                {
                    pending.push((nested, field_path));
                    continue;
                }
                _ => continue,
            };
            if !terms.contains(&term) {
                terms.push(term);
            }
        }
    }
}

impl Bindings for Returned<'_, '_> {
    type Error = Unbound;
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Unbound> {
        match source {
            ScalarTerm::IeeeFloatLiteral(_) => Ok(()),
            ScalarTerm::Value { id, scalar_type }
                if matches!(scalar_type, ScalarType::IeeeFloat(_))
                    && (self
                        .lowered
                        .parameters
                        .iter()
                        .any(|formal| formal.id == *id && formal.scalar_type == *scalar_type)
                        || self.returned.is_some_and(|(_, result)| result == source)) =>
            {
                Ok(())
            }
            _ => Err(Unbound::Unproved(
                "float meaning source is neither a formal, result, nor literal",
            )),
        }
    }
    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Unbound> {
        if self
            .lowered
            .parameters
            .iter()
            .any(|formal| formal.id == id && formal.scalar_type == scalar_type)
        {
            return Ok(ScalarTerm::value(id, scalar_type));
        }
        if let Some((value, result)) = self.returned
            && id == value
            && result.scalar_type() == scalar_type
        {
            return Ok(result.clone());
        }
        let read = ScalarTerm::value(id, scalar_type);
        for (held, name) in self.observed {
            if name.scalar_type() == scalar_type
                && self.known.same_denotation(
                    self.context,
                    held.clone(),
                    read.clone(),
                    &mut self.denotation,
                )
            {
                return Ok(name.clone());
            }
        }
        Err(Unbound::Unproved(
            "a value of the body is neither a formal, the returned value nor a required input observation",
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
    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        // The read of a cell a `requires` clause selects by another input,
        // such as `c.row.cells[c.idx]`, is that observation.
        let read = ScalarTerm::StructuralRead {
            root,
            path: path.to_vec(),
            scalar_type,
        };
        if let Some((_, name)) = self
            .observed
            .iter()
            .find(|(held, name)| *held == read || *name == read)
        {
            return Ok(name.clone());
        }
        let is_borrowed_readable_formal = path.last()
            == Some(&semantic_vocabulary::ScalarReadProjection::Alignment)
            && self.lowered.structural_parameters.iter().any(|formal| {
                formal.place == root
                    && formal.access != terminal_psi::StructuralAccess::Owned
                    && formal.access != terminal_psi::StructuralAccess::WriteOnlyBorrow
            });
        if !is_borrowed_readable_formal {
            return Err(Unbound::Unproved("storage has no name in a result summary"));
        }
        let mut bound_path = Vec::with_capacity(path.len());
        for step in path {
            match step {
                semantic_vocabulary::ScalarReadProjection::Index(term) => {
                    bound_path.push(semantic_vocabulary::ScalarReadProjection::Index(Box::new(
                        crate::bound(term, self)?,
                    )));
                }
                other => bound_path.push(other.clone()),
            }
        }
        Ok(ScalarTerm::StructuralRead {
            root,
            path: bound_path,
            scalar_type,
        })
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

fn is_ieee_float_guard(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::ScalarIeeeFloatComparison { .. } => true,
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            **conclusion == Proposition::Falsehood
                && matches!(**premise, Proposition::ScalarIeeeFloatComparison { .. })
        }
        _ => false,
    }
}

fn is_float_meaning_branch(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::DeclarationIdentity(clause) => clause.is_float_meaning(),
        Proposition::Conjunction(parts) => {
            let mut has_meaning = false;
            for part in parts {
                match part {
                    Proposition::DeclarationIdentity(clause) if clause.is_float_meaning() => {
                        has_meaning = true;
                    }
                    other if is_ieee_float_guard(other) => {}
                    _ => return false,
                }
            }
            has_meaning
        }
        _ => false,
    }
}

fn is_float_meaning_summary(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::DeclarationIdentity(clause) => {
            clause.is_float_meaning() && proposition.any_value_id(|_| true)
        }
        Proposition::Disjunction(branches) => {
            !branches.is_empty()
                && branches.iter().all(is_float_meaning_branch)
                && proposition.any_value_id(|_| true)
        }
        _ => false,
    }
}

/// Keep comparisons of immutable formals, comparisons of the scalar result as
/// a whole operand, and float-meaning identities (including piecewise float
/// branches guarded by IEEE comparisons). Bindings have already excluded local
/// values.
fn normal_facts(mut description: Proposition, result: Option<ValueId>) -> Vec<Proposition> {
    let whole = |term: &ScalarTerm| {
        matches!(term, ScalarTerm::Value { .. })
            || !term.any_value_id(|value| Some(value) == result)
    };
    let whole_math = |term: &semantic_vocabulary::IntegerMathTerm| {
        matches!(term, semantic_vocabulary::IntegerMathTerm::MathValue { .. })
            || !Proposition::IntegerMathEqual(term.clone(), term.clone())
                .any_value_id(|value| Some(value) == result)
    };
    let parts = match &mut description {
        Proposition::Conjunction(parts) => std::mem::take(parts),
        _ => vec![description],
    };
    parts
        .into_iter()
        .filter(|part| match part {
            Proposition::Equal(left, right)
            | Proposition::LessThan(left, right)
            | Proposition::LessOrEqual(left, right) => {
                whole(left) && whole(right) && part.any_value_id(|_| true)
            }
            Proposition::IntegerMathEqual(left, right) => {
                whole_math(left) && whole_math(right) && part.any_value_id(|_| true)
            }
            other if is_float_meaning_summary(other) => true,
            _ => false,
        })
        .collect()
}

/// Compose live local `FloatMeaning` equations at a normal return edge back to
/// formal parameters and float/integer literals, stating `Identity(meaning(result), expr)`.
/// Every proposed equation is independently certified on every normal exit below.
fn float_meaning_return_identity(
    lowered: &TerminalMachine,
    known: &crate::known::Known<'_>,
    context: &semantic_vocabulary::PropositionContext,
    returned_value: ValueId,
    result_term: &ScalarTerm,
) -> Option<Proposition> {
    use semantic_vocabulary::{
        ClauseIdentity, FloatMeaningClauseOperand, FloatMeaningClauseValue, FloatMeaningSlot,
    };
    use std::collections::BTreeMap;

    const MAX_ROWS: usize = 64;
    let ScalarType::IeeeFloat(_) = result_term.scalar_type() else {
        return None;
    };
    let is_formal = |id: ValueId, scalar_type: ScalarType| {
        lowered
            .parameters
            .iter()
            .any(|formal| formal.id == id && formal.scalar_type == scalar_type)
    };
    let projection_row = |source: ScalarTerm| -> Option<FloatMeaningClauseValue> {
        let format = source.scalar_type().as_ieee_float()?;
        let roundtrip = ClauseIdentity::float_conversion_roundtrip(source, format).ok()?;
        roundtrip.float_meaning_row(0).cloned()
    };

    let mut defs: Vec<(ValueId, (&ClauseIdentity, u32))> = Vec::new();
    for fact in known.facts.iter().filter(|fact| fact.axiom.is_none()) {
        let Proposition::DeclarationIdentity(clause) = fact.proposition() else {
            continue;
        };
        if !clause.is_float_meaning() {
            continue;
        }
        for (side, other) in [(clause.left, clause.right), (clause.right, clause.left)] {
            if let Some(FloatMeaningClauseValue::Projection {
                source: ScalarTerm::Value { id, scalar_type },
                ..
            }) = clause.float_meaning_row(side)
                && !is_formal(*id, *scalar_type)
                && !defs.iter().any(|(existing, _)| existing == id)
            {
                defs.push((*id, (clause, other)));
            }
        }
    }

    struct Builder<'a> {
        lowered: &'a TerminalMachine,
        known: &'a crate::known::Known<'a>,
        context: &'a semantic_vocabulary::PropositionContext,
        defs: Vec<(ValueId, (&'a ClauseIdentity, u32))>,
        transport: crate::known::TransportInputs,
        values: Vec<FloatMeaningClauseValue>,
        interned: BTreeMap<FloatMeaningClauseValue, FloatMeaningSlot>,
        visiting: Vec<ValueId>,
    }

    impl Builder<'_> {
        fn is_formal(&self, id: ValueId, scalar_type: ScalarType) -> bool {
            self.lowered
                .parameters
                .iter()
                .any(|formal| formal.id == id && formal.scalar_type == scalar_type)
        }

        fn intern(&mut self, value: FloatMeaningClauseValue) -> Option<FloatMeaningSlot> {
            if let Some(&slot) = self.interned.get(&value) {
                return Some(slot);
            }
            if self.values.len() >= MAX_ROWS {
                return None;
            }
            let slot = FloatMeaningSlot(u32::try_from(self.values.len()).ok()?);
            self.values.push(value.clone());
            self.interned.insert(value, slot);
            Some(slot)
        }

        fn intern_projection(&mut self, source: ScalarTerm) -> Option<FloatMeaningSlot> {
            let format = source.scalar_type().as_ieee_float()?;
            let roundtrip = ClauseIdentity::float_conversion_roundtrip(source, format).ok()?;
            let row = roundtrip.float_meaning_row(0)?.clone();
            self.intern(row)
        }

        fn expand_scalar(&mut self, source: &ScalarTerm) -> Option<FloatMeaningSlot> {
            match source {
                ScalarTerm::IeeeFloatLiteral(_) => self.intern_projection(source.clone()),
                ScalarTerm::Value { id, scalar_type } => {
                    if self.is_formal(*id, *scalar_type) {
                        return self.intern_projection(source.clone());
                    }
                    if self.visiting.contains(id) {
                        return None;
                    }
                    if let Some(&(_, (clause, target))) =
                        self.defs.iter().find(|(existing, _)| existing == id)
                    {
                        self.visiting.push(*id);
                        let built = self.expand_slot(clause, target);
                        self.visiting.pop();
                        return built;
                    }
                    let expanded = self.known.expand_value(
                        self.context,
                        *id,
                        *scalar_type,
                        &mut self.transport,
                    );
                    if &expanded != source {
                        self.visiting.push(*id);
                        let built = self.expand_scalar(&expanded);
                        self.visiting.pop();
                        return built;
                    }
                    None
                }
                _ => None,
            }
        }

        fn expand_slot(&mut self, clause: &ClauseIdentity, slot: u32) -> Option<FloatMeaningSlot> {
            match clause.float_meaning_row(slot)? {
                FloatMeaningClauseValue::Projection { source, .. } => self.expand_scalar(source),
                FloatMeaningClauseValue::Application {
                    contract,
                    format,
                    operands,
                } => {
                    let mut built = Vec::with_capacity(operands.len());
                    for operand in operands {
                        built.push(match operand {
                            FloatMeaningClauseOperand::Format(f) => {
                                FloatMeaningClauseOperand::Format(*f)
                            }
                            FloatMeaningClauseOperand::Meaning(inner) => {
                                FloatMeaningClauseOperand::Meaning(
                                    self.expand_slot(clause, inner.0)?,
                                )
                            }
                            FloatMeaningClauseOperand::Integer(term) => {
                                let expanded = match term {
                                    ScalarTerm::Value { id, scalar_type } => {
                                        self.known.expand_value(
                                            self.context,
                                            *id,
                                            *scalar_type,
                                            &mut self.transport,
                                        )
                                    }
                                    other => other.clone(),
                                };
                                let mut bindings =
                                    Returned::formals(self.lowered, self.known, self.context);
                                let bound = crate::bound(&expanded, &mut bindings).ok()?;
                                FloatMeaningClauseOperand::Integer(bound)
                            }
                        });
                    }
                    self.intern(FloatMeaningClauseValue::Application {
                        contract: *contract,
                        format: *format,
                        operands: built,
                    })
                }
            }
        }
    }

    let mut builder = Builder {
        lowered,
        known,
        context,
        defs,
        transport: crate::known::TransportInputs::new(known.equations.len()),
        values: Vec::new(),
        interned: BTreeMap::new(),
        visiting: Vec::new(),
    };
    let lhs = builder.intern(projection_row(result_term.clone())?)?;
    let returned_term = ScalarTerm::value(returned_value, result_term.scalar_type());
    let rhs = builder.expand_scalar(&returned_term)?;
    if lhs == rhs {
        return None;
    }
    let raw = ClauseIdentity::float_meaning(builder.values, lhs.0, rhs.0);
    let canonical = raw
        .map_float_sources::<&'static str>(|source| Ok(source.clone()))
        .ok()?;
    canonical.validate_float_meaning().ok()?;
    Some(Proposition::DeclarationIdentity(canonical))
}

/// Formal-only IEEE comparison guards active at one normal return edge.
/// Resolves both direct comparison facts and IEEE comparison call contracts
/// whose Boolean result is fixed on this branch (such as `value == 0.0` and
/// `value < 0.0` in a `transition`).
fn formal_ieee_guards(
    lowered: &TerminalMachine,
    known: &crate::known::Known<'_>,
    context: &semantic_vocabulary::PropositionContext,
) -> Vec<Proposition> {
    let mut transport = crate::known::TransportInputs::new(known.equations.len());
    let boolean_eq = |proposition: &Proposition| -> Option<(ValueId, bool)> {
        let Proposition::Equal(left, right) = proposition else {
            return None;
        };
        match (left, right) {
            (ScalarTerm::Value { id, scalar_type }, ScalarTerm::Boolean(value))
            | (ScalarTerm::Boolean(value), ScalarTerm::Value { id, scalar_type })
                if *scalar_type == ScalarType::Boolean =>
            {
                Some((*id, *value))
            }
            _ => None,
        }
    };

    let mut known_bools: Vec<(ValueId, bool)> = Vec::new();
    let mut record_bool = |id: ValueId, value: bool| {
        if !known_bools.iter().any(|(existing, _)| *existing == id) {
            known_bools.push((id, value));
        }
    };
    for fact in &known.facts {
        if let Some((id, value)) = boolean_eq(fact.proposition()) {
            record_bool(id, value);
            if let ScalarTerm::Value { id: expanded, .. } =
                known.expand_value(context, id, ScalarType::Boolean, &mut transport)
            {
                record_bool(expanded, value);
            }
        }
    }
    let known_bool = |id: ValueId| {
        known_bools
            .iter()
            .find_map(|&(existing, value)| (existing == id).then_some(value))
    };

    let is_formal = |id: ValueId, scalar_type: ScalarType| {
        lowered
            .parameters
            .iter()
            .any(|formal| formal.id == id && formal.scalar_type == scalar_type)
    };
    let mut bindings = Returned::formals(lowered, known, context);
    let mut bind_comparison = |proposition: &Proposition| -> Option<Proposition> {
        let Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } = proposition
        else {
            return None;
        };
        let expand = |term: &ScalarTerm, transport: &mut crate::known::TransportInputs| match term {
            ScalarTerm::Value { id, scalar_type } if !is_formal(*id, *scalar_type) => {
                known.expand_value(context, *id, *scalar_type, transport)
            }
            other => other.clone(),
        };
        let left_expanded = expand(left, &mut transport);
        let right_expanded = expand(right, &mut transport);
        let mut left_bound = crate::bound(&left_expanded, &mut bindings).ok()?;
        let mut right_bound = crate::bound(&right_expanded, &mut bindings).ok()?;
        if left_bound.scalar_type() != ScalarType::IeeeFloat(*format)
            || right_bound.scalar_type() != ScalarType::IeeeFloat(*format)
        {
            return None;
        }
        if kind.is_symmetric() && left_bound > right_bound {
            std::mem::swap(&mut left_bound, &mut right_bound);
        }
        Some(Proposition::ScalarIeeeFloatComparison {
            kind: *kind,
            format: *format,
            left: left_bound,
            right: right_bound,
        })
    };

    let mut guards = Vec::new();
    let mut push_guard = |guard: Proposition| {
        if !guards.contains(&guard) {
            guards.push(guard);
        }
    };
    for fact in known.facts.iter().filter(|fact| fact.axiom.is_none()) {
        match fact.proposition() {
            proposition @ Proposition::ScalarIeeeFloatComparison { .. } => {
                if let Some(bound) = bind_comparison(proposition) {
                    push_guard(bound);
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                if **conclusion == Proposition::Falsehood {
                    if let Some(bound) = bind_comparison(premise) {
                        push_guard(Proposition::Implication {
                            premise: Box::new(bound),
                            conclusion: Box::new(Proposition::Falsehood),
                        });
                    }
                } else if let Some((id, expected)) = boolean_eq(premise)
                    && known_bool(id) == Some(expected)
                    && let Some(bound) = bind_comparison(conclusion)
                {
                    push_guard(bound);
                } else if let Some((id, expected)) = boolean_eq(conclusion)
                    && known_bool(id) == Some(!expected)
                    && let Some(bound) = bind_comparison(premise)
                {
                    push_guard(Proposition::Implication {
                        premise: Box::new(bound),
                        conclusion: Box::new(Proposition::Falsehood),
                    });
                }
            }
            _ => {}
        }
    }
    guards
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

pub(crate) struct ResultProposal {
    pub(crate) machine: MachineId,
    summary: Proposition,
    exits: Vec<EdgeId>,
}

impl ResultProposal {
    /// A guarantee proved at each of `exits`, the machine's normal returns.
    pub(crate) fn new(machine: MachineId, summary: Proposition, exits: Vec<EdgeId>) -> Self {
        Self {
            machine,
            summary,
            exits,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn summarize<'module>(
    scope: &'module crate::ReplayScope<'_>,
    analyses: &crate::InferenceAnalyses<'module>,
    id: MachineId,
    unreached: &crate::Unreached,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    result_beyond: &mut bool,
    result_witnesses: &mut Vec<prove::ResultWitness>,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<Vec<ResultProposal>> {
    artifacts::compile_timings::counters::record_result_summary_eval();
    let elaboration = scope.source();
    let module = &elaboration.module;
    let lowered = terminal_machine(&module.machines, id, id)?;
    let result = match &lowered.result {
        TerminalMachineResult::Scalar(declared)
            if !matches!(declared.scalar_type, ScalarType::Callable(_)) =>
        {
            Some((
                declared.id,
                ScalarTerm::value(declared.id, declared.scalar_type),
            ))
        }
        _ => None,
    };
    let structural_result = match &lowered.result {
        TerminalMachineResult::Structural(declared) => {
            Some((declared.place, declared.structural_type))
        }
        _ => None,
    };
    let writable_borrowed_formals: Vec<_> = lowered
        .structural_parameters
        .iter()
        .filter(|formal| {
            matches!(
                formal.access,
                terminal_psi::exclusive_borrow_pair_pattern!()
            )
        })
        .map(|formal| (formal.place, formal.structural_type))
        .collect();
    if result.is_none()
        && structural_result.is_none()
        && writable_borrowed_formals.is_empty()
        && lowered.parameters.is_empty()
    {
        return Ok(Vec::new());
    }
    // One machine's construction scratch, as private-input description
    // uses: the evidence tables stay without knowledge until discharge.
    let original =
        terminal_check_tables::row(&elaboration.tables.machines, id, id, Construct::Machine)?;
    // Only a normal return owes a guarantee. A return of an owned value whose
    // type is proved empty supplies no normal result, so its edge goes nowhere
    // normal and a summary clause cannot mint a row for it.
    let exits: Vec<_> = lowered
        .blocks
        .iter()
        .filter_map(|block| InvocationReturnValue::at(&block.terminator))
        .filter(|(edge, _)| {
            original
                .edges
                .get(*edge)
                .is_some_and(|row| row.destination == Destination::Return)
        })
        .collect();
    if exits.is_empty() {
        return Ok(Vec::new());
    }
    let mut scratch = original.clone();
    let (prepared, (beyond, structural_candidate, observed)) = crate::with_prepared_machine(
        scope.formed(),
        Some(analyses),
        id,
        &mut scratch,
        inhabitation,
        crate::minted::ClaimRows::Deferred,
        |mut machine, scratch| {
            let beyond = machine.replay_joins(scratch, unreached, activity)?;
            let mut observed = Vec::with_capacity(exits.len());
            for (edge, _) in &exits {
                observed.push(
                    match machine.storage.at_return(
                        machine.references,
                        scratch,
                        *edge,
                        Construct::Edge(*edge),
                    ) {
                        Ok(mut returned) => input_observations(
                            lowered,
                            &module.types.structural_types,
                            &mut returned,
                        ),
                        Err(_) => Vec::new(),
                    },
                );
            }
            let mut structural_candidate = None;
            if structural_result.is_some() || !writable_borrowed_formals.is_empty() {
                let mut common_structural: Option<Vec<Proposition>> = None;
                for (edge, value) in &exits {
                    let mut facts = Vec::new();
                    if let Some((declared_place, declared_type)) = structural_result
                        && let InvocationReturnValue::Structural(returned) = *value
                    {
                        facts.extend(machine.storage.structural_return_facts(
                            machine.references,
                            scratch,
                            *edge,
                            declared_place,
                            declared_type,
                            returned,
                            true,
                        )?);
                        for fact in machine.storage.view_return_extent_facts(
                            machine.references,
                            scratch,
                            *edge,
                            declared_place,
                            declared_type,
                        )? {
                            if !facts.contains(&fact) {
                                facts.push(fact);
                            }
                        }
                    }
                    for &(formal_place, formal_type) in &writable_borrowed_formals {
                        for fact in machine.storage.structural_return_facts(
                            machine.references,
                            scratch,
                            *edge,
                            formal_place,
                            formal_type,
                            formal_place,
                            false,
                        )? {
                            if !facts.contains(&fact) {
                                facts.push(fact);
                            }
                        }
                    }
                    common_structural = Some(match common_structural {
                        None => facts,
                        Some(mut existing) => {
                            existing.retain(|fact| facts.contains(fact));
                            existing
                        }
                    });
                }
                if let Some(facts) = common_structural
                    && !facts.is_empty()
                    && let Ok(summary) = entry_inputs::canonical(joins::connective(facts, true), id)
                    && !matches!(summary, Proposition::Truth | Proposition::Falsehood)
                    && !lowered
                        .contract
                        .ensures
                        .iter()
                        .any(|clause| clause.proposition == summary)
                {
                    let mut exit_goals = Vec::with_capacity(exits.len());
                    let mut all_bound = true;
                    for (edge, _) in &exits {
                        let Ok(mut returned) = machine.storage.at_return(
                            machine.references,
                            scratch,
                            *edge,
                            Construct::Edge(*edge),
                        ) else {
                            all_bound = false;
                            break;
                        };
                        match crate::substitute_goal(&summary, &mut returned) {
                            Ok(goal) => exit_goals.push((*edge, goal)),
                            Err(_) => {
                                all_bound = false;
                                break;
                            }
                        }
                    }
                    if all_bound {
                        structural_candidate = Some((summary, exit_goals));
                    }
                }
            }
            Ok((beyond, structural_candidate, observed))
        },
    )?;
    // The identities the summary's rows take once it is added: its published
    // row, then one guarantee per return.
    let first = scratch.obligations.len() as u64 + 1;
    let row_identity = |offset: usize| {
        ObligationId::new(first + offset as u64)
            .ok_or_else(|| foreign(id, "a summary obligation identity overflows"))
    };
    let mut knowledge = crate::KnowledgeIndex::new(&prepared.graph, &scratch)?;
    let mut proposals = Vec::new();
    let mut proposed_contract = lowered.contract.clone();
    if let Some((summary, exit_goals)) = structural_candidate {
        let mut all_proved = true;
        for (index, (edge, goal)) in exit_goals.into_iter().enumerate() {
            if crate::decide_indexed(
                &prepared.context,
                &prepared.graph,
                &scratch,
                &mut knowledge,
                id,
                row_identity(index + 1)?,
                ProgramPoint::Edge(edge),
                goal,
                &beyond,
                &[],
                activity,
                None,
            )
            .is_err()
            {
                all_proved = false;
                break;
            }
        }
        if all_proved {
            let mut candidate_contract = proposed_contract.clone();
            candidate_contract.ensures.push(ContractClause {
                obligation: ObligationId::new(1).expect("nonzero diagnostic identity"),
                proposition: summary.clone(),
            });
            if crate::formation::contract(module, id, &candidate_contract, activity).is_ok() {
                proposed_contract = candidate_contract;
                proposals.push(ResultProposal {
                    machine: id,
                    summary,
                    exits: exits.iter().map(|(edge, _)| *edge).collect(),
                });
            }
        }
    }
    if result.is_none() && lowered.parameters.is_empty() {
        return Ok(proposals);
    }
    // What every return establishes: a comparison each return's description
    // holds, and the widest of the returns' literal bounds.
    let mut common: Option<Vec<Proposition>> = None;
    let mut choices = Some(Vec::new());
    let mut float_branches = Some(Vec::new());
    let mut lowest = Some(None);
    let mut highest = Some(None);
    let mut seed_values: Vec<ValueId> = lowered.parameters.iter().map(|p| p.id).collect();
    let param_len = seed_values.len();
    for ((edge, value), observed) in exits.iter().zip(&observed) {
        let point = ProgramPoint::Edge(*edge);
        let returned = value.scalar().zip(result.as_ref().map(|(_, term)| term));
        seed_values.truncate(param_len);
        seed_values.extend(returned.map(|(id, _)| id));
        for (held, _) in observed {
            held.visit_value_ids(|id| {
                seed_values.push(id);
                true
            });
        }
        let known = entry_inputs::known_at_indexed(
            &scratch,
            &prepared.graph,
            &mut knowledge,
            &prepared.context,
            id,
            point,
            &seed_values,
        )?;
        let crossing =
            returned.map(|(id, term)| (term.clone(), ScalarTerm::value(id, term.scalar_type())));
        let mut parts = normal_facts(
            entry_inputs::describe(
                &known,
                &prepared.context,
                crossing.as_slice(),
                &mut Returned {
                    lowered,
                    returned,
                    observed,
                    known: &known,
                    context: &prepared.context,
                    denotation: crate::known::TransportInputs::new(known.equations.len()),
                },
            ),
            result.as_ref().map(|(id, _)| *id),
        );
        if let Some((value, result)) = returned {
            if result.scalar_type().as_ieee_float().is_some() {
                if let Some(meaning) =
                    float_meaning_return_identity(lowered, &known, &prepared.context, value, result)
                {
                    if !parts.contains(&meaning) {
                        parts.push(meaning.clone());
                    }
                    if let Some(branches) = &mut float_branches {
                        let mut branch = formal_ieee_guards(lowered, &known, &prepared.context);
                        branch.push(meaning);
                        branches.push(joins::connective(branch, true));
                    }
                } else {
                    float_branches = None;
                }
            } else {
                float_branches = None;
            }
            // What the returned value is bounded by, where the prover can say:
            // a cast, a sum or a shift of bounded formals has no fact of its own
            // to project, only the bounds its definition gives it.
            if let ScalarType::Integer(integer) = result.scalar_type() {
                let need_bounds = lowest.is_some() || highest.is_some();
                if need_bounds || !*result_beyond {
                    let Ok(known) = knowledge.narrowed_for_values(
                        &prepared.graph,
                        &scratch,
                        id,
                        Construct::Obligation(row_identity(0)?),
                        point,
                        &[value],
                    ) else {
                        *result_beyond = unreached.results.get(id).copied().unwrap_or(false);
                        return Ok(proposals);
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
                    if !*result_beyond && prover.value_beyond_rules(value, &beyond) {
                        *result_beyond = true;
                    }
                    if need_bounds {
                        let (lower, upper) = prover.literal_bounds(value);
                        lowest = widest(lowest, lower, integer, std::cmp::Ordering::Less);
                        highest = widest(highest, upper, integer, std::cmp::Ordering::Greater);
                    }
                }
                if lowered.structural_parameters.is_empty()
                    && result_witnesses.len() < 8
                    && let Ok(full) = knowledge.full(
                        &prepared.graph,
                        &scratch,
                        id,
                        Construct::Obligation(row_identity(0)?),
                        point,
                    )
                {
                    let parameters: Vec<ValueId> =
                        lowered.parameters.iter().map(|p| p.id).collect();
                    let prover = prove::Prover::new(
                        &prepared.context,
                        &full.assumptions,
                        &full.axioms,
                        &scratch.values,
                        activity,
                    );
                    for witness in prover.collect_exit_witnesses(&parameters, value, &beyond) {
                        if result_witnesses.len() < 8 && !result_witnesses.contains(&witness) {
                            result_witnesses.push(witness);
                        }
                    }
                }
            }
            if let Some(values) = &mut choices {
                if let Some(value) = result_choice(&parts, result) {
                    values.push(value);
                } else {
                    choices = None;
                }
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
    if let Some((id, result)) = &result {
        if let ScalarType::Integer(integer) = result.scalar_type() {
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
        if !parts
            .iter()
            .any(|part| part.any_value_id(|value| value == *id))
        {
            if exits.len() > 1
                && let Some(branches) = float_branches
                && !branches.is_empty()
            {
                parts.push(joins::connective(branches, false));
            } else if let Some(values) = choices {
                parts.push(joins::connective(values, false));
            }
        }
    }
    // A part that names an input observation is proved with that observation
    // bound at each return, as its guarantee will be once the clause is
    // published. Should the whole proposal fail there, the parts over
    // scalars alone are still proposed, as they were before any part named
    // storage.
    let names_observation = |part: &Proposition| {
        let mut named = false;
        part.visit_scalar_terms(|term| {
            named |= observed
                .iter()
                .any(|exit| exit.iter().any(|(_, name)| name == term));
        });
        named
    };
    let mut candidates = vec![(parts.clone(), true)];
    if parts.iter().any(names_observation) {
        parts.retain(|part| !names_observation(part));
        candidates.push((parts, false));
    } else {
        candidates[0].1 = false;
    }
    'candidates: for (parts, observes) in candidates {
        let Ok(mut summary) = entry_inputs::canonical(joins::connective(parts, true), id) else {
            continue;
        };
        let parts = match &mut summary {
            Proposition::Conjunction(parts) => std::mem::take(parts),
            _ => vec![summary],
        };
        let summary = entry_inputs::canonical(
            joins::connective(with_formation_conditions(parts), true),
            id,
        )?;
        if matches!(summary, Proposition::Truth | Proposition::Falsehood)
            || proposed_contract
                .ensures
                .iter()
                .any(|clause| clause.proposition == summary)
        {
            continue;
        }
        // Derived, now checked: the clause is added only when every normal
        // return establishes it by a certificate the kernel accepts. A return
        // that does not leaves the machine with its written contract.
        for (index, (edge, value)) in exits.iter().enumerate() {
            let mut goal = match (&result, value.scalar()) {
                (Some((id, _)), Some(value)) => returned_for_result(&summary, *id, value),
                _ => summary.clone(),
            };
            if observes {
                let mut held = ObservedAtReturn(&observed[index]);
                match crate::substitute_goal(&goal, &mut held) {
                    Ok(bound) => goal = bound,
                    Err(_) => continue 'candidates,
                }
            }
            if crate::decide_indexed(
                &prepared.context,
                &prepared.graph,
                &scratch,
                &mut knowledge,
                id,
                row_identity(index + 1)?,
                ProgramPoint::Edge(*edge),
                goal,
                &beyond,
                &[],
                activity,
                None,
            )
            .is_err()
            {
                continue 'candidates;
            }
        }
        // Later callers consume this guarantee during the same inference pass.
        // Proving its truth does not excuse an unformed term in the guarantee.
        let mut contract = proposed_contract.clone();
        contract.ensures.push(ContractClause {
            obligation: ObligationId::new(1).expect("nonzero diagnostic identity"),
            proposition: summary.clone(),
        });
        match crate::formation::contract(module, id, &contract, activity) {
            Ok(_) => {}
            Err(_) if observes => continue,
            Err(refused) => return Err(refused),
        }
        proposals.push(ResultProposal {
            machine: id,
            summary,
            exits: exits.into_iter().map(|(edge, _)| edge).collect(),
        });
        break;
    }
    Ok(proposals)
}

/// The input observations of one return, read back as the values they hold
/// there (`input_observations`). A cell such as `c.row.cells[c.idx]` may
/// arrive with its selector already read back, so it matches by either form.
/// Every other name stands for itself.
struct ObservedAtReturn<'a>(&'a [(ScalarTerm, ScalarTerm)]);

impl ObservedAtReturn<'_> {
    fn held(&self, name: &ScalarTerm) -> Result<ScalarTerm, Unbound> {
        self.0
            .iter()
            .find(|(held, observed)| observed == name || held == name)
            .map(|(held, _)| held.clone())
            .ok_or(Unbound::Unproved(
                "a summary names storage that no required observation holds at this return",
            ))
    }
}

impl Bindings for ObservedAtReturn<'_> {
    type Error = Unbound;
    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Unbound> {
        Ok(ScalarTerm::value(id, scalar_type))
    }
    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        let path = path.to_vec();
        self.held(&match scalar_type {
            ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                version,
                root,
                path,
                scalar_type,
            },
            ScalarType::Boolean => ScalarTerm::BooleanField {
                version,
                root,
                path,
            },
            _ => {
                return Err(Unbound::Unproved(
                    "a summary observes only integer and Boolean storage",
                ));
            }
        })
    }
    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        self.held(&ScalarTerm::StructuralRead {
            root,
            path: path.to_vec(),
            scalar_type,
        })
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

pub(crate) fn publish(elaboration: &mut Elaboration, proposal: ResultProposal) -> Checked<()> {
    let ResultProposal {
        machine: id,
        summary,
        exits,
    } = proposal;
    let lowered = terminal_machine(&elaboration.module.machines, id, id)?;
    let entry = lowered.entry;
    let clause = crate::position(lowered.contract.ensures.len(), id)?;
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
    for edge in &exits {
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
    for (edge, source) in exits.iter().zip(returns) {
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
