//! Canonicalize inferred input predicates and synthesize missing entry-input
//! requirements when a private callee's obligations are not yet discharged.

use super::call_sites::{CallPosition, CallSites};
use super::{InferredCalls, integer_cases};
use semantic_vocabulary::{InvocationSite, MachineId, Proposition, ScalarTerm, ScalarType};
use terminal_check_tables::edges::Callee;
use terminal_check_tables::obligations::{ObligationKind, ObligationRow};
use terminal_check_tables::program::{Elaboration, SourceOrigin};
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{OperationKind, Terminator};

use crate::{joins, refusal, terminal_machine};

pub(crate) fn canonical(mut proposition: Proposition, id: MachineId) -> Checked<Proposition> {
    let encode_error = |_| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            Construct::Machine,
            "an inferred input predicate is not encodable",
        )
    };
    Ok(match &mut proposition {
        Proposition::Equal(left, right) => {
            if terminal_codec::canonical_scalar_term_order_key(left).map_err(encode_error)?
                > terminal_codec::canonical_scalar_term_order_key(right).map_err(encode_error)?
            {
                std::mem::swap(left, right);
            }
            proposition
        }
        Proposition::IntegerMathEqual(left, right) => {
            if *left > *right {
                std::mem::swap(left, right);
            }
            proposition
        }
        Proposition::Conjunction(parts) => canonical_parts(std::mem::take(parts), true, id)?,
        Proposition::Disjunction(parts) => canonical_parts(std::mem::take(parts), false, id)?,
        // Renaming a caller's formals can reverse an equality inside a
        // logical premise or conclusion, just as it can at the top level.
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            let p = std::mem::replace(premise.as_mut(), Proposition::Truth);
            let c = std::mem::replace(conclusion.as_mut(), Proposition::Truth);
            **premise = canonical(p, id)?;
            **conclusion = canonical(c, id)?;
            proposition
        }
        Proposition::IsMere(inner)
        | Proposition::Boxed(inner)
        | Proposition::Squash(inner)
        | Proposition::Universal { body: inner, .. } => {
            let body = std::mem::replace(inner.as_mut(), Proposition::Truth);
            **inner = canonical(body, id)?;
            proposition
        }
        _ => proposition,
    })
}

fn canonical_parts(
    mut parts: Vec<Proposition>,
    conjunction: bool,
    id: MachineId,
) -> Checked<Proposition> {
    let mut keyed = Vec::with_capacity(parts.len());
    let (unit, zero) = if conjunction {
        (Proposition::Truth, Proposition::Falsehood)
    } else {
        (Proposition::Falsehood, Proposition::Truth)
    };
    while let Some(mut part) = parts.pop() {
        // An inferred caller condition can itself join several arrivals.
        // Flatten the same connective before ordering: Terminal's canonical
        // contract encoding refuses nested conjunctions and disjunctions.
        let mut part = match &mut part {
            Proposition::Conjunction(nested) if conjunction => {
                parts.extend(std::mem::take(nested));
                continue;
            }
            Proposition::Disjunction(nested) if !conjunction => {
                parts.extend(std::mem::take(nested));
                continue;
            }
            _ => canonical(part, id)?,
        };
        // Normalizing the other connective can collapse a singleton and
        // reveal this connective too; it has the same associative meaning.
        match &mut part {
            Proposition::Conjunction(nested) if conjunction => {
                parts.extend(std::mem::take(nested));
                continue;
            }
            Proposition::Disjunction(nested) if !conjunction => {
                parts.extend(std::mem::take(nested));
                continue;
            }
            _ => {}
        }
        if part == zero {
            return Ok(zero);
        }
        if part == unit {
            continue;
        }
        keyed.push((
            terminal_codec::canonical_proposition_order_key(&part).map_err(|_| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Machine,
                    "an inferred input predicate is not encodable",
                )
            })?,
            part,
        ));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|left, right| left.0 == right.0);
    let mut parts: Vec<_> = keyed.into_iter().map(|(_, part)| part).collect();
    // Projecting a guard can leave both possible values of a Boolean in a
    // connective. Settle that pair before passing the clause to proof search.
    let mut boolean_values: Vec<_> = parts
        .iter()
        .filter_map(|part| match part {
            Proposition::Equal(ScalarTerm::Boolean(value), term)
            | Proposition::Equal(term, ScalarTerm::Boolean(value))
                if term.scalar_type() == ScalarType::Boolean =>
            {
                Some((term, *value))
            }
            _ => None,
        })
        .collect();
    boolean_values.sort_unstable();
    if boolean_values
        .windows(2)
        .any(|pair| pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1)
    {
        return Ok(zero);
    }
    if !conjunction && parts.len() > 1 {
        // A caller's entry condition can reach the same helper by several
        // paths. State their common facts once so checking any arrival need
        // only distinguish what changed between those paths.
        let mut common: std::collections::BTreeSet<_> = conjuncts(&parts[0]).iter().collect();
        for part in &parts[1..] {
            if common.is_empty() {
                break;
            }
            let here: std::collections::BTreeSet<_> = conjuncts(part).iter().collect();
            common.retain(|fact| here.contains(fact));
        }
        if !common.is_empty() {
            let distinct = parts
                .iter()
                .map(|part| {
                    let conditions = conjuncts(part)
                        .iter()
                        .filter(|fact| !common.contains(fact))
                        .cloned()
                        .collect();
                    canonical_parts(conditions, true, id)
                })
                .collect::<Checked<Vec<_>>>()?;
            let mut required: Vec<_> = common.into_iter().cloned().collect();
            required.push(canonical_parts(distinct, false, id)?);
            return canonical_parts(required, true, id);
        }
    }
    Ok(match parts.len() {
        0 if conjunction => Proposition::Truth,
        0 => Proposition::Falsehood,
        1 => parts.pop().unwrap_or(Proposition::Truth),
        _ if conjunction => Proposition::Conjunction(parts),
        _ => Proposition::Disjunction(parts),
    })
}

pub(super) fn conjuncts(proposition: &Proposition) -> &[Proposition] {
    match proposition {
        Proposition::Conjunction(parts) => parts,
        other => std::slice::from_ref(other),
    }
}

/// Add the inferred predicate to the contract and mint its obligation at
/// every real call. Existing clauses retain their obligation identities when
/// canonical ordering moves their positions.
/// The part of an inferred condition whose arithmetic forms in the callee's
/// contract and fits within the proof kernel's predicate evaluation budget.
/// Nobody wrote the condition, so a conjunct that cannot form (a product like
/// `pi == e * 26` that arrived without the bound on `e` that keeps it total) or
/// a disjunction across many arrivals that exceeds the kernel's size limit is
/// not the program's error: leave it out. Keeping fewer conjuncts only gives
/// the body fewer premises, and every arrival still proves what is kept.
/// Conjuncts are retried while any joins, so a bound that sorts after the term
/// it protects still admits that term.
pub(super) fn formed(
    elaboration: &Elaboration,
    callee: MachineId,
    predicate: Proposition,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<Option<Proposition>> {
    // Projecting a branch condition can leave all outcomes of a comparison
    // in a helper's inferred input. Omit these universal conditions before
    // assigning them to callers. Written requirements keep their own checks.
    let mut predicate = predicate;
    let predicate = match &mut predicate {
        Proposition::Disjunction(parts) if integer_cases::exhaustive(parts) => {
            return Ok(None);
        }
        Proposition::Conjunction(parts) => {
            parts.retain(|part| {
                !matches!(part, Proposition::Disjunction(arms) if integer_cases::exhaustive(arms))
            });
            match parts.len() {
                0 => return Ok(None),
                1 => parts.pop().expect("one inferred conjunct"),
                _ => predicate,
            }
        }
        _ => predicate,
    };
    if predicate == Proposition::Truth {
        return Ok(None);
    }
    let contract = &terminal_machine(&elaboration.module.machines, callee, callee)?.contract;
    // A defect in the module itself is still reported, never left out.
    let forms = |clause: &Proposition, activity: &mut crate::ProofSearchActivity| {
        let mut proposed = contract.clone();
        proposed.requires.push(clause.clone());
        if proof_admission::check_predicate_evaluation_size(proposed.requires.iter()).is_err() {
            return Ok(false);
        }
        match crate::formation::contract(&elaboration.module, callee, &proposed, activity) {
            Ok(_) => Ok(true),
            Err(refusal) if refusal.reason == RefusalReason::ForeignIdentity => Err(refusal),
            Err(_) => Ok(false),
        }
    };
    if forms(&predicate, activity)? {
        return Ok(Some(predicate));
    }
    let mut pending = conjuncts(&predicate).to_vec();
    let mut kept = Vec::new();
    loop {
        let mut joined = false;
        let mut waiting = Vec::with_capacity(pending.len());
        for part in pending {
            let mut trial = kept.clone();
            trial.push(part.clone());
            if forms(&joins::connective(trial, true), activity)? {
                kept.push(part);
                joined = true;
            } else {
                waiting.push(part);
            }
        }
        pending = waiting;
        if !joined || pending.is_empty() {
            break;
        }
    }
    let predicate = joins::connective(kept, true);
    Ok((predicate != Proposition::Truth).then_some(predicate))
}

pub(crate) fn require(
    elaboration: &mut Elaboration,
    inferred: &mut InferredCalls,
    changed_contracts: &mut arena::IdSet<MachineId>,
    callee: MachineId,
    predicate: Proposition,
    sites: &CallSites,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<Vec<MachineId>> {
    // An inferred condition becomes a premise for later callers in this
    // pass. Its arithmetic must form before publishing that new contract.
    let Some(predicate) = formed(elaboration, callee, predicate, activity)? else {
        return Ok(Vec::new());
    };
    // Formation can retain a subset of the proposed conjunction. Publish its
    // wire order even when proof search grouped candidates in structural order.
    let predicate = canonical(predicate, callee)?;
    let machine = usize::try_from(callee.get() - 1).map_err(|_| {
        refusal(
            RefusalReason::ForeignIdentity,
            callee,
            Construct::Machine,
            "callee position exceeds usize",
        )
    })?;
    let target = elaboration
        .module
        .machines
        .get_mut(machine)
        .ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                callee,
                Construct::Machine,
                "callee is past the module",
            )
        })?;
    let parameters = target.parameters.clone();
    let structural_parameters = target.structural_parameters.clone();
    let previous = target.contract.requires.clone();
    let mut clauses = previous.clone();
    clauses.push(predicate);
    let mut keyed = Vec::with_capacity(clauses.len());
    for clause in clauses {
        keyed.push((
            terminal_codec::canonical_proposition_order_key(&clause).map_err(|_| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    callee,
                    Construct::Machine,
                    "input clause is not encodable",
                )
            })?,
            clause,
        ));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|left, right| left.0 == right.0);
    let clauses: Vec<_> = keyed.into_iter().map(|(_, clause)| clause).collect();
    let mut changed = Vec::new();
    let has_runtime_indexed_store = clauses != previous
        && target
            .blocks
            .iter()
            .flat_map(|block| &block.operations)
            .any(|operation| {
                matches!(
                    &operation.kind,
                    OperationKind::StoreStructuralField { path, .. }
                        if path.iter().any(|segment| {
                            matches!(
                                segment,
                                terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
                            )
                        })
                )
            });
    if clauses != previous {
        changed_contracts.insert(callee);
        changed.push(callee);
        target.contract.requires.clone_from(&clauses);
    }
    // An inferred index equality (such as `i == j` on a nested branch target)
    // can resolve a runtime-indexed store whose disposition lowering could not
    // yet classify before contract inference.
    if has_runtime_indexed_store
        && let Ok(plan) = terminal_semantics::plain_affine::plan_in(&elaboration.module, callee)
        && !plan.stores.is_empty()
        && let Some(target) = elaboration.module.machines.get_mut(machine)
    {
        for block in &mut target.blocks {
            for operation in &mut block.operations {
                if let OperationKind::StoreStructuralField { disposition, .. } = &mut operation.kind
                    && let Ok(position) = plan
                        .stores
                        .binary_search_by_key(&operation.id, |(id, _)| *id)
                {
                    *disposition = plan.stores[position].1;
                }
            }
        }
    }
    // Only a newly inserted clause belongs to this inference. An identical
    // written or type-derived condition keeps its original authority.
    let added = if clauses.len() > previous.len()
        && elaboration.module.identities.invocation_scope().is_some()
    {
        clauses
            .iter()
            .find(|clause| !previous.contains(clause))
            .map(|clause| inferred.add(callee, clause))
    } else {
        None
    };
    // Synthesized clauses have no authored text. Keep diagnostics aligned
    // with the canonical positions of any existing authored clauses.
    if let Some(names) = elaboration.names.get_mut(callee) {
        let old = names.requires.clone();
        names.requires = clauses
            .iter()
            .map(|clause| {
                previous
                    .iter()
                    .position(|old| old == clause)
                    .and_then(|position| old.get(position))
                    .cloned()
                    .unwrap_or_else(|| {
                        terminal_check_tables::names::ClauseText::from(vec![
                            terminal_check_tables::names::Piece::Text(String::from(
                                "inferred input condition",
                            )),
                        ])
                    })
            })
            .collect();
    }
    for &index in terminal_check_tables::row(&sites.incoming, callee, callee, Construct::Machine)? {
        let site = &sites.arrivals[index];
        let caller_index = usize::try_from(site.caller.get() - 1).map_err(|_| {
            refusal(
                RefusalReason::ForeignIdentity,
                callee,
                Construct::Machine,
                "caller position exceeds usize",
            )
        })?;
        let caller = elaboration
            .module
            .machines
            .get_mut(caller_index)
            .filter(|caller| caller.id == site.caller)
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    callee,
                    Construct::Machine,
                    "caller is past the module",
                )
            })?;
        let tables = elaboration
            .tables
            .machines
            .get_mut(caller.id)
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    caller.id,
                    Construct::Machine,
                    "caller has no tables",
                )
            })?;
        let sources = elaboration.sources.get_mut(caller.id).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                caller.id,
                Construct::Machine,
                "caller has no source correspondence",
            )
        })?;
        let invocation = site.invocation;
        let call = terminal_check_tables::row(
            &tables.invocations,
            invocation,
            caller.id,
            Construct::Invocation(invocation),
        )?
        .clone();
        if call.callee
            != Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(callee))
            || call.requirements.len() != previous.len()
        {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                caller.id,
                Construct::Invocation(invocation),
                "a planned private arrival does not match its invocation row",
            ));
        }
        let point = site.before;
        let source: SourceOrigin = match call.site {
            InvocationSite::Operation(operation) => *terminal_check_tables::row(
                &sources.operations,
                operation,
                caller.id,
                Construct::Operation(operation),
            )?,
            InvocationSite::InvokeNoNormal(edge) => {
                *terminal_check_tables::row(&sources.edges, edge, caller.id, Construct::Edge(edge))?
            }
            _ => {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    caller.id,
                    Construct::Invocation(invocation),
                    "invocation site is not a direct call",
                ));
            }
        };
        let mut requirements = Vec::with_capacity(clauses.len());
        for (position, clause) in clauses.iter().enumerate() {
            let clause_position = crate::position(position, caller.id)?;
            let kind = ObligationKind::CallRequirement {
                invocation,
                clause: clause_position,
            };
            let obligation = if let Some(old) = previous.iter().position(|old| old == clause) {
                let obligation = *call.requirements.get(old).ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        caller.id,
                        Construct::Invocation(invocation),
                        "call lacks an existing input obligation",
                    )
                })?;
                let row = terminal_check_tables::row(
                    &tables.obligations,
                    obligation,
                    caller.id,
                    Construct::Obligation(obligation),
                )?;
                if row.kind
                    != (ObligationKind::CallRequirement {
                        invocation,
                        clause: crate::position(old, caller.id)?,
                    })
                    || row.created_at != point
                {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        caller.id,
                        Construct::Obligation(obligation),
                        "an existing input obligation does not match its call",
                    ));
                }
                tables
                    .obligations
                    .get_mut(obligation)
                    .expect("the row was checked")
                    .kind = kind;
                obligation
            } else {
                let obligation = tables.obligations.push(ObligationRow {
                    kind,
                    created_at: point,
                });
                if let Some(origin) = added {
                    inferred.call(origin, site, obligation);
                }
                if sources.obligations.push(source) != obligation {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        caller.id,
                        Construct::Obligation(obligation),
                        "an input obligation and its source correspondence have different identities",
                    ));
                }
                obligation
            };
            requirements.push(obligation);
        }
        tables
            .invocations
            .get_mut(invocation)
            .expect("the call was read above")
            .requirements
            .clone_from(&requirements);
        match site.position {
            CallPosition::Operation { block, operation } => {
                let found = caller
                    .blocks
                    .get_mut(block)
                    .and_then(|block| block.operations.get_mut(operation))
                    .filter(|operation| call.site == InvocationSite::Operation(operation.id))
                    .ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            caller.id,
                            Construct::Invocation(invocation),
                            "a planned private arrival has no call operation",
                        )
                    })?;
                // Every direct call lowering makes, whatever its result and
                // argument lanes: a private helper that returns Unit or
                // takes a record owes its inferred input like any other.
                let (OperationKind::Call {
                    requirement_obligations,
                    ..
                }
                | OperationKind::CallUnit {
                    requirement_obligations,
                    ..
                }
                | OperationKind::CallStructuralScalar {
                    requirement_obligations,
                    ..
                }
                | OperationKind::CallStructuralWithScalarArguments {
                    requirement_obligations,
                    ..
                }) = &mut found.kind
                else {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        caller.id,
                        Construct::Invocation(invocation),
                        "a planned private arrival is not a call operation",
                    ));
                };
                requirement_obligations.clone_from(&requirements);
            }
            CallPosition::NoNormal { block } => {
                let found = caller.blocks.get_mut(block).ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        caller.id,
                        Construct::Invocation(invocation),
                        "a planned private arrival has no call block",
                    )
                })?;
                let Terminator::InvokeNoNormal {
                    edge,
                    requirement_obligations,
                    ..
                } = &mut found.terminator
                else {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        caller.id,
                        Construct::Invocation(invocation),
                        "a planned private arrival is not a non-returning call",
                    ));
                };
                if call.site != InvocationSite::InvokeNoNormal(*edge) {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        caller.id,
                        Construct::Invocation(invocation),
                        "a planned private arrival names another call edge",
                    ));
                }
                requirement_obligations.clone_from(&requirements);
            }
        }
    }
    // Frame reuse changes a call into an edge, not its entry requirement.
    // Each copied head receives the same condition over its own formals,
    // and the existing arrival judgment checks every edge before using it.
    let heads = terminal_check_tables::row(&sites.heads, callee, callee, Construct::Machine)?;
    if heads.is_empty() {
        return Ok(changed);
    }
    let invariants = &mut elaboration.module.proofs.scalar_block_invariants;
    invariants.sort_by_key(|row| (row.machine, row.header));
    let mut added = Vec::new();
    for head in heads {
        let caller = terminal_machine(&elaboration.module.machines, head.caller, callee)?;
        let block = caller
            .blocks
            .get((head.block.get() - 1) as usize)
            .filter(|block| block.id == head.block)
            .ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    head.caller,
                    Construct::Block(head.block),
                    "an inferred input names no loop head",
                )
            })?;
        if parameters.len() != block.parameters.len()
            || structural_parameters.len() != block.structural_parameters.len()
        {
            return Err(refusal(
                RefusalReason::ForeignIdentity,
                head.caller,
                Construct::Block(head.block),
                "a loop head does not match its member's input lanes",
            ));
        }
        let values = parameters
            .iter()
            .zip(&block.parameters)
            .map(|(formal, actual)| (formal.id, ScalarTerm::value(actual.id, actual.scalar_type)))
            .collect();
        let places = structural_parameters
            .iter()
            .zip(&block.structural_parameters)
            .map(|(formal, actual)| (formal.place, (actual.place, Vec::new())))
            .collect();
        // A clause may itself be an inferred conjunction; the published
        // invariant must be Terminal's canonical flat, ordered form.
        let predicate = joins::connective(
            clauses
                .iter()
                .map(|clause| {
                    let clause = terminal_semantics::substitution::substitute_proposition_values(
                        clause, &values,
                    );
                    terminal_semantics::substitution::substitute_proposition_structural_places(
                        &clause, &places,
                    )
                })
                .collect::<Result<Vec<_>, _>>()
                .map_err(|detail| {
                    refusal(
                        RefusalReason::Unsupported,
                        head.caller,
                        Construct::Block(head.block),
                        detail,
                    )
                })?,
            true,
        );
        let predicate = canonical(predicate, callee)?;
        if let Ok(index) = invariants
            .binary_search_by_key(&(head.caller, head.block), |row| (row.machine, row.header))
        {
            let invariant = &mut invariants[index];
            let combined = canonical(
                joins::connective(vec![invariant.predicate.clone(), predicate], true),
                callee,
            )?;
            if combined != invariant.predicate {
                changed_contracts.insert(head.caller);
                changed.push(head.caller);
                invariant.predicate = combined;
            }
        } else {
            changed_contracts.insert(head.caller);
            changed.push(head.caller);
            added.push(terminal_psi::ScalarBlockInvariant {
                machine: head.caller,
                header: head.block,
                predicate,
                arrivals: head.arrivals.clone(),
            });
        }
    }
    invariants.extend(added);
    invariants.sort_by_key(|row| (row.machine, row.header));
    Ok(changed)
}
