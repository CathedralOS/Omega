/*
A private helper may rely on what every caller establishes when its input
contract was omitted. For example, a helper that subtracts one can be called
under `n > 0` without repeating that condition in its header. A written
contract, including `requires true`, remains the whole input promise.

Describe each arrival in the callee's formal values, join those descriptions,
and make that predicate an ordinary entry requirement. Every call then owes
it to the same prover and kernel as an authored requirement. Describing an
arrival is inference, never evidence: the final discharge checks all calls,
body operations and joins before anything can be accepted.

Only facts about exact actuals cross here. Scalar inputs, the scalar a
reference such as `@i64` refers to, and the current values of fields under
structural inputs have names in the callee, and so does the case a sum input
holds when the callee's entry names it. A written
boundary stops caller inference, while its own declared facts can justify calls
within its body.
*/

use arena::IdTable;
use rayon::prelude::*;
use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, Proposition, PropositionContext, ScalarTerm, ValueId,
};
use std::collections::VecDeque;
use terminal_check_tables::program::MachineSources;
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};
use terminal_psi::TerminalMachine;

use crate::{
    Bindings, PreparedMachine, graph::Graph, joins, refusal, scalar_actuals, terminal_machine,
    with_prepared_machine,
};

mod bindings;
mod call_sites;
mod canonical;
mod inferred_calls;
mod integer_cases;
mod recursive;

use bindings::{InputBindings, derived};
pub(crate) use bindings::{describe, known_at_indexed};
pub(crate) use call_sites::CallSites;
use call_sites::{Arrival, CallPosition, machine_row_mut};
use canonical::conjuncts;
pub(crate) use canonical::{canonical, require};
pub(crate) use inferred_calls::InferredCalls;

/// Ordinary callers precede helpers. A recursive component's internal calls
/// are block arrivals: discover their conditions without an inductive
/// assumption, then check every internal and external arrival normally.
pub(crate) fn infer(
    scope: &mut crate::ReplayScope<'_>,
    unreached: &mut crate::Unreached,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let elaboration = scope.source();
    if elaboration.private_inputs.is_empty() {
        return Ok(());
    }
    let sites = std::sync::Arc::new(CallSites::new(elaboration)?);
    scope.private_call_sites = Some(sites.clone());
    let loop_inputs = recursive::infer(scope, &sites, unreached, inhabitation, activity)?;
    let elaboration = scope.source();
    let mut waiting = sites.incoming.map(|_, callers| callers.len());
    let mut bodies = elaboration.tables.machines.map(|_, _| true);
    for requirement in &elaboration.requirements {
        *machine_row_mut(&mut bodies, *requirement, *requirement)? = false;
    }
    let mut ready: VecDeque<_> = bodies
        .iter()
        .filter_map(|(id, body)| {
            (*body && (sites.private.get(id) == Some(&false) || waiting.get(id) == Some(&0)))
                .then_some(id)
        })
        .collect();
    // Keep the internal arrivals when later acyclic caller inference adds
    // facts. An ordinary caller alone cannot narrow a recursive helper past
    // the inputs its other incoming edges admit.
    let mut incoming = loop_inputs;
    let workers = worker_budget::current_workers().max(1);
    while !ready.is_empty() {
        // Every machine currently in `ready` has had all of its callers
        // processed, so none of them can call another ready private helper.
        // Install their pending entry requirements up front so the whole ready
        // frontier can describe its outgoing calls in parallel against one
        // shared `ModuleAnalyses` snapshot.
        let wave_len = if workers > 1 && activity.has_constant_search_budget() {
            ready.len()
        } else {
            1
        };
        for &id in ready.iter().take(wave_len) {
            if let Some(predicate) = input_requirement(&sites, &mut incoming, id)? {
                scope.require(id, predicate, &sites, activity)?;
            }
        }
        let (reusable, invalidated) = scope.take_reusable_analyses();
        let reusable_slot = std::sync::Mutex::new(Some((reusable, invalidated)));
        let analyses = std::sync::OnceLock::new();
        let width = if workers > 1 && activity.has_constant_search_budget() {
            wave_len
        } else {
            1
        };
        let batch = &ready.make_contiguous()[..width];
        let describe = |id: &MachineId| {
            let mut searched = activity.continuation();
            let result = describe_calls(
                scope,
                &analyses,
                &reusable_slot,
                *id,
                &sites,
                false,
                unreached,
                inhabitation,
                &mut searched,
            );
            (result, searched)
        };
        let mut results = if width == 1 {
            vec![describe(&batch[0])]
        } else {
            batch.par_iter().with_max_len(1).map(describe).collect()
        };
        if let Some(Ok(analyses)) = analyses.into_inner() {
            scope.put_reusable_analyses(analyses.into_reusable());
        } else if let Some((reusable, invalidated)) =
            reusable_slot.into_inner().expect("unpoisoned")
        {
            scope.restore_reusable_analyses(reusable, invalidated);
        }
        for (_, searched) in &mut results {
            activity.record_continuation_work(searched);
        }
        for (description, searched) in results {
            let id = ready.pop_front().expect("batch follows ready order");
            let spent = activity.finish_continuation(searched);
            record_arrivals(description?, &mut incoming, unreached, None)?;
            for &site in terminal_check_tables::row(&sites.outgoing, id, id, Construct::Machine)? {
                let callee = sites.arrivals[site].callee;
                let remaining = machine_row_mut(&mut waiting, callee, id)?;
                *remaining -= 1;
                if *remaining == 0 && bodies.get(callee) == Some(&true) {
                    ready.push_back(callee);
                }
            }
            // Later searches must see the allowance left by an exhausted goal.
            if spent {
                break;
            }
        }
    }
    Ok(())
}

/// Factor common facts across a helper's arrivals and trim any oversized
/// disjunction to the proof kernel's predicate evaluation budget before
/// allocating canonical wire order keys.
pub(crate) fn join_arrivals(arrivals: Vec<Proposition>, id: MachineId) -> Checked<Proposition> {
    let joined = joins::fit_inferred_predicate(None, joins::joined_predicate(arrivals));
    if joined == Proposition::Truth {
        return Ok(Proposition::Truth);
    }
    canonical(joined, id)
}

fn input_requirement(
    sites: &CallSites,
    incoming: &mut IdTable<MachineId, Vec<Proposition>>,
    id: MachineId,
) -> Checked<Option<Proposition>> {
    if sites.private.get(id) != Some(&true) {
        return Ok(None);
    }
    let arrivals = machine_row_mut(incoming, id, id)?;
    if arrivals.is_empty() {
        return Ok(None);
    }
    let predicate = join_arrivals(std::mem::take(arrivals), id)?;
    Ok((predicate != Proposition::Truth).then_some(predicate))
}

fn describe_calls<'module>(
    scope: &'module crate::ReplayScope<'_>,
    analyses: &std::sync::OnceLock<crate::InferenceAnalyses<'module>>,
    reusable_slot: &std::sync::Mutex<
        Option<(
            Option<terminal_semantics::ReusableModuleAnalyses>,
            Vec<usize>,
        )>,
    >,
    id: MachineId,
    sites: &CallSites,
    recursive: bool,
    unreached: &crate::Unreached,
    inhabitation: &terminal_semantics::inhabitation::Inhabitation,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<Vec<DescribedArrival>> {
    let elaboration = scope.source();
    let original =
        terminal_check_tables::row(&elaboration.tables.machines, id, id, Construct::Machine)?;
    let outgoing = terminal_check_tables::row(&sites.outgoing, id, id, Construct::Machine)?;
    let edges = if recursive {
        terminal_check_tables::row(&sites.transfers, id, id, Construct::Machine)?.as_slice()
    } else {
        &[][..]
    };
    let member = sites.heads.get(id).is_some_and(|heads| !heads.is_empty());
    let mut calls = outgoing
        .iter()
        .map(|&index| &sites.arrivals[index])
        .filter(|site| {
            !recursive
                || sites
                    .heads
                    .get(site.callee)
                    .is_some_and(|heads| !heads.is_empty())
        })
        .peekable();
    if calls.peek().is_none() && edges.is_empty() {
        return Ok(Vec::new());
    }
    // Work on this caller's table copy. Its checked storage and loan history
    // serve every arrival described here.
    let mut tables = original.clone();
    let (_, arrivals) = with_prepared_machine(
        scope.formed(),
        Some(analyses.get_or_init(|| {
            let (reusable, invalidated) = reusable_slot
                .lock()
                .expect("unpoisoned")
                .take()
                .unwrap_or((None, Vec::new()));
            crate::ReplayScope::build_analyses(
                &elaboration.module,
                &elaboration.nominal_calls,
                reusable,
                &invalidated,
            )
        })),
        id,
        &mut tables,
        inhabitation,
        // Minted claim rows are verified during final discharge, not while
        // describing outgoing call arrivals.
        crate::minted::ClaimRows::Deferred,
        |prepared, tables| {
            describe_arrivals(
                prepared,
                tables,
                &elaboration.tables.machines,
                &elaboration.sources,
                calls,
                member,
                edges,
                recursive,
                unreached,
                activity,
            )
        },
    )?;
    Ok(arrivals)
}

fn seed_arrival_values(
    seeds: &mut Vec<ValueId>,
    actuals: &[ValueId],
    fields: &[(ScalarTerm, ScalarTerm)],
    extra_seeds: &[ValueId],
    heads: &[(BlockId, MachineId, Vec<(ScalarTerm, ValueId)>)],
) {
    seeds.clear();
    seeds.extend_from_slice(actuals);
    for (_, held) in fields {
        held.visit_value_ids(|id| {
            seeds.push(id);
            true
        });
    }
    seeds.extend_from_slice(extra_seeds);
    for (_, _, names) in heads {
        seeds.extend(names.iter().map(|(_, value)| *value));
    }
}

#[allow(clippy::too_many_arguments)]
fn describe_arrivals<'calls>(
    mut prepared: PreparedMachine<'_, '_>,
    tables: &mut MachineTables,
    machines: &IdTable<MachineId, MachineTables>,
    sources: &IdTable<MachineId, MachineSources>,
    calls: impl Iterator<Item = &'calls Arrival>,
    member: bool,
    edges: &[(EdgeId, MachineId)],
    recursive: bool,
    unreached: &crate::Unreached,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<Vec<DescribedArrival>> {
    let mut descriptions = Vec::new();
    let beyond = prepared.replay_joins(tables, unreached, activity)?;
    let PreparedMachine {
        module,
        id,
        lowered,
        storage,
        references,
        graph,
        context,
        ..
    } = prepared;
    // Identify what each member's inputs hold at its physical head, before
    // inspecting the outgoing transfers in this copy of the component.
    let mut heads = Vec::new();
    if recursive && (member || !edges.is_empty()) {
        let sources = terminal_check_tables::row(sources, id, id, Construct::Machine)?;
        // A member can enter the component through an ordinary call. Its
        // own entry names the incoming storage before any call or write.
        let entry = member.then_some((lowered.entry, id));
        for (head, owner) in sources.heads.iter().copied().chain(entry) {
            let block = lowered
                .blocks
                .get((head.get() - 1) as usize)
                .filter(|block| block.id == head)
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        Construct::Block(head),
                        "recursive transfer names no member head",
                    )
                })?;
            let machine = terminal_machine(&module.machines, owner, id)?;
            let (scalars, places) = if head == lowered.entry {
                (&lowered.parameters, &lowered.structural_parameters)
            } else {
                (&block.parameters, &block.structural_parameters)
            };
            let arguments: Vec<_> = places
                .iter()
                .map(|formal| terminal_psi::StructuralArgument::whole(formal.place, formal.access))
                .collect();
            let mut fields = storage.at_join(
                references,
                tables,
                &machine.structural_parameters,
                &arguments,
                &[],
                ProgramPoint::BlockEntry(head),
                Construct::Block(head),
            )?;
            let names = machine
                .parameters
                .iter()
                .zip(scalars)
                .map(|(formal, actual)| {
                    (ScalarTerm::value(formal.id, formal.scalar_type), actual.id)
                })
                .chain(
                    fields
                        .observations()
                        .field_crossings()
                        .into_iter()
                        .filter_map(|(name, held)| match held {
                            ScalarTerm::Value { id, .. } => Some((name, id)),
                            _ => None,
                        }),
                )
                .collect::<Vec<_>>();
            heads.push((head, owner, names));
        }
    }
    let mut knowledge = crate::KnowledgeIndex::new(graph, tables)?;
    let mut seed_values = Vec::new();
    for &(edge, callee) in edges {
        let (_, actuals, structural) = storage.arrival(edge, Construct::Edge(edge))?;
        let target = terminal_machine(&module.machines, callee, id)?;
        let point = ProgramPoint::Edge(edge);
        let mut fields = storage.at_join(
            references,
            tables,
            &target.structural_parameters,
            structural,
            &[],
            point,
            Construct::Edge(edge),
        )?;
        let cases = held_cases(
            &mut fields,
            terminal_check_tables::row(machines, callee, id, Construct::Machine)?,
            &target.structural_parameters,
        )?;
        let (field_crossings, extra_seeds) = fields.observations().field_crossings_with_seeds();
        seed_arrival_values(
            &mut seed_values,
            actuals,
            &field_crossings,
            &extra_seeds,
            &heads,
        );
        let known = known_at_indexed(
            tables,
            graph,
            &mut knowledge,
            context,
            id,
            point,
            &seed_values,
        )?;
        let crossing = target
            .parameters
            .iter()
            .zip(actuals)
            .map(|(formal, actual)| (ScalarTerm::value(formal.id, formal.scalar_type), *actual))
            .collect();
        let (predicate, preserved) = describe_arrival(
            (&known, context, graph),
            (target, actuals),
            crossing,
            fields.observations(),
            field_crossings,
            &heads,
            point,
        )?;
        let predicate = with_cases(predicate, cases);
        descriptions.push(DescribedArrival {
            callee,
            predicate,
            preserved,
            unreached: Vec::new(),
        });
    }
    for site in calls {
        let callee = site.callee;
        let call = terminal_check_tables::row(
            &tables.invocations,
            site.invocation,
            id,
            Construct::Invocation(site.invocation),
        )?;
        let actuals = scalar_actuals(&call.actuals);
        let target = terminal_machine(&module.machines, callee, id)?;
        let crossing: Vec<_> = target
            .parameters
            .iter()
            .zip(&actuals)
            .map(|(formal, actual)| (ScalarTerm::value(formal.id, formal.scalar_type), *actual))
            .collect();
        let mut fields = storage.at_call(
            references,
            tables,
            &call.actuals,
            (&target.structural_parameters, Some(target.id)),
            call.site,
            Construct::Invocation(site.invocation),
        )?;
        let cases = held_cases(
            &mut fields,
            terminal_check_tables::row(machines, callee, id, Construct::Machine)?,
            &target.structural_parameters,
        )?;
        let (field_crossings, extra_seeds) = fields.observations().field_crossings_with_seeds();
        seed_arrival_values(
            &mut seed_values,
            &actuals,
            &field_crossings,
            &extra_seeds,
            &heads,
        );
        let known = known_at_indexed(
            tables,
            graph,
            &mut knowledge,
            context,
            id,
            site.before,
            &seed_values,
        )?;
        let (predicate, preserved) = describe_arrival(
            (&known, context, graph),
            (target, &actuals),
            crossing.clone(),
            fields.observations(),
            field_crossings,
            &heads,
            site.before,
        )?;
        // What the caller derives of an integer actual without holding it
        // as a fact: the interval of a sum of bounded values, of a call's
        // result, of a cast. The helper's body may need exactly that
        // (`preserved - 100` after `step(total)`), and the arrival proves
        // it like every other part of the inferred condition.
        let derived = derived(
            tables,
            graph,
            &mut knowledge,
            context,
            id,
            site.before,
            &crossing,
            &beyond,
            activity,
        )?;
        // What the helper learns of such a formal describes an operation
        // the integer rules do not reach, in the caller.
        let mut parts = derived.bounds;
        parts.extend(cases);
        parts.push(predicate);
        let predicate = joins::connective(parts, true);
        descriptions.push(DescribedArrival {
            callee,
            predicate,
            preserved,
            unreached: derived.unreached,
        });
    }
    Ok(descriptions)
}

/// The case each sum input holds at this arrival, stated of the callee's
/// formal. A helper that reads a payload needs its case the way it needs a
/// scalar's bound, and no scalar name carries it. The callee's entry names
/// the cases its body or contract can ask about (`ValueOrigin::StorageCase`
/// with no boundary call); only those can appear in its requirement. Only
/// what the caller's storage decides is stated, and every arrival still
/// proves the joined result.
fn held_cases(
    fields: &mut dyn Bindings<Error = crate::Unbound>,
    callee: &MachineTables,
    formals: &[terminal_psi::StructuralParameterDeclaration],
) -> Checked<Vec<Proposition>> {
    let mut held = Vec::new();
    for (_, row) in callee.values.iter() {
        let terminal_check_tables::values::ValueOrigin::StorageCase {
            place,
            case,
            after: None,
        } = row.origin
        else {
            continue;
        };
        let Some(formal) = formals
            .iter()
            .find(|formal| callee.roots.get(formal.place) == Some(&place))
        else {
            continue;
        };
        match fields.case(formal.place, &[], case) {
            Ok(crate::CaseAnswer::Holds(true)) => {
                held.push(Proposition::StructuralCaseMembership {
                    subject: semantic_vocabulary::StructuralCaseSubject::new(
                        formal.place,
                        Vec::new(),
                    ),
                    case,
                });
            }
            Err(crate::Unbound::Refused(refusal)) => return Err(refusal),
            Ok(_) | Err(_) => {}
        }
    }
    Ok(held)
}

fn with_cases(predicate: Proposition, mut cases: Vec<Proposition>) -> Proposition {
    if cases.is_empty() {
        return predicate;
    }
    cases.push(predicate);
    joins::connective(cases, true)
}

type PreservedInputs = (MachineId, Vec<(ScalarTerm, ScalarTerm)>);

struct DescribedArrival {
    callee: MachineId,
    predicate: Proposition,
    preserved: Option<PreservedInputs>,
    unreached: Vec<ValueId>,
}

fn record_arrivals(
    descriptions: Vec<DescribedArrival>,
    incoming: &mut IdTable<MachineId, Vec<Proposition>>,
    unreached: &mut crate::Unreached,
    mut transfers: Option<&mut recursive::Transfers>,
) -> Checked<()> {
    for arrival in descriptions {
        let rows = machine_row_mut(incoming, arrival.callee, arrival.callee)?;
        if let Some((owner, preserved)) = arrival.preserved {
            transfers
                .as_deref_mut()
                .expect("recursive heads carry transfers")
                .insert(owner, arrival.callee, rows.len(), preserved);
        }
        rows.push(arrival.predicate);
        for formal in arrival.unreached {
            unreached.mark_formal(arrival.callee, formal);
        }
    }
    Ok(())
}

/// What one arrival's caller knows of the callee's inputs: its scalar
/// formals (`scalars`) and, like them, the record fields that cross, so a
/// field the caller overwrote keeps its name beside the field its value was
/// read from. A recursive component also preserves the arrival's names.
fn describe_arrival<'s, 'a>(
    (known, context, graph): (&'s crate::known::Known<'s>, &'s PropositionContext, &Graph),
    (target, actuals): (&'s TerminalMachine, &'s [ValueId]),
    crossing: Vec<(ScalarTerm, ValueId)>,
    fields: crate::places::CallObservations<'s, 'a>,
    field_crossings: Vec<(ScalarTerm, ScalarTerm)>,
    heads: &[(BlockId, MachineId, Vec<(ScalarTerm, ValueId)>)],
    point: ProgramPoint,
) -> Checked<(Proposition, Option<PreservedInputs>)> {
    let mut crossings = crossing
        .into_iter()
        .map(|(formal, id)| {
            let value = ScalarTerm::value(id, formal.scalar_type());
            (formal, value)
        })
        .collect::<Vec<_>>();
    crossings.extend(field_crossings);
    let mut bindings = InputBindings {
        actuals,
        target,
        denotation: crate::known::TransportInputs::new(known.equations.len()),
        known,
        context,
        fields,
        equal: None,
    };
    let predicate = describe(known, context, &crossings, &mut bindings);
    let preserved = preserve(graph, heads, point, &mut bindings)?;
    Ok((predicate, preserved))
}

fn preserve(
    graph: &Graph,
    heads: &[(BlockId, MachineId, Vec<(ScalarTerm, ValueId)>)],
    point: ProgramPoint,
    bindings: &mut InputBindings<'_, '_>,
) -> Checked<Option<PreservedInputs>> {
    let mut source = None;
    for (head, owner, names) in heads {
        let head = ProgramPoint::BlockEntry(*head);
        if graph.dominates(head, point)?
            && match source {
                Some((previous, _, _)) => graph.dominates(previous, head)?,
                None => true,
            }
        {
            source = Some((head, *owner, names));
        }
    }
    if let Some((_, owner, names)) = source {
        let mut preserved = Vec::new();
        for (name, value) in names {
            if let Ok(next) = bindings.value(*value, name.scalar_type()) {
                preserved.push((name.clone(), next));
            }
        }
        return Ok(Some((owner, preserved)));
    }
    Ok(None)
}
