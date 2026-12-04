//! Join predicate preparation, candidate inference, argument bounds, and arrival goals.

use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, ObligationId, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};
use terminal_check_tables::values::Justification;
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, NumericId, ProgramPoint, RefusalReason,
};
use terminal_psi::{ScalarBlockInvariant, TerminalMachine};

use super::JoinPlan;
use super::description::{DominanceRowIndex, describe};
use super::scope::{arrival, connective, joined_predicate, predicate_row, rename};
use crate::arrivals::{self, block};
use crate::graph::Graph;
use crate::{push_knowledge, refusal};

/// The declared and inferred predicates available at block entries. Both
/// ordinary discharge and private-input inference prepare the same rows;
/// `check` verifies their arrivals before downstream obligations use them.
#[allow(clippy::too_many_arguments)]
pub(super) fn prepare<'a>(
    plan: &JoinPlan,
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &mut MachineTables,
    graph: &Graph,
    context: &PropositionContext,
    invariants: &[ScalarBlockInvariant],
    storage: &crate::places::Storage<'a>,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<Vec<(BlockId, Proposition)>> {
    let mut declared = Vec::new();
    for invariant in invariants.iter().filter(|row| row.machine == id) {
        arrivals::admit(id, lowered, tables, invariant, graph)?;
        let header = block(lowered, invariant.header).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Block(invariant.header),
                "block predicate has no header",
            )
        })?;
        let arguments = header
            .structural_parameters
            .iter()
            .map(|formal| terminal_psi::StructuralArgument::whole(formal.place, formal.access))
            .collect::<Vec<_>>();
        let premises = crate::storage_conjuncts(
            &invariant.predicate,
            &mut storage.at_join(
                references,
                tables,
                &header.structural_parameters,
                &arguments,
                &[],
                ProgramPoint::BlockEntry(header.id),
                Construct::Block(header.id),
            )?,
            |_| None,
        )
        .map_err(|error| error.refusal(id, Construct::Block(header.id)))?;
        let predicate = connective(premises, true);
        push_knowledge(
            tables,
            predicate.clone(),
            ProgramPoint::BlockEntry(invariant.header),
            Justification::BlockInvariant {
                block: invariant.header,
            },
        );
        declared.push((invariant.header, predicate));
    }
    infer(
        plan, lowered, id, tables, graph, context, storage, references, activity,
    )?;
    Ok(declared)
}

/// Records an inferred scalar join predicate as `BlockInvariant` knowledge
/// at its entry. `check` must run before any other obligation reads it. A
/// declared predicate keeps its own scope and gains incoming facts expressed
/// in that scope.
#[allow(clippy::too_many_arguments)]
fn infer<'a>(
    plan: &JoinPlan,
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &mut MachineTables,
    graph: &Graph,
    context: &PropositionContext,
    storage: &crate::places::Storage<'a>,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    let mut dom_index: Option<DominanceRowIndex> = None;
    let mut dominating_rows = Vec::new();
    for candidate in &plan.candidates {
        let join = &lowered.blocks[candidate.position];
        let snapshots = &candidate.snapshots;
        let byte_predicates = storage.byte_arrival_predicates(join)?;
        if join.parameters.is_empty() && snapshots.is_empty() && byte_predicates.is_empty() {
            continue;
        }
        let declared = predicate_row(tables, join.id);
        let declared_is_truth = declared.is_some_and(|row| {
            tables
                .knowledge
                .get(row)
                .and_then(|k| tables.propositions.get(k.proposition))
                .as_ref()
                == Some(&Proposition::Truth)
        });
        let dominating_facts = (declared.is_none() || !candidate.cyclic).then_some(graph);
        // A qualification edge (declaring Truth) with a single forward arrival
        // binds its supplied values even inside a larger loop, without
        // republishing dominating facts across declared loop states.
        let binding_scope = dominating_facts
            .or_else(|| (declared_is_truth && candidate.edges.len() == 1).then_some(graph));
        let skip = candidate.skip;
        let has_int_params = !skip
            && join
                .parameters
                .iter()
                .any(|parameter| matches!(parameter.scalar_type, ScalarType::Integer(_)));
        let incoming = &plan.incoming[candidate.edges.clone()];
        // A read at the top of the join whose place the arrivals leave with
        // different contents has no equation of its own. Each arrival then
        // states which value the read sees on it, as it does for a parameter.
        let mut entry_reads = Vec::new();
        if !skip && !candidate.cyclic && incoming.len() >= 2 {
            for read in storage.entry_reads(join)? {
                if storage
                    .read_equation(references, tables, &join.operations[read.position])?
                    .is_none()
                {
                    entry_reads.push(read);
                }
            }
        }
        let entry_read_values: Vec<ValueId> = entry_reads.iter().map(|read| read.value).collect();
        if !skip && !incoming.is_empty() && dom_index.is_none() {
            dom_index = Some(DominanceRowIndex::new(graph, tables)?);
        }
        let mut knowledge = if has_int_params && !incoming.is_empty() {
            Some(crate::KnowledgeIndex::new(graph, tables)?)
        } else {
            None
        };
        let mut precomputed_bounds = if let Some(knowledge) = &mut knowledge
            && worker_budget::current_workers() > 1
            && activity.has_constant_search_budget()
        {
            let int_params: Vec<(usize, ValueId, semantic_vocabulary::IntegerType)> = join
                .parameters
                .iter()
                .enumerate()
                .filter_map(|(pos, parameter)| match parameter.scalar_type {
                    ScalarType::Integer(integer) => Some((pos, parameter.id, integer)),
                    _ => None,
                })
                .collect();
            if incoming.len().saturating_mul(int_params.len()) >= 2 {
                use rayon::prelude::*;
                let mut edge_known = Vec::with_capacity(incoming.len());
                let mut jobs = Vec::with_capacity(incoming.len() * int_params.len());
                for (edge_idx, &(edge, source)) in incoming.iter().enumerate() {
                    let (_, arguments) = arrival(&lowered.blocks[source].terminator, edge)
                        .expect("the prepared arrival belongs to this body");
                    let int_args: Vec<ValueId> = int_params
                        .iter()
                        .map(|&(pos, _, _)| arguments[pos])
                        .collect();
                    let known = knowledge
                        .narrowed_for_values(
                            graph,
                            tables,
                            id,
                            Construct::Edge(edge),
                            ProgramPoint::Edge(edge),
                            &int_args,
                        )
                        .ok();
                    if known.is_some() {
                        for &(pos, param_id, integer) in &int_params {
                            jobs.push((edge_idx, param_id, arguments[pos], integer));
                        }
                    }
                    edge_known.push(known);
                }
                let mut done: Vec<_> = jobs
                    .into_par_iter()
                    .with_max_len(1)
                    .map(|(edge_idx, param_id, arg_id, integer)| {
                        let known = edge_known[edge_idx].as_ref().expect("queued with Some");
                        let mut local_activity = activity.continuation();
                        let mut prover = crate::prove::Prover::new(
                            context,
                            &known.assumptions,
                            &known.axioms,
                            &tables.values,
                            &mut local_activity,
                        );
                        let (lower, upper) = prover.literal_bounds(arg_id);
                        (edge_idx, param_id, integer, lower, upper, local_activity)
                    })
                    .collect();
                for (_, _, _, _, _, local_activity) in &mut done {
                    activity.record_continuation_work(local_activity);
                }
                let mut all_bounds = vec![Vec::new(); incoming.len()];
                for (edge_idx, param_id, integer, lower, upper, local_activity) in done {
                    activity.finish_continuation(local_activity);
                    let subject = ScalarTerm::value(param_id, ScalarType::Integer(integer));
                    let literal = |value| ScalarTerm::Integer {
                        scalar_type: integer,
                        value,
                    };
                    if let Some(lower) = lower {
                        all_bounds[edge_idx]
                            .push(Proposition::LessOrEqual(literal(lower), subject.clone()));
                    }
                    if let Some(upper) = upper {
                        all_bounds[edge_idx]
                            .push(Proposition::LessOrEqual(subject, literal(upper)));
                    }
                }
                Some(all_bounds)
            } else {
                None
            }
        } else {
            None
        };
        let mut disjuncts = Vec::new();
        for (edge_idx, &(edge, source)) in incoming.iter().enumerate() {
            let (_, arguments) = arrival(&lowered.blocks[source].terminator, edge)
                .expect("the prepared arrival belongs to this body");
            let at_edge = ProgramPoint::Edge(edge);
            // A later backedge or dispatch arm discards the whole predicate.
            // Keep validating the preceding snapshot arrivals even in that case,
            // without spending work building a disjunct that will be discarded.
            let mut snapshot_bindings = Vec::new();
            if !snapshots.is_empty() || !entry_reads.is_empty() {
                let concerns = Construct::Edge(edge);
                let (target, _, structural) = storage.arrival(edge, concerns)?;
                if target != join.id || arguments.len() != join.parameters.len() {
                    return Err(refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        concerns,
                        "a snapshot arrival differs from its destination telescope",
                    ));
                }
                let renaming = join
                    .parameters
                    .iter()
                    .zip(arguments)
                    .map(|(formal, actual)| (formal.id, *actual))
                    .collect::<Vec<_>>();
                let mut inputs = storage.at_join(
                    references,
                    tables,
                    &join.structural_parameters,
                    structural,
                    &renaming,
                    at_edge,
                    concerns,
                )?;
                for &(value, scalar_type) in snapshots {
                    match crate::Bindings::value(&mut inputs, value, scalar_type) {
                        Ok(actual) => snapshot_bindings.push(Proposition::Equal(
                            ScalarTerm::value(value, scalar_type),
                            actual,
                        )),
                        Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                        Err(crate::Unbound::Refused(refused)) => return Err(refused),
                    }
                }
                // Cleanup on the edge can write after the edge's own point,
                // so such an edge says nothing about what the join reads.
                if !storage.edge_cleanup_writes(edge) {
                    for read in &entry_reads {
                        match inputs.entry_read(read) {
                            Ok(actual) => snapshot_bindings.push(Proposition::Equal(
                                ScalarTerm::value(read.value, read.scalar_type),
                                actual,
                            )),
                            Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                            Err(crate::Unbound::Refused(refused)) => return Err(refused),
                        }
                    }
                }
            }
            if skip {
                continue;
            }
            let bounds = if let Some(all_bounds) = &mut precomputed_bounds {
                std::mem::take(&mut all_bounds[edge_idx])
            } else if let Some(knowledge) = &mut knowledge {
                argument_bounds(
                    id, tables, graph, knowledge, context, join, edge, at_edge, arguments, activity,
                )
            } else {
                Vec::new()
            };
            disjuncts.push(describe(
                lowered,
                id,
                tables,
                graph,
                dom_index
                    .as_mut()
                    .expect("dominance index built for non-skipped incoming edges"),
                &mut dominating_rows,
                context,
                join,
                at_edge,
                dominating_facts,
                binding_scope,
                arguments,
                snapshot_bindings,
                &entry_read_values,
                bounds,
            )?);
        }
        let predicate = if skip || disjuncts.is_empty() {
            if !candidate.recurrence {
                continue;
            }
            let Some(candidate) = recurrence_input_invariant(lowered, join) else {
                continue;
            };
            candidate
        } else {
            // Qualifications are conclusions at the destination. The arrival
            // obligation checks them on their actual incoming values.
            connective(
                std::iter::once(joined_predicate(disjuncts))
                    .chain(byte_predicates)
                    .collect(),
                true,
            )
        };
        if predicate != Proposition::Truth {
            if let Some(row) = declared {
                let previous = tables
                    .knowledge
                    .get(row)
                    .map(|row| row.proposition)
                    .and_then(|proposition| tables.propositions.get(proposition))
                    .ok_or_else(|| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            id,
                            Construct::Block(join.id),
                            "a declared block predicate has no proposition",
                        )
                    })?;
                let fitted = fit_inferred_predicate(Some(&previous), predicate);
                if fitted != Proposition::Truth {
                    let strengthened = connective(vec![previous, fitted], true);
                    let id = tables.propositions.intern(strengthened);
                    tables
                        .knowledge
                        .get_mut(row)
                        .expect("read the knowledge row above")
                        .proposition = id;
                }
            } else {
                let predicate = fit_inferred_predicate(None, predicate);
                if predicate != Proposition::Truth {
                    push_knowledge(
                        tables,
                        predicate,
                        ProgramPoint::BlockEntry(join.id),
                        Justification::BlockInvariant { block: join.id },
                    );
                    if let Some(index) = &mut dom_index
                        && let Some(row_id) = KnowledgeId::new(tables.knowledge.len() as u64)
                    {
                        index.push_block_entry(join.id, row_id);
                    }
                }
            }
        }
    }
    Ok(())
}

/// Keep only the part of an inferred join predicate that fits within the proof
/// kernel's predicate evaluation budget alongside any authored `base`
/// invariant. Nobody authored the inferred conjuncts, so omitting an oversized
/// disjunction only weakens the inferred invariant; `base` itself is never
/// altered.
pub(crate) fn fit_inferred_predicate(
    base: Option<&Proposition>,
    inferred: Proposition,
) -> Proposition {
    if inferred == Proposition::Truth {
        return inferred;
    }
    let within_budget = |candidate: &Proposition| match base {
        Some(declared) => {
            // Mirror `connective(vec![previous, fitted], true)` in flattened form.
            let combined = connective(vec![declared.clone(), candidate.clone()], true);
            proof_admission::check_predicate_evaluation_size(std::iter::once(&combined)).is_ok()
        }
        None => {
            proof_admission::check_predicate_evaluation_size(std::iter::once(candidate)).is_ok()
        }
    };
    if within_budget(&inferred) {
        return inferred;
    }
    if let Some(declared) = base
        && proof_admission::check_predicate_evaluation_size(std::iter::once(declared)).is_err()
    {
        return Proposition::Truth;
    }
    let mut common = Vec::new();
    let mut disjunctions = Vec::new();
    let mut pending = vec![inferred];
    while let Some(mut part) = pending.pop() {
        match &mut part {
            Proposition::Conjunction(parts) => {
                pending.extend(std::mem::take(parts).into_iter().rev())
            }
            Proposition::Truth => {}
            Proposition::Disjunction(_) => disjunctions.push(part),
            _ => common.push(part),
        }
    }
    // Budget check for a slice of conjuncts plus two sentinel nodes to account
    // for the outer `Conjunction` wrapper(s).
    let slack = [Proposition::Truth, Proposition::Truth];
    let slice_fits = |items: &[Proposition]| {
        proof_admission::check_predicate_evaluation_size(
            base.into_iter().chain(items.iter()).chain(slack.iter()),
        )
        .is_ok()
    };
    // Common non-disjunction facts are shared by every arrival; test them
    // together first so an oversized disjunction is dropped in one pass.
    let mut kept = if !common.is_empty() && slice_fits(&common) {
        common
    } else {
        let mut selected = Vec::new();
        for part in common {
            selected.push(part);
            if !slice_fits(&selected) {
                selected.pop();
            }
        }
        selected
    };
    for disj in disjunctions {
        kept.push(disj);
        if !slice_fits(&kept) {
            kept.pop();
        }
    }
    // Verify exact final shape (including depth after wrapping in `Conjunction`).
    while !kept.is_empty() {
        let candidate = connective(kept.clone(), true);
        if within_budget(&candidate) {
            return candidate;
        }
        kept.pop();
    }
    Proposition::Truth
}

/// A tail call can change each input while preserving the expression on the
/// input side of a return guarantee. Propose that equality on the recursive
/// head. Its initial binding and every recursive arrival must prove it.
fn recurrence_input_invariant(
    machine: &TerminalMachine,
    head: &terminal_psi::Block,
) -> Option<Proposition> {
    machine.ranked_scc.as_ref()?;
    let terminal_psi::Terminator::Jump {
        target, arguments, ..
    } = &machine.block(&machine.entry)?.terminator
    else {
        return None;
    };
    if *target != head.id || arguments.len() != head.parameters.len() {
        return None;
    }
    let mut candidates = Vec::new();
    // A loop-invariant scalar parameter (entry passes machine formal `m`, every
    // other incoming edge forwards the head parameter `p` unchanged or passes
    // `m` again) preserves `p == m`, allowing `ensures` clauses that reference
    // `m` to discharge at loop exits. A const generic arrives the second way:
    // the body names the invocation's value, so a head clause over `p` bounds
    // an array whose extent is `m`. Every arrival still proves the equality
    // via the kernel.
    for (pos, (param, &entry_arg)) in head.parameters.iter().zip(arguments).enumerate() {
        let forwarded_everywhere = machine.blocks.iter().all(|block| match &block.terminator {
            terminal_psi::Terminator::Jump {
                target: dst,
                arguments: args,
                ..
            } if *dst == head.id && block.id != machine.entry => {
                args.get(pos) == Some(&param.id) || args.get(pos) == Some(&entry_arg)
            }
            terminal_psi::Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => [when_true, when_false].into_iter().all(|succ| {
                succ.target != head.id
                    || block.id == machine.entry
                    || succ.arguments.get(pos) == Some(&param.id)
                    || succ.arguments.get(pos) == Some(&entry_arg)
            }),
            _ => true,
        });
        if forwarded_everywhere && param.id != entry_arg {
            candidates.push(Proposition::Equal(
                ScalarTerm::value(param.id, param.scalar_type),
                ScalarTerm::value(entry_arg, param.scalar_type),
            ));
        }
    }
    for clause in &machine.ensures {
        // A contract call retains its argument-formation terms as the
        // premise of an implication. Its conclusion can suggest an invariant:
        // entry and every backedge must still establish the candidate.
        let mut candidate = &clause.proposition;
        while let Proposition::Implication {
            premise,
            conclusion,
        } = candidate
        {
            let terms = match premise.as_ref() {
                Proposition::Conjunction(terms) => terms.as_slice(),
                term => std::slice::from_ref(term),
            };
            if !terms
                .iter()
                .all(|term| matches!(term, Proposition::Equal(a, b) if a == b))
            {
                break;
            }
            candidate = conclusion;
        }
        let Proposition::Equal(left, right) = candidate else {
            continue;
        };
        for side in [left, right] {
            if side.scalar_type().as_integer().is_none() {
                continue;
            }
            let mut pending = vec![side];
            let mut closed = true;
            while let Some(term) = pending.pop() {
                match term {
                    ScalarTerm::Value { .. } | semantic_vocabulary::scalar_integer_literal!() => {}
                    ScalarTerm::WrappingIntegerAdd { left, right, .. }
                    | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
                    | ScalarTerm::WrappingIntegerMultiply { left, right, .. }
                    | ScalarTerm::ExactIntegerAdd { left, right, .. }
                    | ScalarTerm::ExactIntegerSubtract { left, right, .. }
                    | ScalarTerm::ExactIntegerMultiply { left, right, .. } => {
                        pending.push(left);
                        pending.push(right);
                    }
                    _ => {
                        closed = false;
                        break;
                    }
                }
            }
            if !closed {
                continue;
            }
            let mut current = side.clone();
            let mut bound = true;
            current.remap_value_ids(|v| {
                if let Some(pos) = arguments.iter().position(|a| *a == v) {
                    head.parameters[pos].id
                } else {
                    bound = false;
                    v
                }
            });
            if bound && current != *side {
                candidates.push(Proposition::Equal(current, side.clone()));
            }
        }
    }
    (!candidates.is_empty()).then(|| connective(candidates, true))
}

/// The literal range of each integer argument an arrival passes, stated on
/// the destination parameter it binds. The parameter's equation keeps the
/// argument's definition, but a definition the integer rules bound only
/// through its own result equations, such as `(x & 32) as u8 as u64`, says
/// nothing once it is unfolded into a block assumption: an assumption is no
/// operation axiom, so neither the mask's endpoint step nor the cast's bound
/// transport can cite it. The arrival still has those axioms, so its range is
/// found there, by the prover the arrival obligation itself is decided with,
/// and crosses as an inclusive range conjunct ("Inclusive integer ranges are
/// ordinary conjunction predicates in this same roster", control_flow.md).
/// Every arrival proves it again with the rest of the predicate. A bound that
/// is only the carrier's, or an arrival whose hypotheses cannot be read, adds
/// nothing.
#[allow(clippy::too_many_arguments)]
fn argument_bounds(
    id: MachineId,
    tables: &MachineTables,
    graph: &Graph,
    knowledge: &mut crate::KnowledgeIndex<'_>,
    context: &PropositionContext,
    join: &terminal_psi::Block,
    edge: EdgeId,
    at_edge: ProgramPoint,
    arguments: &[ValueId],
    activity: &mut crate::ProofSearchActivity,
) -> Vec<Proposition> {
    let mut bounds = Vec::new();
    let int_args: Vec<ValueId> = join
        .parameters
        .iter()
        .zip(arguments)
        .filter_map(|(parameter, &argument)| {
            matches!(parameter.scalar_type, ScalarType::Integer(_)).then_some(argument)
        })
        .collect();
    if int_args.is_empty() {
        return bounds;
    }
    let Ok(known) =
        knowledge.narrowed_for_values(graph, tables, id, Construct::Edge(edge), at_edge, &int_args)
    else {
        return bounds;
    };
    let mut prover = crate::prove::Prover::new(
        context,
        &known.assumptions,
        &known.axioms,
        &tables.values,
        activity,
    );
    for (parameter, argument) in join.parameters.iter().zip(arguments) {
        let ScalarType::Integer(integer) = parameter.scalar_type else {
            continue;
        };
        let subject = ScalarTerm::value(parameter.id, parameter.scalar_type);
        let literal = |value| ScalarTerm::Integer {
            scalar_type: integer,
            value,
        };
        let (lower, upper) = prover.literal_bounds(*argument);
        if let Some(lower) = lower {
            bounds.push(Proposition::LessOrEqual(literal(lower), subject.clone()));
        }
        if let Some(upper) = upper {
            bounds.push(Proposition::LessOrEqual(subject, literal(upper)));
        }
    }
    bounds
}

/// The goal of `ArrivalInvariant { edge }`: its destination's predicate with
/// each parameter replaced by the argument this edge passes. `Truth` when the
/// destination has no predicate.
#[allow(clippy::too_many_arguments)]
pub(crate) fn arrival_goal<'a>(
    lowered: &TerminalMachine,
    id: MachineId,
    obligation: ObligationId,
    edge: EdgeId,
    tables: &MachineTables,
    storage: &crate::places::Storage<'a>,
    invariants: &[ScalarBlockInvariant],
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
) -> Checked<Proposition> {
    let concerns = Construct::Obligation(obligation);
    let (target, arguments, structural) = storage.arrival(edge, concerns)?;
    let Some(row) = predicate_row(tables, target) else {
        return Ok(Proposition::Truth);
    };
    let predicate = tables
        .knowledge
        .get(row)
        .and_then(|row| tables.propositions.get(row.proposition))
        .ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                concerns,
                "a join predicate row has no proposition",
            )
        })?;
    let join = block(lowered, target).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "the arrival enters a block past the end",
        )
    })?;
    if join.parameters.len() != arguments.len() {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "the arrival's arguments do not match the join's parameters",
        ));
    }
    let erased_arguments = storage.arrival_erased(edge, concerns)?;
    if join.erased_scalar_formals.len() != erased_arguments.len() {
        return Err(refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "the arrival's erased arguments do not match the join's erased formals",
        ));
    }
    let erased_bindings = join
        .erased_scalar_formals
        .iter()
        .zip(erased_arguments)
        .map(|(formal, term)| match term {
            ScalarTerm::Value { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::DeclarationApplication { .. } => Ok((formal.id, term.clone())),
            _ => Err(refusal(
                RefusalReason::Unsupported,
                id,
                concerns,
                "erased arrival actual outside values, literals, and declaration applications",
            )),
        })
        .collect::<Checked<Vec<_>>>()?;
    let renaming: Vec<(ValueId, ValueId)> = join
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .zip(arguments.iter().copied())
        .collect();
    // An inferred predicate may name a read at the top of the join. On this
    // edge that name stands for what the read's place holds here. Cleanup on
    // the edge can still write the place, and then the name stands for nothing.
    let mut entry_reads = Vec::new();
    for read in storage.entry_reads(join)? {
        if predicate.any_value_id(|value| value == read.value) {
            entry_reads.push(read);
        }
    }
    let observable = !storage.edge_cleanup_writes(edge);
    let mut bindings = storage
        .at_join(
            references,
            tables,
            &join.structural_parameters,
            structural,
            &renaming,
            ProgramPoint::Edge(edge),
            concerns,
        )?
        .reading(&entry_reads, observable);
    let explain = |error: crate::Unbound| {
        let mut refused = error.refusal(id, concerns);
        refused.detail = format!(
            "arrival edge {} into block {}: {}",
            edge.get(),
            target.get(),
            refused.detail
        );
        refused
    };
    let stated = if erased_bindings.is_empty() {
        crate::substitute_goal(&predicate, &mut bindings).map_err(explain)?
    } else {
        let mut with_erased = crate::discharge::ErasedTerms {
            terms: &erased_bindings,
            runtime: &mut bindings,
        };
        crate::substitute_goal(&predicate, &mut with_erased).map_err(explain)?
    };
    // The original contract remains an arrival goal after its header's
    // storage observations have been stated over exact logical values.
    let original = invariants
        .iter()
        .find(|row| row.machine == id && row.header == target);
    if let Some(original) = original {
        // The entry-to-head transfer can forward a whole requirement even
        // when no scalar read names one of its fields. On any changed input,
        // the ordinary binders must reestablish the contract at this edge.
        let forwarded = if erased_bindings.is_empty()
            && structural.iter().all(|actual| {
                actual.path.is_empty()
                    && lowered
                        .signature_structural_parameter(actual.place)
                        .is_some()
            })
            && bindings.preserves_entry_storage(edge)?
        {
            let roots = join
                .structural_parameters
                .iter()
                .zip(structural)
                .map(|(formal, actual)| (formal.place, (actual.place, Vec::new())))
                .collect();
            let incoming =
                terminal_semantics::substitution::substitute_proposition_structural_places(
                    &rename(&original.predicate, &renaming),
                    &roots,
                )
                .map_err(|detail| refusal(RefusalReason::Unsupported, id, concerns, detail))?;
            lowered
                .contract
                .requires
                .contains(&incoming)
                .then_some(incoming)
        } else {
            None
        };
        let original = match forwarded {
            Some(incoming) => connective(
                crate::entry_snapshot_conjuncts(
                    &incoming,
                    &mut storage.at_entry(references, tables),
                )
                .map_err(explain)?,
                true,
            ),
            None if erased_bindings.is_empty() => {
                crate::substitute_goal(&original.predicate, &mut bindings).map_err(explain)?
            }
            None => {
                let mut with_erased = crate::discharge::ErasedTerms {
                    terms: &erased_bindings,
                    runtime: &mut bindings,
                };
                crate::substitute_goal(&original.predicate, &mut with_erased).map_err(explain)?
            }
        };
        Ok(connective(vec![stated, original], true))
    } else {
        Ok(stated)
    }
}
