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

/// Prepares declared and inferred block-entry predicates for both normal checking
/// and private-input inference; `check` verifies every arrival before downstream use.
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

/// Records inferred scalar join predicates as `BlockInvariant` knowledge at block
/// entries. `check` verifies arrivals first; declared predicates keep their scope.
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
    let mut monotonic_bounds_by_block = if !lowered.ensures.is_empty()
        && plan.candidates.iter().any(|candidate| candidate.cyclic)
    {
        monotonic_input_bounds(lowered, tables, graph, plan)?
    } else {
        Vec::new()
    };
    for candidate in &plan.candidates {
        let join = &lowered.blocks[candidate.position];
        let snapshots = &candidate.snapshots;
        let byte_predicates = storage.byte_arrival_predicates(join)?;
        let view_extents =
            forwarded_view_extents(storage.module(), lowered, tables, join, snapshots);
        let monotonic_bounds = monotonic_bounds_by_block
            .get_mut(candidate.position)
            .map(std::mem::take)
            .unwrap_or_default();
        if join.parameters.is_empty()
            && snapshots.is_empty()
            && byte_predicates.is_empty()
            && view_extents.is_empty()
            && monotonic_bounds.is_empty()
        {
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
        // Single-arrival qualification edges (declaring Truth) still bind supplied values
        // inside outer loops without copying dominating facts across declared loop states.
        let binding_scope = dominating_facts
            .or_else(|| (declared_is_truth && candidate.edges.len() == 1).then_some(graph));
        let skip = candidate.skip;
        let has_int_params = !skip
            && join
                .parameters
                .iter()
                .any(|parameter| matches!(parameter.scalar_type, ScalarType::Integer(_)));
        let incoming = &plan.incoming[candidate.edges.clone()];
        // Top-of-join reads whose place differs across arrivals have no equation of their own;
        // each arrival binds what the read sees, just like a block parameter.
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
            // Even when a later backedge or dispatch drops the predicate, still validate
            // snapshot arrivals without building unused disjuncts.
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
                // Edge cleanup can write after the edge point, invalidating entry-read bindings.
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
            let recurrence = candidate
                .recurrence
                .then(|| recurrence_input_invariant(lowered, join))
                .flatten();
            if recurrence.is_none() && view_extents.is_empty() && monotonic_bounds.is_empty() {
                continue;
            }
            connective(
                recurrence
                    .into_iter()
                    .chain(view_extents)
                    .chain(monotonic_bounds)
                    .collect(),
                true,
            )
        } else {
            // Append byte predicates, forwarded view lengths, and monotonic
            // input bounds as destination conclusions checked on each arrival.
            connective(
                std::iter::once(joined_predicate(disjuncts))
                    .chain(byte_predicates)
                    .chain(view_extents)
                    .chain(monotonic_bounds)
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

/// Trims an inferred join predicate to fit the kernel's evaluation budget alongside
/// any written `base` invariant. Dropping oversized inferred parts only weakens it;
/// `base` is never changed.
pub(crate) fn fit_inferred_predicate(
    base: Option<&Proposition>,
    inferred: Proposition,
) -> Proposition {
    if inferred == Proposition::Truth {
        return inferred;
    }
    let within_budget = |candidate: &Proposition| match base {
        Some(declared) => {
            // Match `connective(vec![previous, fitted], true)` in flattened form.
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
    // Include two sentinel nodes for the outer `Conjunction` wrapper(s).
    let slack = [Proposition::Truth, Proposition::Truth];
    let slice_fits = |items: &[Proposition]| {
        proof_admission::check_predicate_evaluation_size(
            base.into_iter().chain(items.iter()).chain(slack.iter()),
        )
        .is_ok()
    };
    // Test shared non-disjunction facts together first so oversized disjunctions drop cleanly.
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
    // Verify exact final size and depth after wrapping in `Conjunction`.
    while !kept.is_empty() {
        let candidate = connective(kept.clone(), true);
        if within_budget(&candidate) {
            return candidate;
        }
        kept.pop();
    }
    Proposition::Truth
}

/// A borrowed slice that a loop passes along whole keeps the length it entered
/// with. Each state of the loop receives the slice as its own block parameter,
/// and a backedge may pass another state's parameter rather than its own, so
/// trace every arrival back to the machine's formal. When all arrivals of a
/// parameter lead to one formal, propose `len(parameter) == len(formal)`, so an
/// exit `ensures` over the formal's length can use a bound stated over the
/// parameter. Every arrival still proves the equation before the block may
/// assume it.
fn forwarded_view_extents(
    module: &terminal_psi::TerminalModule,
    machine: &TerminalMachine,
    tables: &MachineTables,
    join: &terminal_psi::Block,
    snapshots: &[(ValueId, ScalarType)],
) -> Vec<Proposition> {
    use semantic_vocabulary::PlaceId;
    // Places are dense per machine, so rows are indexed by place.
    let slot = |place: PlaceId| {
        usize::try_from(place.get().checked_sub(1)?)
            .ok()
            .filter(|at| *at < machine.structural_places.len())
    };
    let is_view = |ty| {
        module.structural_type(ty).is_some_and(|ty| {
            matches!(
                ty.shape,
                terminal_psi::StructuralTypeShape::ElementView { .. }
                    | terminal_psi::StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                            | terminal_psi::ByteSequenceCarrier::BoundedView {
                                access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                                ..
                            }
                    )
            )
        })
    };
    if !join
        .structural_parameters
        .iter()
        .any(|param| is_view(param.structural_type))
    {
        return Vec::new();
    }
    // Every view-typed block parameter, with the places its arrivals pass.
    let mut arrivals: Vec<Option<Vec<Option<PlaceId>>>> =
        vec![None; machine.structural_places.len()];
    for block in &machine.blocks {
        for param in &block.structural_parameters {
            if is_view(param.structural_type)
                && let Some(at) = slot(param.place)
            {
                arrivals[at] = Some(Vec::new());
            }
        }
    }
    // A whole copy of a view descriptor names the same window, so it keeps
    // the length of its source.
    for block in &machine.blocks {
        for operation in &block.operations {
            if let terminal_psi::OperationKind::StructuralLeafCopy { source, path } =
                &operation.kind
                && let Some(result) = operation.result.as_structural()
                && is_view(result.structural_type)
                && let Some(at) = slot(result.place)
            {
                arrivals[at]
                    .get_or_insert_with(Vec::new)
                    .push(path.is_empty().then_some(*source));
            }
        }
    }
    for block in &machine.blocks {
        let mut record = |target: semantic_vocabulary::BlockId,
                          actuals: &[terminal_psi::StructuralArgument]| {
            let Some(destination) = machine.block(&target) else {
                return;
            };
            for (param, actual) in destination.structural_parameters.iter().zip(actuals) {
                if let Some(rows) = slot(param.place).and_then(|at| arrivals[at].as_mut()) {
                    rows.push(actual.path.is_empty().then_some(actual.place));
                }
            }
            for param in destination.structural_parameters.iter().skip(actuals.len()) {
                if let Some(rows) = slot(param.place).and_then(|at| arrivals[at].as_mut()) {
                    rows.push(None);
                }
            }
        };
        match &block.terminator {
            terminal_psi::Terminator::Jump {
                target,
                structural_arguments,
                ..
            } => record(*target, structural_arguments),
            terminal_psi::Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                record(when_true.target, &when_true.structural_arguments);
                record(when_false.target, &when_false.structural_arguments);
            }
            _ => {}
        }
    }
    // Optimistic fixpoint: a parameter keeps the one formal all of its known
    // arrivals lead to; any whole-place mismatch, projection or unknown
    // source removes it.
    #[derive(Clone, Copy, PartialEq)]
    enum Root {
        Unknown,
        Formal(PlaceId),
        None,
    }
    let mut roots: Vec<Option<Root>> = arrivals
        .iter()
        .map(|rows| rows.as_ref().map(|_| Root::Unknown))
        .collect();
    loop {
        let mut changed = false;
        for (place, rows) in arrivals.iter().enumerate() {
            let Some(rows) = rows else {
                continue;
            };
            let mut found = Root::Unknown;
            for row in rows {
                let source = match row {
                    None => Root::None,
                    Some(actual) => match slot(*actual).and_then(|at| roots[at]) {
                        Some(root) => root,
                        None if machine.signature_structural_parameter(*actual).is_some() => {
                            Root::Formal(*actual)
                        }
                        None => Root::None,
                    },
                };
                found = match (found, source) {
                    (_, Root::None) | (Root::None, _) => Root::None,
                    (current, Root::Unknown) => current,
                    (Root::Unknown, formal) => formal,
                    (Root::Formal(left), Root::Formal(right)) if left == right => found,
                    _ => Root::None,
                };
            }
            if rows.is_empty() {
                found = Root::None;
            }
            if roots[place] != Some(found) {
                roots[place] = Some(found);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // The parameter's length is named by its entry snapshot, the value its
    // `requires` and its reads see; each arrival rebinds it to the length
    // that edge passes.
    let snapshot = |param: PlaceId| {
        snapshots.iter().find_map(|(value, scalar_type)| {
            let row = tables.values.get(*value)?;
            let terminal_check_tables::values::ValueOrigin::StorageContent { place, after: None } =
                row.origin
            else {
                return None;
            };
            use terminal_check_tables::bindings::{PlaceOrigin, Segment};
            let PlaceOrigin::Projection {
                parent,
                segment: Segment::Extent,
            } = tables.places.get(place)?.origin
            else {
                return None;
            };
            matches!(tables.places.get(parent)?.origin, PlaceOrigin::Root(root) if root == param)
                .then(|| ScalarTerm::value(*value, *scalar_type))
        })
    };
    // The formal's length is named by its entry extent snapshot (used by
    // `ensures` and entry storage reads), falling back to an entry length
    // operation when no snapshot was demanded.
    let formal_snapshot = |formal: PlaceId| {
        use terminal_check_tables::bindings::{PlaceOrigin, Segment};
        tables.values.iter().find_map(|(value, row)| {
            let terminal_check_tables::values::ValueOrigin::StorageContent { place, after: None } =
                row.origin
            else {
                return None;
            };
            let PlaceOrigin::Projection {
                parent,
                segment: Segment::Extent,
            } = tables.places.get(place)?.origin
            else {
                return None;
            };
            matches!(tables.places.get(parent)?.origin, PlaceOrigin::Root(root) if root == formal)
                .then(|| ScalarTerm::value(value, row.scalar_type))
        })
    };
    let entry_length = |formal: PlaceId| {
        formal_snapshot(formal).or_else(|| {
            machine
                .block(&machine.entry)?
                .operations
                .iter()
                .find_map(|operation| match &operation.kind {
                    terminal_psi::OperationKind::ElementViewLength { source }
                    | terminal_psi::OperationKind::ByteSequenceLength { source }
                        if source.place == formal && source.path.is_empty() =>
                    {
                        let result = operation.result.as_scalar()?;
                        Some(ScalarTerm::value(result.id, result.scalar_type))
                    }
                    _ => None,
                })
        })
    };
    join.structural_parameters
        .iter()
        .filter_map(|param| {
            let root = slot(param.place).and_then(|at| roots[at])?;
            match root {
                Root::Formal(formal) if formal != param.place => Some(Proposition::Equal(
                    snapshot(param.place)?,
                    entry_length(formal)?,
                )),
                _ => None,
            }
        })
        .collect()
}

/// Proposes monotonic bounds (`formal <= param` or `param <= formal`) on cyclic
/// loop-head parameters for integer machine inputs named in `ensures`.
///
/// An index parameter that starts at an input `s` and only increases across
/// sibling states (`i -> i + 1` or via a callee ensuring `result >= i`) keeps
/// `s <= i` on every iteration, and a decreasing upper bound keeps `j <= e`.
/// Each proposed bound is still proved by the kernel on every arrival edge.
fn monotonic_input_bounds(
    machine: &TerminalMachine,
    tables: &MachineTables,
    graph: &Graph,
    plan: &JoinPlan,
) -> Checked<Vec<Vec<Proposition>>> {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    use terminal_check_tables::values::ValueOrigin;

    let value_count = tables.values.len();
    let slot = |value: ValueId| {
        usize::try_from(value.get().checked_sub(1)?)
            .ok()
            .filter(|at| *at < value_count)
    };

    let mut ensures_inputs: Vec<(ValueId, IntegerType)> = Vec::new();
    for clause in &machine.ensures {
        clause.proposition.visit_value_ids(|value| {
            if let Some(row) = tables.values.get(value)
                && row.rigid.is_none()
                && matches!(row.origin, ValueOrigin::MachineParameter { .. })
                && let ScalarType::Integer(integer) = row.scalar_type
                && !ensures_inputs
                    .iter()
                    .any(|(existing, _)| *existing == value)
            {
                ensures_inputs.push((value, integer));
            }
        });
    }
    if ensures_inputs.is_empty() {
        return Ok(Vec::new());
    }

    let mut incoming: Vec<Vec<(EdgeId, ValueId)>> = vec![Vec::new(); value_count];
    let mut param_types: Vec<Option<IntegerType>> = vec![None; value_count];
    for block in &machine.blocks {
        for param in &block.parameters {
            if let ScalarType::Integer(integer) = param.scalar_type
                && let Some(at) = slot(param.id)
            {
                param_types[at] = Some(integer);
            }
        }
    }
    for block in &machine.blocks {
        let mut record = |edge: EdgeId, target: BlockId, arguments: &[ValueId]| {
            let Some(destination) = machine.block(&target) else {
                return;
            };
            for (param, &arg) in destination.parameters.iter().zip(arguments) {
                if matches!(param.scalar_type, ScalarType::Integer(_))
                    && let Some(at) = slot(param.id)
                {
                    incoming[at].push((edge, arg));
                }
            }
        };
        match &block.terminator {
            terminal_psi::Terminator::Jump {
                edge,
                target,
                arguments,
                ..
            } => record(*edge, *target, arguments),
            terminal_psi::Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                record(when_true.edge, when_true.target, &when_true.arguments);
                record(when_false.edge, when_false.target, &when_false.arguments);
            }
            _ => {}
        }
    }

    let mut op_of: Vec<Option<&terminal_psi::OperationKind>> = vec![None; value_count];
    let mut literal_of: Vec<Option<IntegerValue>> = vec![None; value_count];
    for block in &machine.blocks {
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar_ref()
                && let Some(at) = slot(result.id)
            {
                op_of[at] = Some(&operation.kind);
                if let terminal_psi::OperationKind::IntegerConstant { value } = operation.kind {
                    literal_of[at] = Some(value);
                }
            }
        }
    }

    // Collect direct `lo <= hi` / `lo < hi` / `a == b` facts from knowledge rows
    // so callee `ensures` (such as `result >= i`) and branch guards feed the
    // monotonic fixpoint without extra prover work.
    let mut lower_facts: Vec<Vec<(ProgramPoint, ValueId)>> = vec![Vec::new(); value_count];
    let mut upper_facts: Vec<Vec<(ProgramPoint, ValueId)>> = vec![Vec::new(); value_count];
    fn collect_order_facts(
        proposition: &Proposition,
        available: ProgramPoint,
        slot: &impl Fn(ValueId) -> Option<usize>,
        lower_facts: &mut [Vec<(ProgramPoint, ValueId)>],
        upper_facts: &mut [Vec<(ProgramPoint, ValueId)>],
    ) {
        match proposition {
            Proposition::Conjunction(parts) => {
                for part in parts {
                    collect_order_facts(part, available, slot, lower_facts, upper_facts);
                }
            }
            Proposition::LessOrEqual(
                ScalarTerm::Value { id: lo, .. },
                ScalarTerm::Value { id: hi, .. },
            )
            | Proposition::LessThan(
                ScalarTerm::Value { id: lo, .. },
                ScalarTerm::Value { id: hi, .. },
            ) if lo != hi => {
                if let Some(at) = slot(*hi) {
                    lower_facts[at].push((available, *lo));
                }
                if let Some(at) = slot(*lo) {
                    upper_facts[at].push((available, *hi));
                }
            }
            Proposition::Equal(
                ScalarTerm::Value { id: left, .. },
                ScalarTerm::Value { id: right, .. },
            ) if left != right => {
                if let Some(at) = slot(*left) {
                    lower_facts[at].push((available, *right));
                    upper_facts[at].push((available, *right));
                }
                if let Some(at) = slot(*right) {
                    lower_facts[at].push((available, *left));
                    upper_facts[at].push((available, *left));
                }
            }
            _ => {}
        }
    }
    for (_, row) in tables.knowledge.iter() {
        if let Some(proposition) = tables.propositions.get(row.proposition) {
            collect_order_facts(
                &proposition,
                row.available_from,
                &slot,
                &mut lower_facts,
                &mut upper_facts,
            );
        }
    }

    let is_non_negative = |value: ValueId| match slot(value).and_then(|at| literal_of[at]) {
        Some(IntegerValue::Unsigned(_)) => true,
        Some(IntegerValue::Signed(signed)) => signed >= 0,
        None => false,
    };
    let is_non_positive = |value: ValueId| match slot(value).and_then(|at| literal_of[at]) {
        Some(IntegerValue::Unsigned(unsigned)) => unsigned == 0,
        Some(IntegerValue::Signed(signed)) => signed <= 0,
        None => false,
    };

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Direction {
        Lower,
        Upper,
    }

    let bases_for_edge = |edge: EdgeId,
                          arg: ValueId,
                          integer: IntegerType,
                          direction: Direction|
     -> Checked<Vec<ValueId>> {
        let mut bases = Vec::new();
        let mut work = vec![arg];
        let at_edge = ProgramPoint::Edge(edge);
        let facts = match direction {
            Direction::Lower => &lower_facts,
            Direction::Upper => &upper_facts,
        };
        while let Some(value) = work.pop() {
            if bases.len() >= 16 || bases.contains(&value) {
                continue;
            }
            bases.push(value);
            let Some(at) = slot(value) else {
                continue;
            };
            if let Some(kind) = op_of[at] {
                match kind {
                    terminal_psi::OperationKind::ExactIntegerAdd { left, right, .. }
                    | terminal_psi::OperationKind::SaturatingIntegerAdd { left, right, .. } => {
                        match (integer.sign(), direction) {
                            (IntegerSign::Unsigned, Direction::Lower) => {
                                work.push(*left);
                                work.push(*right);
                            }
                            (IntegerSign::Signed, Direction::Lower) => {
                                if is_non_negative(*right) {
                                    work.push(*left);
                                }
                                if is_non_negative(*left) {
                                    work.push(*right);
                                }
                            }
                            (IntegerSign::Signed, Direction::Upper) => {
                                if is_non_positive(*right) {
                                    work.push(*left);
                                }
                                if is_non_positive(*left) {
                                    work.push(*right);
                                }
                            }
                            (IntegerSign::Unsigned, Direction::Upper) => {}
                        }
                    }
                    terminal_psi::OperationKind::ExactIntegerSubtract { left, right, .. }
                    | terminal_psi::OperationKind::SaturatingIntegerSubtract {
                        left, right, ..
                    } => match (integer.sign(), direction) {
                        (IntegerSign::Unsigned, Direction::Upper) => {
                            work.push(*left);
                        }
                        (IntegerSign::Signed, Direction::Upper) => {
                            if is_non_negative(*right) {
                                work.push(*left);
                            }
                        }
                        (IntegerSign::Signed, Direction::Lower) => {
                            if is_non_positive(*right) {
                                work.push(*left);
                            }
                        }
                        (IntegerSign::Unsigned, Direction::Lower) => {}
                    },
                    _ => {}
                }
            }
            for &(available, other) in &facts[at] {
                if graph.dominates(available, at_edge)? {
                    work.push(other);
                }
            }
        }
        Ok(bases)
    };

    let solve =
        |input: ValueId, integer: IntegerType, direction: Direction| -> Checked<Vec<bool>> {
            let mut holds = vec![false; value_count];
            let mut active: Vec<usize> = Vec::new();
            for at in 0..value_count {
                if param_types[at] == Some(integer) && !incoming[at].is_empty() {
                    holds[at] = true;
                    active.push(at);
                }
            }
            let mut edge_bases: Vec<Vec<Vec<ValueId>>> = Vec::with_capacity(active.len());
            for &at in &active {
                let mut per_edge = Vec::with_capacity(incoming[at].len());
                for &(edge, arg) in &incoming[at] {
                    per_edge.push(bases_for_edge(edge, arg, integer, direction)?);
                }
                edge_bases.push(per_edge);
            }
            loop {
                let mut changed = false;
                for (idx, &at) in active.iter().enumerate() {
                    if !holds[at] {
                        continue;
                    }
                    let ok = edge_bases[idx].iter().all(|bases| {
                        bases
                            .iter()
                            .any(|&base| base == input || slot(base).is_some_and(|s| holds[s]))
                    });
                    if !ok {
                        holds[at] = false;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            Ok(holds)
        };

    let mut lower_by_input: Vec<(ValueId, IntegerType, Vec<bool>)> =
        Vec::with_capacity(ensures_inputs.len());
    let mut upper_by_input: Vec<(ValueId, IntegerType, Vec<bool>)> =
        Vec::with_capacity(ensures_inputs.len());
    for &(input, integer) in &ensures_inputs {
        lower_by_input.push((input, integer, solve(input, integer, Direction::Lower)?));
        upper_by_input.push((input, integer, solve(input, integer, Direction::Upper)?));
    }

    fn declared_equates(proposition: &Proposition, param: ValueId, input: ValueId) -> bool {
        match proposition {
            Proposition::Conjunction(parts) => parts
                .iter()
                .any(|part| declared_equates(part, param, input)),
            Proposition::Equal(
                ScalarTerm::Value { id: left, .. },
                ScalarTerm::Value { id: right, .. },
            ) => (*left == param && *right == input) || (*left == input && *right == param),
            _ => false,
        }
    }

    let mut result: Vec<Vec<Proposition>> = vec![Vec::new(); machine.blocks.len()];
    for candidate in &plan.candidates {
        if !candidate.cyclic {
            continue;
        }
        let join = &machine.blocks[candidate.position];
        let declared = predicate_row(tables, join.id)
            .and_then(|row| tables.knowledge.get(row))
            .and_then(|row| tables.propositions.get(row.proposition));
        let mut block_bounds = Vec::new();
        for param in &join.parameters {
            let ScalarType::Integer(integer) = param.scalar_type else {
                continue;
            };
            let Some(at) = slot(param.id) else {
                continue;
            };
            let exact_input = ensures_inputs
                .iter()
                .enumerate()
                .find_map(|(idx, &(input, ty))| {
                    if ty != integer || input == param.id {
                        return None;
                    }
                    let in_declared = declared
                        .as_ref()
                        .is_some_and(|pred| declared_equates(pred, param.id, input));
                    let both_directions = lower_by_input[idx].2[at] && upper_by_input[idx].2[at];
                    (in_declared || both_directions).then_some((input, in_declared))
                });
            if let Some((input, already_declared)) = exact_input {
                if !already_declared {
                    block_bounds.push(Proposition::Equal(
                        ScalarTerm::value(param.id, param.scalar_type),
                        ScalarTerm::value(input, param.scalar_type),
                    ));
                }
                continue;
            }
            for (input, ty, holds) in &lower_by_input {
                if *ty == integer && *input != param.id && holds[at] {
                    block_bounds.push(Proposition::LessOrEqual(
                        ScalarTerm::value(*input, param.scalar_type),
                        ScalarTerm::value(param.id, param.scalar_type),
                    ));
                }
            }
            for (input, ty, holds) in &upper_by_input {
                if *ty == integer && *input != param.id && holds[at] {
                    block_bounds.push(Proposition::LessOrEqual(
                        ScalarTerm::value(param.id, param.scalar_type),
                        ScalarTerm::value(*input, param.scalar_type),
                    ));
                }
            }
        }
        result[candidate.position] = block_bounds;
    }
    Ok(result)
}

/// Proposes loop-head invariants preserved across tail calls (verified on entry and backedges).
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
    // A loop-invariant scalar parameter (entry passes `m`, backedges pass `p` or `m`)
    // preserves `p == m` for loop-exit `ensures` and const-generic extents.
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
        // Strip reflexive `a == a` call-argument premises before extracting candidate equalities.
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

/// Computes literal integer bounds for each incoming argument and states them on its
/// join parameter. Unfolding expressions like `(x & 32) as u8 as u64` into block
/// assumptions loses their operation axioms, so we derive inclusive bounds at the edge
/// with the same prover (`control_flow.md`) and re-verify them on every arrival.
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

/// Builds the `ArrivalInvariant { edge }` goal by substituting edge arguments into the
/// destination predicate (or `Truth` if none).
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
    // Bind any top-of-join read named in the predicate to its edge value unless cleanup writes it.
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
    // Keep the original declared invariant as an arrival goal alongside substituted facts.
    let original = invariants
        .iter()
        .find(|row| row.machine == id && row.header == target);
    if let Some(original) = original {
        // Entry-to-head edges can forward an unchanged `requires` directly; changed inputs
        // must re-prove it through normal bindings.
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
