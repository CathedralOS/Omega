// Prepares declared and inferred join predicates, computes view-root and monotone input bounds, and forms arrival goals.

use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, ObligationId, Proposition, PropositionContext, ScalarTerm,
    ScalarType, ValueId,
};
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};
use terminal_psi::{ScalarBlockInvariant, TerminalMachine};

use super::description::{DominanceRowIndex, describe};
use super::scope::{arrival, connective, joined_predicate, predicate_row, rename};
use super::{BlockPredicates, JoinPlan};
use crate::arrivals::{self, block};
use crate::graph::Graph;
use crate::refusal;

/// Prepares declared and inferred block-entry predicates for both normal checking
/// and private-input inference; `check` verifies every arrival before downstream use.
pub(super) fn admit_authored<'a, 'proof>(
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &mut MachineTables,
    graph: &Graph,
    invariants: &'proof [ScalarBlockInvariant],
    storage: &crate::places::Storage<'a>,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    predicates: &mut BlockPredicates<'proof>,
) -> Checked<()> {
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
        let predicate = tables.propositions.intern(connective(premises, true));
        predicates.append(tables, invariant.header, predicate);
        predicates.record_required(invariant.header, predicate);
        predicates.record_authored(invariant);
    }
    Ok(())
}

pub(super) fn install_settled_inferred(
    lowered: &TerminalMachine,
    tables: &mut MachineTables,
    settled: &[(BlockId, Proposition)],
    predicates: &mut BlockPredicates<'_>,
) -> bool {
    for &(block_id, ref proposal) in settled {
        let valid_block = usize::try_from(block_id.get() - 1)
            .ok()
            .and_then(|block_index| lowered.blocks.get(block_index))
            .is_some_and(|row| row.id == block_id);
        if !valid_block {
            return false;
        }
        let has_missing_or_rigid = proposal.any_value_id(
            |value| !matches!(tables.values.get(value), Some(row) if row.rigid.is_none()),
        );
        if has_missing_or_rigid {
            return false;
        }
        if let Some(row) = predicates.row(block_id) {
            let required_id = predicates.required(block_id);
            let Some(required) = tables.propositions.get(required_id) else {
                return false;
            };
            let combined = if crate::discharge::contract_covers_goal(proposal, &required) {
                proposal.clone()
            } else {
                connective(vec![required, proposal.clone()], true)
            };
            if proof_admission::check_predicate_evaluation_size(std::iter::once(&combined)).is_err()
            {
                continue;
            }
            let interned = tables.propositions.intern(combined);
            if let Some(entry) = tables.knowledge.get_mut(row) {
                entry.proposition = interned;
            }
        } else {
            if proof_admission::check_predicate_evaluation_size(std::iter::once(proposal)).is_err()
            {
                continue;
            }
            let interned = tables.propositions.intern(proposal.clone());
            predicates.append(tables, block_id, interned);
        }
    }
    true
}

/// Prepares declared and inferred block-entry predicates for both normal checking
/// and private-input inference; `check` verifies every arrival before downstream use.
/// Returns the warm `KnowledgeIndex` built during inference when no later row
/// invalidated it, so `check` avoids rebuilding the exact same index immediately.
pub(super) fn prepare<'a, 'proof>(
    plan: &JoinPlan,
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &mut MachineTables,
    graph: &Graph,
    context: &PropositionContext,
    invariants: &'proof [ScalarBlockInvariant],
    storage: &crate::places::Storage<'a>,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    allow_nested_parallel: bool,
    activity: &mut crate::ProofSearchActivity,
    predicates: &mut BlockPredicates<'proof>,
) -> Checked<Option<crate::KnowledgeIndex>> {
    admit_authored(
        lowered, id, tables, graph, invariants, storage, references, predicates,
    )?;
    infer(
        plan,
        lowered,
        id,
        tables,
        graph,
        context,
        storage,
        references,
        allow_nested_parallel,
        activity,
        predicates,
    )
}

/// Records inferred scalar join predicates as `BlockInvariant` knowledge at block
/// entries. `check` verifies arrivals first; declared predicates keep their scope.
fn infer<'a>(
    plan: &JoinPlan,
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &mut MachineTables,
    graph: &Graph,
    context: &PropositionContext,
    storage: &crate::places::Storage<'a>,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    allow_nested_parallel: bool,
    activity: &mut crate::ProofSearchActivity,
    predicates: &mut BlockPredicates<'_>,
) -> Checked<Option<crate::KnowledgeIndex>> {
    let mut dom_index: Option<DominanceRowIndex> = None;
    let mut cached_knowledge: Option<crate::KnowledgeIndex> = None;
    let mut dirty_blocks: Vec<BlockId> = Vec::new();
    let mut dominating_rows = Vec::new();
    let mut reaching_pool = crate::places::ReachingPool::default();
    let view_roots = ForwardedViewRoots::compute(storage.module(), lowered);
    let monotone_inputs = MonotoneInputBounds::compute(lowered, tables, graph, &view_roots)?;
    for candidate in &plan.candidates {
        let join = &lowered.blocks[candidate.position];
        let snapshots = &plan.snapshots[candidate.snapshots.clone()];
        let byte_predicates = storage.byte_arrival_predicates(join)?;
        let view_extents = if candidate.all_arrivals_bound {
            view_roots.extents_for(lowered, tables, join, snapshots)
        } else {
            Vec::new()
        };
        let monotone_bounds = if candidate.all_arrivals_bound {
            monotone_inputs.bounds_for(join)
        } else {
            Vec::new()
        };
        if join.parameters.is_empty()
            && snapshots.is_empty()
            && byte_predicates.is_empty()
            && view_extents.is_empty()
            && monotone_bounds.is_empty()
        {
            continue;
        }
        let declared = predicates.row(join.id);
        let declared_is_truth = declared
            .and_then(|row| tables.knowledge.get(row))
            .is_some_and(|row| row.proposition == predicates.truth);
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
        let need_knowledge = !skip && has_int_params && !incoming.is_empty();
        if need_knowledge {
            let needs_rebuild = cached_knowledge.is_none()
                || (!dirty_blocks.is_empty()
                    && incoming.iter().any(|&(edge, _)| {
                        dirty_blocks.iter().any(|&dirty| {
                            graph.dominates(
                                ProgramPoint::BlockEntry(dirty),
                                ProgramPoint::Edge(edge),
                            ) != Ok(false)
                        })
                    }));
            if needs_rebuild {
                cached_knowledge = Some(match cached_knowledge.take() {
                    Some(existing) => {
                        crate::KnowledgeIndex::rebuild_reusing(Some(existing), graph, tables)?
                    }
                    None => crate::KnowledgeIndex::checkout_pooled(graph, tables)?,
                });
                dirty_blocks.clear();
            }
        }
        let mut disjuncts = Vec::new();
        let parallel = false;
        // Snapshot reads use mutable descriptor analysis. Gather them and decode
        // dominating rows in edge order, then share that frozen prefix until
        // every edge in the batch has finished reading it.
        let mut prepare_edge = |edge: EdgeId, source: usize| {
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
                let mut inputs = storage
                    .at_join(
                        references,
                        tables,
                        &join.structural_parameters,
                        structural,
                        &renaming,
                        at_edge,
                        concerns,
                    )?
                    .with_reaching_pool(&mut reaching_pool);
                for &(value, scalar_type) in snapshots {
                    match crate::Bindings::value(&mut inputs, value, scalar_type) {
                        Ok(actual) => {
                            if !skip {
                                snapshot_bindings.push(Proposition::Equal(
                                    ScalarTerm::value(value, scalar_type),
                                    actual,
                                ));
                            }
                        }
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
            Ok((arguments, snapshot_bindings))
        };
        let mut knowledge = if need_knowledge {
            cached_knowledge.take()
        } else {
            None
        };
        let pool: Option<crate::KnowledgeIndexPool> = None;
        let batch_size = 1;
        for batch in incoming.chunks(batch_size) {
            let mut preparation_error = None;
            for &(edge, source) in batch {
                let (arguments, snapshot_bindings) = match prepare_edge(edge, source) {
                    Ok(inputs) => inputs,
                    Err(error) => {
                        preparation_error = Some(error);
                        break;
                    }
                };
                if skip {
                    continue;
                }
                let at_edge = ProgramPoint::Edge(edge);
                let index = dom_index
                    .as_mut()
                    .expect("non-skipped incoming edges have a dominance index");
                if let Err(error) =
                    index.prepare_rows(graph, tables, id, at_edge, join.id, &mut dominating_rows)
                {
                    preparation_error = Some(error);
                    break;
                }
                let _ = parallel;
                let bounds = knowledge.as_mut().map_or_else(Vec::new, |knowledge| {
                    argument_bounds(
                        id, tables, graph, knowledge, context, join, edge, at_edge, arguments,
                        activity,
                    )
                });
                let description = describe(
                    lowered,
                    id,
                    tables,
                    graph,
                    index,
                    &dominating_rows,
                    context,
                    join,
                    dominating_facts,
                    binding_scope,
                    arguments,
                    snapshot_bindings,
                    &entry_read_values,
                    bounds,
                    allow_nested_parallel,
                )?;
                disjuncts.push(description);
            }
            if let Some(error) = preparation_error {
                return Err(error);
            }
        }
        if need_knowledge {
            cached_knowledge =
                knowledge.or_else(|| pool.map(crate::KnowledgeIndexPool::into_index));
        }
        let predicate = if skip || disjuncts.is_empty() {
            let recurrence = candidate
                .recurrence
                .then(|| recurrence_input_invariant(lowered, join))
                .flatten();
            if recurrence.is_none() && view_extents.is_empty() && monotone_bounds.is_empty() {
                continue;
            }
            connective(
                recurrence
                    .into_iter()
                    .chain(view_extents)
                    .chain(monotone_bounds)
                    .collect(),
                true,
            )
        } else {
            // Append byte predicates, forwarded view lengths, and monotone input
            // bounds as destination conclusions checked on each arrival.
            connective(
                std::iter::once(joined_predicate(disjuncts))
                    .chain(byte_predicates)
                    .chain(view_extents)
                    .chain(monotone_bounds)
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
                    dirty_blocks.push(join.id);
                }
            } else {
                let predicate = fit_inferred_predicate(None, predicate);
                if predicate != Proposition::Truth {
                    let predicate = tables.propositions.intern(predicate);
                    let row = predicates.append(tables, join.id, predicate);
                    let pushed = if dirty_blocks.is_empty()
                        && let Some(index) = &mut cached_knowledge
                    {
                        index.try_push_block_entry_row(graph, tables, join.id, row)?
                    } else {
                        false
                    };
                    if !pushed {
                        dirty_blocks.push(join.id);
                    }
                    if let Some(index) = &mut dom_index {
                        index.push_block_entry(join.id, row);
                    }
                }
            }
        }
    }
    Ok(if dirty_blocks.is_empty() {
        cached_knowledge
    } else {
        if let Some(index) = cached_knowledge {
            index.return_pooled();
        }
        None
    })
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
            Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => common.push(part),
        }
    }
    // Charge `base` and two sentinel nodes for the outer `Conjunction` wrapper(s)
    // once, then accumulate each kept item incrementally in O(N * nodes) instead
    // of re-walking the entire kept prefix for every candidate.
    let mut base_budget = proof_admission::PredicateBudget::default();
    if let Some(declared) = base
        && base_budget.proposition(declared, 0).is_err()
    {
        return Proposition::Truth;
    }
    if base_budget.proposition(&Proposition::Truth, 0).is_err()
        || base_budget.proposition(&Proposition::Truth, 0).is_err()
    {
        return Proposition::Truth;
    }
    // Test shared non-disjunction facts together first so oversized disjunctions drop cleanly.
    let mut budget = base_budget;
    let mut all_common_fit = !common.is_empty();
    if all_common_fit {
        let mut trial = budget;
        for part in &common {
            if trial.proposition(part, 0).is_err() {
                all_common_fit = false;
                break;
            }
        }
        if all_common_fit {
            budget = trial;
        }
    }
    let mut kept = if all_common_fit {
        common
    } else {
        let mut selected = Vec::new();
        for part in common {
            let mut trial = budget;
            if trial.proposition(&part, 0).is_ok() {
                budget = trial;
                selected.push(part);
            }
        }
        selected
    };
    for choice in disjunctions {
        let mut trial = budget;
        if trial.proposition(&choice, 0).is_ok() {
            budget = trial;
            kept.push(choice);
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ViewRoot {
    Unknown,
    /// Every arrival leads back to `formal`; `exact` holds when no subslice
    /// shrank the view along the way (`len == len(formal)` vs `len <= len(formal)`).
    Formal {
        place: semantic_vocabulary::PlaceId,
        exact: bool,
    },
    None,
}

fn propagate_edge_view_root(source_root: ViewRoot, edge_exact: bool) -> ViewRoot {
    match source_root {
        ViewRoot::Formal { place, exact } => ViewRoot::Formal {
            place,
            exact: exact && edge_exact,
        },
        other @ ViewRoot::Unknown | other @ ViewRoot::None => other,
    }
}

fn merge_view_root(current_root: ViewRoot, incoming_root: ViewRoot) -> ViewRoot {
    match (current_root, incoming_root) {
        (_, ViewRoot::None) | (ViewRoot::None, _) => ViewRoot::None,
        (current, ViewRoot::Unknown) => current,
        (ViewRoot::Unknown, formal) => formal,
        (
            ViewRoot::Formal {
                place: left,
                exact: left_exact,
            },
            ViewRoot::Formal {
                place: right,
                exact: right_exact,
            },
        ) if left == right => ViewRoot::Formal {
            place: left,
            exact: left_exact && right_exact,
        },
        _ => ViewRoot::None,
    }
}

fn solve_forwarded_view_roots_worklist(
    roots: &mut [Option<ViewRoot>],
    dep_edges: &mut Vec<(usize, usize, bool)>,
) {
    let place_count = roots.len();
    if place_count == 0 || dep_edges.is_empty() {
        return;
    }
    dep_edges.sort_unstable();
    dep_edges.dedup();
    let mut offsets = vec![0usize; place_count + 1];
    for &(source_slot, _, _) in dep_edges.iter() {
        offsets[source_slot + 1] += 1;
    }
    for slot in 0..place_count {
        offsets[slot + 1] += offsets[slot];
    }
    let targets: Vec<(usize, bool)> = dep_edges
        .iter()
        .map(|&(_, target_slot, edge_exact)| (target_slot, edge_exact))
        .collect();

    let mut in_worklist = crate::storage::places::InlineBitset::new();
    let mut worklist = Vec::with_capacity(place_count);
    for (slot, root) in roots.iter().enumerate() {
        if matches!(root, Some(ViewRoot::Formal { .. } | ViewRoot::None)) {
            in_worklist.insert(slot);
            worklist.push(slot);
        }
    }
    while let Some(source_slot) = worklist.pop() {
        in_worklist.remove(source_slot);
        let Some(source_root) = roots[source_slot] else {
            continue;
        };
        let edge_start = offsets[source_slot];
        let edge_end = offsets[source_slot + 1];
        for &(target_slot, edge_exact) in &targets[edge_start..edge_end] {
            let Some(current_root) = roots[target_slot] else {
                continue;
            };
            let incoming_root = propagate_edge_view_root(source_root, edge_exact);
            let next_root = merge_view_root(current_root, incoming_root);
            if next_root != current_root {
                roots[target_slot] = Some(next_root);
                if in_worklist.insert(target_slot) {
                    worklist.push(target_slot);
                }
            }
        }
    }
}

/// Whole-machine ancestry of view-typed block parameters (`@[T]`, `@mutable [T]`,
/// `@[u8]`, `@mutable [u8]`) back to a single machine formal.
///
/// Each state of a nested-machine loop receives the slice as its own block
/// parameter and may forward it through whole copies, subslices, or sibling
/// states. Tracing arrivals once per machine lets every join propose
/// `len(parameter) == len(formal)` (or `<=` after subslicing), which every
/// incoming edge still proves before the block may assume it.
struct ForwardedViewRoots {
    roots: Vec<Option<ViewRoot>>, // Indexed by dense structural place slot (PlaceId - 1); None for non-view places.
}

impl ForwardedViewRoots {
    fn slot(machine: &TerminalMachine, place: semantic_vocabulary::PlaceId) -> Option<usize> {
        usize::try_from(place.get().checked_sub(1)?)
            .ok()
            .filter(|at| *at < machine.structural_places.len())
    }

    fn is_view(
        module: &terminal_psi::TerminalModule,
        ty: semantic_vocabulary::StructuralTypeId,
    ) -> bool {
        module.structural_type(ty).is_some_and(|ty| {
            matches!(
                ty.shape,
                terminal_psi::StructuralTypeShape::ElementView { .. }
                    | terminal_psi::StructuralTypeShape::ByteSequence(_)
            )
        })
    }

    fn compute(module: &terminal_psi::TerminalModule, machine: &TerminalMachine) -> Self {
        use semantic_vocabulary::PlaceId;
        let has_view_param = machine.blocks.iter().any(|block| {
            block
                .structural_parameters
                .iter()
                .any(|param| Self::is_view(module, param.structural_type))
        });
        if !has_view_param {
            return Self { roots: Vec::new() };
        }
        // Mark every view-typed block parameter and descriptor result first so
        // arrivals can stream directly into `roots` and `dep_edges` without an
        // intermediate `Vec<Option<Vec<...>>>` per structural place.
        let mut roots: Vec<Option<ViewRoot>> = vec![None; machine.structural_places.len()];
        for block in &machine.blocks {
            for param in &block.structural_parameters {
                if Self::is_view(module, param.structural_type)
                    && let Some(at) = Self::slot(machine, param.place)
                {
                    roots[at] = Some(ViewRoot::Unknown);
                }
            }
            for operation in &block.operations {
                let is_view_forward = matches!(
                    operation.kind,
                    terminal_psi::OperationKind::StructuralLeafCopy { .. }
                        | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                        | terminal_psi::OperationKind::ElementViewSubslice { .. }
                );
                if is_view_forward
                    && let Some(result) = operation.result.as_structural()
                    && Self::is_view(module, result.structural_type)
                    && let Some(at) = Self::slot(machine, result.place)
                {
                    roots[at] = Some(ViewRoot::Unknown);
                }
            }
        }
        let mut has_arrival = crate::storage::places::InlineBitset::new();
        let mut dep_edges: Vec<(usize, usize, bool)> = Vec::new();
        let slot_of = |place: PlaceId| Self::slot(machine, place);
        let is_formal = |place: PlaceId| machine.signature_structural_parameter(place).is_some();

        // Whole copies preserve length; whole subslices keep `len <= source.len`.
        for block in &machine.blocks {
            for operation in &block.operations {
                let incoming = match &operation.kind {
                    terminal_psi::OperationKind::StructuralLeafCopy { source, path } => {
                        Some(path.is_empty().then_some((*source, true)))
                    }
                    terminal_psi::OperationKind::ByteSequenceSubslice { source, .. }
                    | terminal_psi::OperationKind::ElementViewSubslice { source, .. } => {
                        Some(source.path.is_empty().then_some((source.place, false)))
                    }
                    terminal_psi::OperationKind::CpuSupports { .. }
                    | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                    | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                    | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                    | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                    | terminal_psi::OperationKind::PackedFloatUnary { .. }
                    | terminal_psi::OperationKind::PackedFloatBinary { .. }
                    | terminal_psi::OperationKind::PackedFloatTernary { .. }
                    | terminal_psi::OperationKind::ReadTaskRegister { .. }
                    | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                    | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                    | terminal_psi::OperationKind::ReadScalarApplication { .. }
                    | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                    | terminal_psi::OperationKind::MachineAddress { .. }
                    | terminal_psi::OperationKind::BorrowAt { .. }
                    | terminal_psi::OperationKind::UpgradeMutability { .. }
                    | terminal_psi::OperationKind::StorageAddress { .. }
                    | terminal_psi::OperationKind::StorageAlignment { .. }
                    | terminal_psi::OperationKind::FixedArrayLength { .. }
                    | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                    | terminal_psi::OperationKind::FxState { .. }
                    | terminal_psi::OperationKind::EstablishAccessReference { .. }
                    | terminal_psi::OperationKind::EstablishReference { .. }
                    | terminal_psi::OperationKind::ReleaseReference { .. }
                    | terminal_psi::OperationKind::EstablishScalarArray { .. }
                    | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                    | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                    | terminal_psi::OperationKind::SplitActivationClaim { .. }
                    | terminal_psi::OperationKind::MergeActivationClaim { .. }
                    | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                    | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                    | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                    | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                    | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                    | terminal_psi::OperationKind::ByteSequenceStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                    | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                    | terminal_psi::OperationKind::MoveStructuralField { .. }
                    | terminal_psi::OperationKind::StoreStructuralField { .. }
                    | terminal_psi::OperationKind::EstablishScalarCase { .. }
                    | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                    | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                    | terminal_psi::OperationKind::MoveStructuralValue { .. }
                    | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                    | terminal_psi::OperationKind::TransformContent { .. }
                    | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                    | terminal_psi::OperationKind::ByteSequenceLength { .. }
                    | terminal_psi::OperationKind::ByteSequenceRead { .. }
                    | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                    | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                    | terminal_psi::OperationKind::EstablishElementView { .. }
                    | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                    | terminal_psi::OperationKind::ElementViewLength { .. }
                    | terminal_psi::OperationKind::ElementViewRead { .. }
                    | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                    | terminal_psi::OperationKind::ElementViewWrite { .. }
                    | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                    | terminal_psi::OperationKind::EstablishRecord { .. }
                    | terminal_psi::OperationKind::SelectMachine { .. }
                    | terminal_psi::OperationKind::CallMachine { .. }
                    | terminal_psi::OperationKind::Call { .. }
                    | terminal_psi::OperationKind::CallUnit { .. }
                    | terminal_psi::OperationKind::CallStructuralScalar { .. }
                    | terminal_psi::OperationKind::CallStructural { .. }
                    | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
                    | terminal_psi::OperationKind::BoundaryCall { .. }
                    | terminal_psi::OperationKind::PortWrite { .. }
                    | terminal_psi::OperationKind::RegisterAccess { .. }
                    | terminal_psi::OperationKind::IntegerConstant { .. }
                    | terminal_psi::OperationKind::BooleanConstant { .. }
                    | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                    | terminal_psi::OperationKind::FloatResultPolicy { .. }
                    | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                    | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                    | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | terminal_psi::OperationKind::BooleanStructuralField { .. }
                    | terminal_psi::OperationKind::ScalarStructuralField { .. }
                    | terminal_psi::OperationKind::BooleanNot { .. }
                    | terminal_psi::OperationKind::BooleanEqual { .. }
                    | terminal_psi::OperationKind::IntegerEqual { .. }
                    | terminal_psi::OperationKind::IntegerLessThan { .. }
                    | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                    | terminal_psi::OperationKind::IntegerBitOp { .. }
                    | terminal_psi::OperationKind::IntegerWiden { .. }
                    | terminal_psi::OperationKind::IntegerExactCast { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                    | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                    | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                    | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                    | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                    | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::TrappingInteger { .. }
                    | terminal_psi::OperationKind::AtomicAccess { .. }
                    | terminal_psi::OperationKind::AtomicFence { .. } => None,
                };
                if let Some(edge) = incoming
                    && let Some(result) = operation.result.as_structural()
                    && Self::is_view(module, result.structural_type)
                    && let Some(at) = Self::slot(machine, result.place)
                {
                    record_forwarded_view_arrival(
                        at,
                        edge,
                        &mut roots,
                        &mut has_arrival,
                        &mut dep_edges,
                        slot_of,
                        is_formal,
                    );
                }
            }
        }
        for block in &machine.blocks {
            let mut record = |target: BlockId, actuals: &[terminal_psi::StructuralArgument]| {
                let Some(destination) = machine.block(&target) else {
                    return;
                };
                for (param, actual) in destination.structural_parameters.iter().zip(actuals) {
                    if let Some(at) = Self::slot(machine, param.place) {
                        record_forwarded_view_arrival(
                            at,
                            actual.path.is_empty().then_some((actual.place, true)),
                            &mut roots,
                            &mut has_arrival,
                            &mut dep_edges,
                            slot_of,
                            is_formal,
                        );
                    }
                }
                for param in destination.structural_parameters.iter().skip(actuals.len()) {
                    if let Some(at) = Self::slot(machine, param.place) {
                        record_forwarded_view_arrival(
                            at,
                            None,
                            &mut roots,
                            &mut has_arrival,
                            &mut dep_edges,
                            slot_of,
                            is_formal,
                        );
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
                terminal_psi::Terminator::StructuralCase { cases, .. } => {
                    // Dispatch arms carry no arrival-invariant check, so mark their
                    // structural parameters unknown rather than forwarding past them.
                    for case in cases {
                        record(case.target, &[]);
                    }
                }
                terminal_psi::Terminator::EliminateEmpty { .. }
                | terminal_psi::Terminator::InvokeNoNormal { .. }
                | terminal_psi::Terminator::ExternalCompletion { .. }
                | terminal_psi::Terminator::Return { .. }
                | terminal_psi::Terminator::ReturnUnit { .. }
                | terminal_psi::Terminator::ReturnStructural { .. }
                | terminal_psi::Terminator::Crash { .. }
                | terminal_psi::Terminator::PrivilegeExit { .. } => {}
            }
        }
        // Optimistic fixpoint via O(P + E) CSR worklist: a parameter keeps the
        // one formal all of its arrivals lead to; any mismatch, projection or
        // unknown source clears it.
        finalize_unreached_view_roots(&mut roots, &has_arrival);
        solve_forwarded_view_roots_worklist(&mut roots, &mut dep_edges);
        Self { roots }
    }

    fn root(
        &self,
        machine: &TerminalMachine,
        place: semantic_vocabulary::PlaceId,
    ) -> Option<ViewRoot> {
        if machine.signature_structural_parameter(place).is_some() {
            return Some(ViewRoot::Formal { place, exact: true });
        }
        Self::slot(machine, place).and_then(|at| self.roots.get(at).copied().flatten())
    }

    fn extents_for(
        &self,
        machine: &TerminalMachine,
        tables: &MachineTables,
        join: &terminal_psi::Block,
        snapshots: &[(ValueId, ScalarType)],
    ) -> Vec<Proposition> {
        if self.roots.is_empty() || join.structural_parameters.is_empty() {
            return Vec::new();
        }
        // The parameter's length is named by its entry snapshot, the value its
        // `requires` and its reads see; each arrival rebinds it to the length
        // that edge passes.
        let snapshot = |param: semantic_vocabulary::PlaceId| {
            snapshots.iter().find_map(|(value, scalar_type)| {
                let row = tables.values.get(*value)?;
                let terminal_check_tables::values::ValueOrigin::StorageContent {
                    place,
                    after: None,
                } = row.origin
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
        // Prefer the formal's entry extent snapshot (which `ensures` observes
        // directly even when the entry block never reads `.length`), falling
        // back to an entry-block length read when no snapshot was demanded.
        let formal_extent = |formal: semantic_vocabulary::PlaceId| {
            formal_extent_snapshot(tables, formal)
                .map(|(value, scalar_type)| ScalarTerm::value(value, scalar_type))
                .or_else(|| {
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
                            terminal_psi::OperationKind::CpuSupports { .. }
                            | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                            | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                            | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                            | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                            | terminal_psi::OperationKind::PackedFloatUnary { .. }
                            | terminal_psi::OperationKind::PackedFloatBinary { .. }
                            | terminal_psi::OperationKind::PackedFloatTernary { .. }
                            | terminal_psi::OperationKind::ReadTaskRegister { .. }
                            | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                            | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                            | terminal_psi::OperationKind::ReadScalarApplication { .. }
                            | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                            | terminal_psi::OperationKind::MachineAddress { .. }
                            | terminal_psi::OperationKind::BorrowAt { .. }
                            | terminal_psi::OperationKind::UpgradeMutability { .. }
                            | terminal_psi::OperationKind::StorageAddress { .. }
                            | terminal_psi::OperationKind::StorageAlignment { .. }
                            | terminal_psi::OperationKind::FixedArrayLength { .. }
                            | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                            | terminal_psi::OperationKind::FxState { .. }
                            | terminal_psi::OperationKind::EstablishAccessReference { .. }
                            | terminal_psi::OperationKind::EstablishReference { .. }
                            | terminal_psi::OperationKind::ReleaseReference { .. }
                            | terminal_psi::OperationKind::EstablishScalarArray { .. }
                            | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                            | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                            | terminal_psi::OperationKind::SplitActivationClaim { .. }
                            | terminal_psi::OperationKind::MergeActivationClaim { .. }
                            | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                            | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                            | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                            | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                            | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldLength {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                                ..
                            }
                            | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                            | terminal_psi::OperationKind::ByteSequenceStore { .. }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldStore {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralByteViewFieldStore {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralByteSequenceFieldRead {
                                ..
                            }
                            | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                            | terminal_psi::OperationKind::MoveStructuralField { .. }
                            | terminal_psi::OperationKind::StoreStructuralField { .. }
                            | terminal_psi::OperationKind::EstablishScalarCase { .. }
                            | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                            | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                            | terminal_psi::OperationKind::MoveStructuralValue { .. }
                            | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                            | terminal_psi::OperationKind::TransformContent { .. }
                            | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                            | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                            | terminal_psi::OperationKind::EstablishByteSequenceConcatenation {
                                ..
                            }
                            | terminal_psi::OperationKind::EstablishByteSequenceLiteral {
                                ..
                            }
                            | terminal_psi::OperationKind::ByteSequenceLength { .. }
                            | terminal_psi::OperationKind::ByteSequenceRead { .. }
                            | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                            | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                            | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                            | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                            | terminal_psi::OperationKind::EstablishElementView { .. }
                            | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                            | terminal_psi::OperationKind::ElementViewLength { .. }
                            | terminal_psi::OperationKind::ElementViewRead { .. }
                            | terminal_psi::OperationKind::ElementViewSubslice { .. }
                            | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                            | terminal_psi::OperationKind::ElementViewWrite { .. }
                            | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                            | terminal_psi::OperationKind::EstablishRecord { .. }
                            | terminal_psi::OperationKind::SelectMachine { .. }
                            | terminal_psi::OperationKind::CallMachine { .. }
                            | terminal_psi::OperationKind::Call { .. }
                            | terminal_psi::OperationKind::CallUnit { .. }
                            | terminal_psi::OperationKind::CallStructuralScalar { .. }
                            | terminal_psi::OperationKind::CallStructural { .. }
                            | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                                ..
                            }
                            | terminal_psi::OperationKind::BoundaryCall { .. }
                            | terminal_psi::OperationKind::PortWrite { .. }
                            | terminal_psi::OperationKind::RegisterAccess { .. }
                            | terminal_psi::OperationKind::IntegerConstant { .. }
                            | terminal_psi::OperationKind::BooleanConstant { .. }
                            | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                            | terminal_psi::OperationKind::FloatResultPolicy { .. }
                            | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                            | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                            | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd {
                                ..
                            }
                            | terminal_psi::OperationKind::BooleanStructuralField { .. }
                            | terminal_psi::OperationKind::ScalarStructuralField { .. }
                            | terminal_psi::OperationKind::BooleanNot { .. }
                            | terminal_psi::OperationKind::BooleanEqual { .. }
                            | terminal_psi::OperationKind::IntegerEqual { .. }
                            | terminal_psi::OperationKind::IntegerLessThan { .. }
                            | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                            | terminal_psi::OperationKind::IntegerBitOp { .. }
                            | terminal_psi::OperationKind::IntegerWiden { .. }
                            | terminal_psi::OperationKind::IntegerExactCast { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                            | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                            | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                            | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                            | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                            | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                            | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                            | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                            | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                            | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                            | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                            | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                            | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                            | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                            | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                            | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                            | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                            | terminal_psi::OperationKind::TrappingInteger { .. }
                            | terminal_psi::OperationKind::AtomicAccess { .. }
                            | terminal_psi::OperationKind::AtomicFence { .. } => None,
                        })
                })
        };
        join.structural_parameters
            .iter()
            .filter_map(|param| {
                let root = Self::slot(machine, param.place)
                    .and_then(|at| self.roots.get(at).copied().flatten())?;
                match root {
                    ViewRoot::Formal {
                        place: formal_place,
                        exact,
                    } if formal_place != param.place => {
                        let left = snapshot(param.place)?;
                        let right = formal_extent(formal_place)?;
                        Some(if exact {
                            Proposition::Equal(left, right)
                        } else {
                            Proposition::LessOrEqual(left, right)
                        })
                    }
                    ViewRoot::Unknown | ViewRoot::Formal { .. } | ViewRoot::None => None,
                }
            })
            .collect()
    }
}

fn formal_extent_snapshot(
    tables: &MachineTables,
    formal: semantic_vocabulary::PlaceId,
) -> Option<(ValueId, ScalarType)> {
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
            .then_some((value, row.scalar_type))
    })
}

/// Monotone bounds (`input <= param`, `param <= input`, or `param == input`)
/// relating integer block parameters across nested-machine loops to integer
/// machine inputs or formal view extents named in `ensures`.
///
/// Each proposed bound is still verified on entry and every backedge by the
/// ordinary `ArrivalInvariant` check before the destination may assume it.
struct MonotoneInputBounds {
    /// For each tracked `(input_value, scalar_type)`, dense per-`ValueId`
    /// `(lower: input <= v, upper: v <= input)` bitmasks (inline `u64` fast
    /// path for `<= 64` values, growable spill for `> 64`).
    entries: Vec<(
        ValueId,
        ScalarType,
        crate::storage::places::InlineBitset,
        crate::storage::places::InlineBitset,
    )>,
}

impl MonotoneInputBounds {
    fn value_slot(tables: &MachineTables, value: ValueId) -> Option<usize> {
        usize::try_from(value.get().checked_sub(1)?)
            .ok()
            .filter(|at| *at < tables.values.len())
    }

    fn compute(
        machine: &TerminalMachine,
        tables: &MachineTables,
        graph: &Graph,
        view_roots: &ForwardedViewRoots,
    ) -> Checked<Self> {
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
        use terminal_check_tables::values::ValueOrigin;

        if machine.contract.ensures.is_empty()
            || !machine.blocks.iter().any(|block| {
                block
                    .parameters
                    .iter()
                    .any(|param| matches!(param.scalar_type, ScalarType::Integer(_)))
            })
        {
            return Ok(Self {
                entries: Vec::new(),
            });
        }

        // Collect integer machine parameters and formal view extents named in `ensures`.
        let mut tracked: Vec<(ValueId, IntegerType, Option<semantic_vocabulary::PlaceId>)> =
            Vec::new();
        let mut push_tracked =
            |value: ValueId,
             integer: IntegerType,
             formal_view: Option<semantic_vocabulary::PlaceId>| {
                if !tracked.iter().any(|(existing, _, _)| *existing == value) {
                    tracked.push((value, integer, formal_view));
                }
            };
        for clause in &machine.contract.ensures {
            clause.proposition.visit_value_ids(|value| {
                if let Some(row) = tables.values.get(value)
                    && row.rigid.is_none()
                    && matches!(row.origin, ValueOrigin::MachineParameter { .. })
                    && let ScalarType::Integer(integer) = row.scalar_type
                {
                    push_tracked(value, integer, None);
                }
            });
            clause.proposition.visit_scalar_terms(|term| {
                if let ScalarTerm::ViewExtent {
                    root,
                    path,
                    scalar_type,
                } = term
                    && path.is_empty()
                    && machine.signature_structural_parameter(*root).is_some()
                    && let Some((value, ScalarType::Integer(integer))) =
                        formal_extent_snapshot(tables, *root)
                    && integer == *scalar_type
                {
                    push_tracked(value, integer, Some(*root));
                }
            });
        }
        if tracked.is_empty() {
            return Ok(Self {
                entries: Vec::new(),
            });
        }

        let rpo = graph.reverse_postorder()?;
        let block_count = machine.blocks.len();
        let mut reachable = crate::storage::places::InlineBitset::new();
        for &block in rpo {
            if let Some(block_index) = usize::try_from(block.get().saturating_sub(1))
                .ok()
                .filter(|block_index| *block_index < block_count)
            {
                reachable.insert(block_index);
            }
        }

        let value_count = tables.values.len();
        let mut const_int: Vec<Option<IntegerValue>> = vec![None; value_count];
        // For unsigned integer values `v`, `diff_bound[v] = Some((minuend, subtrahend))`
        // records that `0 <= v <= minuend - subtrahend` (from `ExactIntegerSubtract`,
        // preserved under unsigned division, right shift, and remainder), so
        // `subtrahend + v <= minuend`.
        let mut diff_bound: Vec<Option<(ValueId, ValueId)>> = vec![None; value_count];
        for &block_id in rpo {
            let block = &machine.blocks[usize::try_from(block_id.get() - 1).expect("dense block")];
            for operation in &block.operations {
                let Some(result) = operation.result.as_scalar() else {
                    continue;
                };
                let Some(at) = Self::value_slot(tables, result.id) else {
                    continue;
                };
                match &operation.kind {
                    terminal_psi::OperationKind::IntegerConstant { value } => {
                        const_int[at] = Some(*value);
                    }
                    terminal_psi::OperationKind::ExactIntegerSubtract { left, right, .. }
                        if matches!(
                            result.scalar_type,
                            ScalarType::Integer(int_ty) if int_ty.sign() == IntegerSign::Unsigned
                        ) =>
                    {
                        diff_bound[at] = Some((*left, *right));
                    }
                    terminal_psi::OperationKind::ExactIntegerDivide { left, .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { left, .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { value: left, .. }
                        if matches!(
                            result.scalar_type,
                            ScalarType::Integer(int_ty) if int_ty.sign() == IntegerSign::Unsigned
                        ) =>
                    {
                        if let Some(left_at) = Self::value_slot(tables, *left) {
                            diff_bound[at] = diff_bound[left_at];
                        }
                    }
                    terminal_psi::OperationKind::CpuSupports { .. }
                    | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                    | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                    | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                    | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                    | terminal_psi::OperationKind::PackedFloatUnary { .. }
                    | terminal_psi::OperationKind::PackedFloatBinary { .. }
                    | terminal_psi::OperationKind::PackedFloatTernary { .. }
                    | terminal_psi::OperationKind::ReadTaskRegister { .. }
                    | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                    | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                    | terminal_psi::OperationKind::ReadScalarApplication { .. }
                    | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                    | terminal_psi::OperationKind::MachineAddress { .. }
                    | terminal_psi::OperationKind::BorrowAt { .. }
                    | terminal_psi::OperationKind::UpgradeMutability { .. }
                    | terminal_psi::OperationKind::StorageAddress { .. }
                    | terminal_psi::OperationKind::StorageAlignment { .. }
                    | terminal_psi::OperationKind::FixedArrayLength { .. }
                    | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                    | terminal_psi::OperationKind::FxState { .. }
                    | terminal_psi::OperationKind::EstablishAccessReference { .. }
                    | terminal_psi::OperationKind::EstablishReference { .. }
                    | terminal_psi::OperationKind::ReleaseReference { .. }
                    | terminal_psi::OperationKind::EstablishScalarArray { .. }
                    | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                    | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                    | terminal_psi::OperationKind::SplitActivationClaim { .. }
                    | terminal_psi::OperationKind::MergeActivationClaim { .. }
                    | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                    | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                    | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                    | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                    | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                    | terminal_psi::OperationKind::ByteSequenceStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                    | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                    | terminal_psi::OperationKind::MoveStructuralField { .. }
                    | terminal_psi::OperationKind::StoreStructuralField { .. }
                    | terminal_psi::OperationKind::EstablishScalarCase { .. }
                    | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                    | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                    | terminal_psi::OperationKind::MoveStructuralValue { .. }
                    | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                    | terminal_psi::OperationKind::TransformContent { .. }
                    | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                    | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                    | terminal_psi::OperationKind::ByteSequenceLength { .. }
                    | terminal_psi::OperationKind::ByteSequenceRead { .. }
                    | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                    | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                    | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                    | terminal_psi::OperationKind::EstablishElementView { .. }
                    | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                    | terminal_psi::OperationKind::ElementViewLength { .. }
                    | terminal_psi::OperationKind::ElementViewRead { .. }
                    | terminal_psi::OperationKind::ElementViewSubslice { .. }
                    | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                    | terminal_psi::OperationKind::ElementViewWrite { .. }
                    | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                    | terminal_psi::OperationKind::EstablishRecord { .. }
                    | terminal_psi::OperationKind::SelectMachine { .. }
                    | terminal_psi::OperationKind::CallMachine { .. }
                    | terminal_psi::OperationKind::Call { .. }
                    | terminal_psi::OperationKind::CallUnit { .. }
                    | terminal_psi::OperationKind::CallStructuralScalar { .. }
                    | terminal_psi::OperationKind::CallStructural { .. }
                    | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
                    | terminal_psi::OperationKind::BoundaryCall { .. }
                    | terminal_psi::OperationKind::PortWrite { .. }
                    | terminal_psi::OperationKind::RegisterAccess { .. }
                    | terminal_psi::OperationKind::BooleanConstant { .. }
                    | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                    | terminal_psi::OperationKind::FloatResultPolicy { .. }
                    | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                    | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                    | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | terminal_psi::OperationKind::BooleanStructuralField { .. }
                    | terminal_psi::OperationKind::ScalarStructuralField { .. }
                    | terminal_psi::OperationKind::BooleanNot { .. }
                    | terminal_psi::OperationKind::BooleanEqual { .. }
                    | terminal_psi::OperationKind::IntegerEqual { .. }
                    | terminal_psi::OperationKind::IntegerLessThan { .. }
                    | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                    | terminal_psi::OperationKind::IntegerBitOp { .. }
                    | terminal_psi::OperationKind::IntegerWiden { .. }
                    | terminal_psi::OperationKind::IntegerExactCast { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                    | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                    | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                    | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                    | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                    | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::TrappingInteger { .. }
                    | terminal_psi::OperationKind::AtomicAccess { .. }
                    | terminal_psi::OperationKind::AtomicFence { .. } => {}
                }
            }
        }

        // Incoming arguments per reachable integer block parameter.
        let mut incoming: Vec<Option<(IntegerType, Vec<Option<ValueId>>)>> =
            vec![None; value_count];
        for &block_id in rpo {
            let block = &machine.blocks[usize::try_from(block_id.get() - 1).expect("dense block")];
            for param in &block.parameters {
                if let ScalarType::Integer(integer) = param.scalar_type
                    && let Some(at) = Self::value_slot(tables, param.id)
                {
                    incoming[at] = Some((integer, Vec::new()));
                }
            }
        }
        for &block_id in rpo {
            let block = &machine.blocks[usize::try_from(block_id.get() - 1).expect("dense block")];
            let mut record = |target: BlockId, args: &[ValueId]| {
                let Some(dest_pos) =
                    usize::try_from(target.get().saturating_sub(1))
                        .ok()
                        .filter(|block_index| {
                            *block_index < block_count && reachable.contains(*block_index)
                        })
                else {
                    return;
                };
                let dest = &machine.blocks[dest_pos];
                for (param_index, param) in dest.parameters.iter().enumerate() {
                    if let Some((_, rows)) =
                        Self::value_slot(tables, param.id).and_then(|at| incoming[at].as_mut())
                    {
                        rows.push(args.get(param_index).copied());
                    }
                }
            };
            match &block.terminator {
                terminal_psi::Terminator::Jump {
                    target, arguments, ..
                } => record(*target, arguments),
                terminal_psi::Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    record(when_true.target, &when_true.arguments);
                    record(when_false.target, &when_false.arguments);
                }
                terminal_psi::Terminator::StructuralCase { cases, .. } => {
                    for case in cases {
                        record(case.target, &[]);
                    }
                }
                terminal_psi::Terminator::EliminateEmpty { .. }
                | terminal_psi::Terminator::InvokeNoNormal { .. }
                | terminal_psi::Terminator::ExternalCompletion { .. }
                | terminal_psi::Terminator::Return { .. }
                | terminal_psi::Terminator::ReturnUnit { .. }
                | terminal_psi::Terminator::ReturnStructural { .. }
                | terminal_psi::Terminator::Crash { .. }
                | terminal_psi::Terminator::PrivilegeExit { .. } => {}
            }
        }

        let is_zero = |value: ValueId| -> bool {
            Self::value_slot(tables, value)
                .and_then(|at| const_int[at])
                .is_some_and(|int_value| {
                    matches!(
                        int_value,
                        IntegerValue::Unsigned(0) | IntegerValue::Signed(0)
                    )
                })
        };
        let is_nonneg_const = |value: ValueId| -> bool {
            Self::value_slot(tables, value)
                .and_then(|at| const_int[at])
                .is_some_and(|int_value| match int_value {
                    IntegerValue::Unsigned(_) => true,
                    IntegerValue::Signed(signed) => signed >= 0,
                })
        };
        let is_nonpos_const = |value: ValueId| -> bool {
            Self::value_slot(tables, value)
                .and_then(|at| const_int[at])
                .is_some_and(|int_value| match int_value {
                    IntegerValue::Unsigned(unsigned) => unsigned == 0,
                    IntegerValue::Signed(signed) => signed <= 0,
                })
        };

        #[derive(Clone, Copy)]
        enum MonotoneOpKind {
            UnsignedAdd {
                left: Option<usize>,
                right: Option<usize>,
                left_zero: bool,
                right_zero: bool,
                left_diff_minuend: Option<usize>,
                right_diff_minuend: Option<usize>,
            },
            SignedAdd {
                left: Option<usize>,
                right: Option<usize>,
                left_nonneg: bool,
                right_nonneg: bool,
                left_nonpos: bool,
                right_nonpos: bool,
            },
            UnsignedSub {
                left: Option<usize>,
                right_zero: bool,
            },
            SignedSub {
                left: Option<usize>,
                right_nonpos: bool,
                right_nonneg: bool,
            },
            UnsignedHiCopy {
                left: Option<usize>,
            },
            ViewLength {
                formal_place: semantic_vocabulary::PlaceId,
                exact: bool,
            },
        }

        #[derive(Clone, Copy)]
        struct MonotoneOp {
            res_slot: usize,
            integer: IntegerType,
            kind: MonotoneOpKind,
        }

        impl MonotoneOp {
            fn eval(
                &self,
                lower: &crate::storage::places::InlineBitset,
                upper: &crate::storage::places::InlineBitset,
                formal_view: Option<semantic_vocabulary::PlaceId>,
            ) -> (bool, bool) {
                let is_lower = |slot: Option<usize>| slot.is_some_and(|at| lower.contains(at));
                let is_upper = |slot: Option<usize>| slot.is_some_and(|at| upper.contains(at));
                match self.kind {
                    MonotoneOpKind::UnsignedAdd {
                        left,
                        right,
                        left_zero,
                        right_zero,
                        left_diff_minuend,
                        right_diff_minuend,
                    } => (
                        is_lower(left) || is_lower(right),
                        (is_upper(left) && right_zero)
                            || (is_upper(right) && left_zero)
                            || is_upper(left_diff_minuend)
                            || is_upper(right_diff_minuend),
                    ),
                    MonotoneOpKind::SignedAdd {
                        left,
                        right,
                        left_nonneg,
                        right_nonneg,
                        left_nonpos,
                        right_nonpos,
                    } => (
                        (is_lower(left) && right_nonneg) || (is_lower(right) && left_nonneg),
                        (is_upper(left) && right_nonpos) || (is_upper(right) && left_nonpos),
                    ),
                    MonotoneOpKind::UnsignedSub { left, right_zero } => {
                        (is_lower(left) && right_zero, is_upper(left))
                    }
                    MonotoneOpKind::SignedSub {
                        left,
                        right_nonpos,
                        right_nonneg,
                    } => (
                        is_lower(left) && right_nonpos,
                        is_upper(left) && right_nonneg,
                    ),
                    MonotoneOpKind::UnsignedHiCopy { left } => (false, is_upper(left)),
                    MonotoneOpKind::ViewLength {
                        formal_place,
                        exact,
                    } => {
                        if Some(formal_place) == formal_view {
                            (exact, true)
                        } else {
                            (false, false)
                        }
                    }
                }
            }

            fn push_dep_edges(&self, op_index: usize, dep_edges: &mut Vec<(usize, u32)>) {
                let tag = (op_index as u32) << 1;
                let mut add = |slot: Option<usize>| {
                    if let Some(at) = slot {
                        dep_edges.push((at, tag));
                    }
                };
                match self.kind {
                    MonotoneOpKind::UnsignedAdd {
                        left,
                        right,
                        left_diff_minuend,
                        right_diff_minuend,
                        ..
                    } => {
                        add(left);
                        add(right);
                        add(left_diff_minuend);
                        add(right_diff_minuend);
                    }
                    MonotoneOpKind::SignedAdd { left, right, .. } => {
                        add(left);
                        add(right);
                    }
                    MonotoneOpKind::UnsignedSub { left, .. }
                    | MonotoneOpKind::SignedSub { left, .. }
                    | MonotoneOpKind::UnsignedHiCopy { left } => add(left),
                    MonotoneOpKind::ViewLength { .. } => {}
                }
            }
        }

        // Pre-extract monotone-relevant operations once in RPO order rather than
        // rescanning every operation in the machine for each input and round.
        let mut monotone_ops: Vec<MonotoneOp> = Vec::new();
        for &block_id in rpo {
            let block = &machine.blocks[usize::try_from(block_id.get() - 1).expect("dense block")];
            for operation in &block.operations {
                let Some(result) = operation.result.as_scalar() else {
                    continue;
                };
                let ScalarType::Integer(integer) = result.scalar_type else {
                    continue;
                };
                let Some(res_slot) = Self::value_slot(tables, result.id) else {
                    continue;
                };
                let diff_minuend = |base: ValueId, delta: ValueId| -> Option<usize> {
                    Self::value_slot(tables, delta)
                        .and_then(|at| diff_bound[at])
                        .filter(|&(_, subtrahend)| subtrahend == base)
                        .and_then(|(minuend, _)| Self::value_slot(tables, minuend))
                };
                let kind = match &operation.kind {
                    terminal_psi::OperationKind::ExactIntegerAdd { left, right, .. } => {
                        match integer.sign() {
                            IntegerSign::Unsigned => Some(MonotoneOpKind::UnsignedAdd {
                                left: Self::value_slot(tables, *left),
                                right: Self::value_slot(tables, *right),
                                left_zero: is_zero(*left),
                                right_zero: is_zero(*right),
                                left_diff_minuend: diff_minuend(*left, *right),
                                right_diff_minuend: diff_minuend(*right, *left),
                            }),
                            IntegerSign::Signed => Some(MonotoneOpKind::SignedAdd {
                                left: Self::value_slot(tables, *left),
                                right: Self::value_slot(tables, *right),
                                left_nonneg: is_nonneg_const(*left),
                                right_nonneg: is_nonneg_const(*right),
                                left_nonpos: is_nonpos_const(*left),
                                right_nonpos: is_nonpos_const(*right),
                            }),
                        }
                    }
                    terminal_psi::OperationKind::ExactIntegerSubtract { left, right, .. } => {
                        match integer.sign() {
                            IntegerSign::Unsigned => Some(MonotoneOpKind::UnsignedSub {
                                left: Self::value_slot(tables, *left),
                                right_zero: is_zero(*right),
                            }),
                            IntegerSign::Signed => Some(MonotoneOpKind::SignedSub {
                                left: Self::value_slot(tables, *left),
                                right_nonpos: is_nonpos_const(*right),
                                right_nonneg: is_nonneg_const(*right),
                            }),
                        }
                    }
                    terminal_psi::OperationKind::ExactIntegerDivide { left, .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { left, .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { value: left, .. }
                        if integer.sign() == IntegerSign::Unsigned =>
                    {
                        Some(MonotoneOpKind::UnsignedHiCopy {
                            left: Self::value_slot(tables, *left),
                        })
                    }
                    terminal_psi::OperationKind::ByteSequenceLength { source }
                    | terminal_psi::OperationKind::ElementViewLength { source }
                        if source.path.is_empty() =>
                    {
                        match view_roots.root(machine, source.place) {
                            Some(ViewRoot::Formal { place, exact }) => {
                                Some(MonotoneOpKind::ViewLength {
                                    formal_place: place,
                                    exact,
                                })
                            }
                            _ => None,
                        }
                    }
                    terminal_psi::OperationKind::CpuSupports { .. }
                    | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                    | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                    | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                    | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                    | terminal_psi::OperationKind::PackedFloatUnary { .. }
                    | terminal_psi::OperationKind::PackedFloatBinary { .. }
                    | terminal_psi::OperationKind::PackedFloatTernary { .. }
                    | terminal_psi::OperationKind::ReadTaskRegister { .. }
                    | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                    | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                    | terminal_psi::OperationKind::ReadScalarApplication { .. }
                    | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                    | terminal_psi::OperationKind::MachineAddress { .. }
                    | terminal_psi::OperationKind::BorrowAt { .. }
                    | terminal_psi::OperationKind::UpgradeMutability { .. }
                    | terminal_psi::OperationKind::StorageAddress { .. }
                    | terminal_psi::OperationKind::StorageAlignment { .. }
                    | terminal_psi::OperationKind::FixedArrayLength { .. }
                    | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                    | terminal_psi::OperationKind::FxState { .. }
                    | terminal_psi::OperationKind::EstablishAccessReference { .. }
                    | terminal_psi::OperationKind::EstablishReference { .. }
                    | terminal_psi::OperationKind::ReleaseReference { .. }
                    | terminal_psi::OperationKind::EstablishScalarArray { .. }
                    | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                    | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                    | terminal_psi::OperationKind::SplitActivationClaim { .. }
                    | terminal_psi::OperationKind::MergeActivationClaim { .. }
                    | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                    | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                    | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                    | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                    | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                    | terminal_psi::OperationKind::ByteSequenceStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                    | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                    | terminal_psi::OperationKind::MoveStructuralField { .. }
                    | terminal_psi::OperationKind::StoreStructuralField { .. }
                    | terminal_psi::OperationKind::EstablishScalarCase { .. }
                    | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                    | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                    | terminal_psi::OperationKind::MoveStructuralValue { .. }
                    | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                    | terminal_psi::OperationKind::TransformContent { .. }
                    | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                    | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                    | terminal_psi::OperationKind::ByteSequenceLength { .. }
                    | terminal_psi::OperationKind::ByteSequenceRead { .. }
                    | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                    | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                    | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                    | terminal_psi::OperationKind::EstablishElementView { .. }
                    | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                    | terminal_psi::OperationKind::ElementViewLength { .. }
                    | terminal_psi::OperationKind::ElementViewRead { .. }
                    | terminal_psi::OperationKind::ElementViewSubslice { .. }
                    | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                    | terminal_psi::OperationKind::ElementViewWrite { .. }
                    | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                    | terminal_psi::OperationKind::EstablishRecord { .. }
                    | terminal_psi::OperationKind::SelectMachine { .. }
                    | terminal_psi::OperationKind::CallMachine { .. }
                    | terminal_psi::OperationKind::Call { .. }
                    | terminal_psi::OperationKind::CallUnit { .. }
                    | terminal_psi::OperationKind::CallStructuralScalar { .. }
                    | terminal_psi::OperationKind::CallStructural { .. }
                    | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
                    | terminal_psi::OperationKind::BoundaryCall { .. }
                    | terminal_psi::OperationKind::PortWrite { .. }
                    | terminal_psi::OperationKind::RegisterAccess { .. }
                    | terminal_psi::OperationKind::IntegerConstant { .. }
                    | terminal_psi::OperationKind::BooleanConstant { .. }
                    | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                    | terminal_psi::OperationKind::FloatResultPolicy { .. }
                    | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                    | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                    | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | terminal_psi::OperationKind::BooleanStructuralField { .. }
                    | terminal_psi::OperationKind::ScalarStructuralField { .. }
                    | terminal_psi::OperationKind::BooleanNot { .. }
                    | terminal_psi::OperationKind::BooleanEqual { .. }
                    | terminal_psi::OperationKind::IntegerEqual { .. }
                    | terminal_psi::OperationKind::IntegerLessThan { .. }
                    | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                    | terminal_psi::OperationKind::IntegerBitOp { .. }
                    | terminal_psi::OperationKind::IntegerWiden { .. }
                    | terminal_psi::OperationKind::IntegerExactCast { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                    | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                    | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                    | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::TrappingInteger { .. }
                    | terminal_psi::OperationKind::AtomicAccess { .. }
                    | terminal_psi::OperationKind::AtomicFence { .. } => None,
                };
                if let Some(kind) = kind {
                    monotone_ops.push(MonotoneOp {
                        res_slot,
                        integer,
                        kind,
                    });
                }
            }
        }

        let incoming_slots: Vec<Option<(IntegerType, Vec<Option<usize>>)>> = incoming
            .into_iter()
            .map(|row| {
                row.map(|(integer, args)| {
                    let resolved = args
                        .into_iter()
                        .map(|arg| arg.and_then(|value_id| Self::value_slot(tables, value_id)))
                        .collect();
                    (integer, resolved)
                })
            })
            .collect();

        let mut entries = Vec::with_capacity(tracked.len());
        let mut worklist: Vec<usize> = Vec::new();
        let mut in_worklist = crate::storage::places::InlineBitset::new();
        let mut params: Vec<usize> = Vec::new();
        let mut relevant_ops: Vec<MonotoneOp> = Vec::new();
        let mut dep_edges: Vec<(usize, u32)> = Vec::new();
        let mut dep_offsets: Vec<usize> = Vec::new();
        let mut dep_targets: Vec<u32> = Vec::new();
        for (input_val, integer, formal_view) in tracked {
            let Some(input_slot) = Self::value_slot(tables, input_val) else {
                continue;
            };
            let mut lower = crate::storage::places::InlineBitset::new();
            let mut upper = crate::storage::places::InlineBitset::new();
            lower.insert(input_slot);
            upper.insert(input_slot);

            // Start block parameters of matching integer type optimistically.
            params.clear();
            for (slot, row) in incoming_slots.iter().enumerate() {
                if let Some((param_int, args)) = row
                    && *param_int == integer
                    && !args.is_empty()
                {
                    lower.insert(slot);
                    upper.insert(slot);
                    params.push(slot);
                }
            }
            if params.is_empty() {
                continue;
            }

            let target_scalar = ScalarType::Integer(integer);
            relevant_ops.clear();
            relevant_ops.extend(
                monotone_ops
                    .iter()
                    .copied()
                    .filter(|operation| operation.integer == integer),
            );

            // Round 1: evaluate relevant ops in RPO order, then meet parameters.
            for operation in &relevant_ops {
                let (new_lo, new_hi) = operation.eval(&lower, &upper, formal_view);
                lower.set(operation.res_slot, new_lo);
                upper.set(operation.res_slot, new_hi);
            }
            worklist.clear();
            in_worklist.clear_dirty();
            for &slot in &params {
                let Some((_, args)) = &incoming_slots[slot] else {
                    continue;
                };
                let prev_lo = lower.contains(slot);
                let prev_hi = upper.contains(slot);
                let new_lo = prev_lo
                    && args
                        .iter()
                        .all(|arg| arg.is_some_and(|at| lower.contains(at)));
                let new_hi = prev_hi
                    && args
                        .iter()
                        .all(|arg| arg.is_some_and(|at| upper.contains(at)));
                if new_lo != prev_lo || new_hi != prev_hi {
                    lower.set(slot, new_lo);
                    upper.set(slot, new_hi);
                    in_worklist.insert(slot);
                    worklist.push(slot);
                }
            }

            // Subsequent narrowing: values only drop from `true` to `false`, so
            // propagate drops along a flat dependency CSR worklist (at most 2 pops per value).
            if !worklist.is_empty() {
                dep_edges.clear();
                for (op_index, operation) in relevant_ops.iter().enumerate() {
                    operation.push_dep_edges(op_index, &mut dep_edges);
                }
                for (param_index, &slot) in params.iter().enumerate() {
                    if let Some((_, args)) = &incoming_slots[slot] {
                        let tag = ((param_index as u32) << 1) | 1;
                        for &arg in args {
                            if let Some(at) = arg {
                                dep_edges.push((at, tag));
                            }
                        }
                    }
                }
                dep_edges.sort_unstable();
                dep_edges.dedup();
                dep_offsets.clear();
                dep_offsets.resize(value_count + 1, 0);
                for &(source_slot, _) in &dep_edges {
                    dep_offsets[source_slot + 1] += 1;
                }
                for slot in 0..value_count {
                    dep_offsets[slot + 1] += dep_offsets[slot];
                }
                dep_targets.clear();
                dep_targets.extend(dep_edges.iter().map(|&(_, tag)| tag));

                while let Some(source_slot) = worklist.pop() {
                    in_worklist.remove(source_slot);
                    let dep_start = dep_offsets[source_slot];
                    let dep_end = dep_offsets[source_slot + 1];
                    for &tag in &dep_targets[dep_start..dep_end] {
                        let dep_index = (tag >> 1) as usize;
                        if (tag & 1) == 0 {
                            let operation = relevant_ops[dep_index];
                            let (new_lo, new_hi) = operation.eval(&lower, &upper, formal_view);
                            if new_lo != lower.contains(operation.res_slot)
                                || new_hi != upper.contains(operation.res_slot)
                            {
                                lower.set(operation.res_slot, new_lo);
                                upper.set(operation.res_slot, new_hi);
                                if in_worklist.insert(operation.res_slot) {
                                    worklist.push(operation.res_slot);
                                }
                            }
                        } else {
                            let param_slot = params[dep_index];
                            let Some((_, args)) = &incoming_slots[param_slot] else {
                                continue;
                            };
                            let prev_lo = lower.contains(param_slot);
                            let prev_hi = upper.contains(param_slot);
                            let new_lo = prev_lo
                                && args
                                    .iter()
                                    .all(|arg| arg.is_some_and(|at| lower.contains(at)));
                            let new_hi = prev_hi
                                && args
                                    .iter()
                                    .all(|arg| arg.is_some_and(|at| upper.contains(at)));
                            if new_lo != prev_lo || new_hi != prev_hi {
                                lower.set(param_slot, new_lo);
                                upper.set(param_slot, new_hi);
                                if in_worklist.insert(param_slot) {
                                    worklist.push(param_slot);
                                }
                            }
                        }
                    }
                }
            }

            if params
                .iter()
                .any(|&slot| lower.contains(slot) || upper.contains(slot))
            {
                entries.push((input_val, target_scalar, lower, upper));
            }
        }
        Ok(Self { entries })
    }

    fn bounds_for(&self, join: &terminal_psi::Block) -> Vec<Proposition> {
        if self.entries.is_empty() || join.parameters.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for param in &join.parameters {
            let Some(slot) = usize::try_from(param.id.get().saturating_sub(1)).ok() else {
                continue;
            };
            for (input_val, scalar_type, lower, upper) in &self.entries {
                if param.scalar_type != *scalar_type || param.id == *input_val {
                    continue;
                }
                let has_lower = lower.contains(slot);
                let has_upper = upper.contains(slot);
                let param_term = ScalarTerm::value(param.id, *scalar_type);
                let input_term = ScalarTerm::value(*input_val, *scalar_type);
                match (has_lower, has_upper) {
                    (true, true) => out.push(Proposition::Equal(param_term, input_term)),
                    (true, false) => out.push(Proposition::LessOrEqual(input_term, param_term)),
                    (false, true) => out.push(Proposition::LessOrEqual(param_term, input_term)),
                    (false, false) => {}
                }
            }
        }
        out
    }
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
    for (param_index, (param, &entry_arg)) in head.parameters.iter().zip(arguments).enumerate() {
        let forwarded_everywhere = machine.blocks.iter().all(|block| match &block.terminator {
            terminal_psi::Terminator::Jump {
                target: target_block,
                arguments: args,
                ..
            } if *target_block == head.id && block.id != machine.entry => {
                args.get(param_index) == Some(&param.id)
                    || args.get(param_index) == Some(&entry_arg)
            }
            terminal_psi::Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => [when_true, when_false].into_iter().all(|succ| {
                succ.target != head.id
                    || block.id == machine.entry
                    || succ.arguments.get(param_index) == Some(&param.id)
                    || succ.arguments.get(param_index) == Some(&entry_arg)
            }),
            terminal_psi::Terminator::EliminateEmpty { .. }
            | terminal_psi::Terminator::InvokeNoNormal { .. }
            | terminal_psi::Terminator::ExternalCompletion { .. }
            | terminal_psi::Terminator::Jump { .. }
            | terminal_psi::Terminator::StructuralCase { .. }
            | terminal_psi::Terminator::Return { .. }
            | terminal_psi::Terminator::ReturnUnit { .. }
            | terminal_psi::Terminator::ReturnStructural { .. }
            | terminal_psi::Terminator::Crash { .. }
            | terminal_psi::Terminator::PrivilegeExit { .. } => true,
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
                term @ Proposition::Truth
                | term @ Proposition::Falsehood
                | term @ Proposition::Atom(_)
                | term @ Proposition::CpuSupports(_)
                | term @ Proposition::Equal(..)
                | term @ Proposition::LessThan(..)
                | term @ Proposition::LessOrEqual(..)
                | term @ Proposition::IntegerMathEqual(..)
                | term @ Proposition::IntegerMathLessThan(..)
                | term @ Proposition::IntegerMathLessOrEqual(..)
                | term @ Proposition::IeeeFloatComparison { .. }
                | term @ Proposition::ScalarIeeeFloatComparison { .. }
                | term @ Proposition::StructuralCaseMembership { .. }
                | term @ Proposition::Disjunction(_)
                | term @ Proposition::Implication { .. }
                | term @ Proposition::ContentConservation(_)
                | term @ Proposition::FloatIntegerConversion(_)
                | term @ Proposition::IeeeFloatIntegerExact { .. }
                | term @ Proposition::IntegerIeeeFloatExact { .. }
                | term @ Proposition::DeclarationIdentity(_)
                | term @ Proposition::IsMere(_)
                | term @ Proposition::Squash(_)
                | term @ Proposition::Boxed(_)
                | term @ Proposition::Universal { .. }
                | term @ Proposition::PortWritten { .. }
                | term @ Proposition::ModelSpecificWritten { .. } => std::slice::from_ref(term),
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
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(_)
                    | ScalarTerm::BooleanField { .. }
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::IeeeFloatField { .. }
                    | ScalarTerm::ViewExtent { .. }
                    | ScalarTerm::Boolean(_)
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. }
                    | ScalarTerm::IntegerEqual { .. }
                    | ScalarTerm::IntegerLessThan { .. }
                    | ScalarTerm::IntegerLessOrEqual { .. }
                    | ScalarTerm::IntegerBitwiseAnd { .. }
                    | ScalarTerm::IntegerBitwiseNot { .. }
                    | ScalarTerm::IntegerWiden { .. }
                    | ScalarTerm::IntegerExactCast { .. }
                    | ScalarTerm::IntegerBitwiseOr { .. }
                    | ScalarTerm::IntegerBitwiseXor { .. }
                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerShiftLeft { .. }
                    | ScalarTerm::ExactIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerDivide { .. }
                    | ScalarTerm::ExactIntegerRemainder { .. }
                    | ScalarTerm::WrappingIntegerDivide { .. }
                    | ScalarTerm::WrappingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerDivide { .. }
                    | ScalarTerm::SaturatingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::IeeeFloatBits { .. } => {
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
            current.remap_value_ids(|value_id| {
                if let Some(arg_index) = arguments.iter().position(|argument| *argument == value_id)
                {
                    head.parameters[arg_index].id
                } else {
                    bound = false;
                    value_id
                }
            });
            if bound && current != *side {
                candidates.push(Proposition::Equal(current, side.clone()));
            }
        }
    }
    (!candidates.is_empty()).then(|| connective(candidates, true))
}

type LiteralBoundPair = (
    Option<semantic_vocabulary::IntegerValue>,
    Option<semantic_vocabulary::IntegerValue>,
);

struct ArgumentBoundsLookup {
    entries: Vec<(ValueId, LiteralBoundPair)>, // Insertion-ordered (value, (lower, upper)); linearly scanned up to INLINE_LIMIT.
    slots: Vec<u32>, // Open-addressed power-of-two table into entries (EMPTY_SLOT when vacant); allocated once entries > INLINE_LIMIT.
}

impl ArgumentBoundsLookup {
    const INLINE_LIMIT: usize = 16;
    const EMPTY_SLOT: u32 = u32::MAX;

    fn encode_slot(entry_index: usize) -> u32 {
        u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != Self::EMPTY_SLOT)
            .expect("ArgumentBoundsLookup entry index fits in u32 slot")
    }

    fn hash_value_id(value_id: ValueId) -> usize {
        let mixed = value_id.get().wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9) as usize
    }

    fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            slots: Vec::new(),
        }
    }

    fn rebuild(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![Self::EMPTY_SLOT; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, &(value_id, _)) in self.entries.iter().enumerate() {
            let mut bucket = Self::hash_value_id(value_id) & slot_mask;
            while next_slots[bucket] != Self::EMPTY_SLOT {
                bucket = (bucket + 1) & slot_mask;
            }
            next_slots[bucket] = Self::encode_slot(entry_index);
        }
        self.slots = next_slots;
    }

    fn get(&self, value_id: ValueId) -> Option<LiteralBoundPair> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .find(|&&(known, _)| known == value_id)
                .map(|&(_, bounds)| bounds);
        }
        let slot_mask = self.slots.len() - 1;
        let mut bucket = Self::hash_value_id(value_id) & slot_mask;
        while self.slots[bucket] != Self::EMPTY_SLOT {
            let entry_index = self.slots[bucket] as usize;
            let (known, bounds) = self.entries[entry_index];
            if known == value_id {
                return Some(bounds);
            }
            bucket = (bucket + 1) & slot_mask;
        }
        None
    }

    fn insert(&mut self, value_id: ValueId, bounds: LiteralBoundPair) {
        let entry_index = self.entries.len();
        self.entries.push((value_id, bounds));
        if self.slots.is_empty() {
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild(64);
            }
            return;
        }
        if self.entries.len() * 10 >= self.slots.len() * 7 {
            self.rebuild(self.slots.len() * 2);
            return;
        }
        let slot_mask = self.slots.len() - 1;
        let mut bucket = Self::hash_value_id(value_id) & slot_mask;
        while self.slots[bucket] != Self::EMPTY_SLOT {
            bucket = (bucket + 1) & slot_mask;
        }
        self.slots[bucket] = Self::encode_slot(entry_index);
    }
}

/// Computes literal integer bounds for each incoming argument and states them on its
/// join parameter. Unfolding expressions like `(x & 32) as u8 as u64` into block
/// assumptions loses their operation axioms, so we derive inclusive bounds at the edge
/// with the same prover (`control_flow.md`) and re-verify them on every arrival.
fn argument_bounds(
    id: MachineId,
    tables: &MachineTables,
    graph: &Graph,
    knowledge: &mut crate::KnowledgeIndex,
    context: &PropositionContext,
    join: &terminal_psi::Block,
    edge: EdgeId,
    at_edge: ProgramPoint,
    arguments: &[ValueId],
    activity: &mut crate::ProofSearchActivity,
) -> Vec<Proposition> {
    let mut bounds = Vec::new();
    let mut unique_inline = [ValueId::new(1).expect("valid placeholder ValueId"); 16];
    let mut unique_inline_len = 0usize;
    let mut unique_overflow = Vec::new();
    let mut int_param_count = 0usize;
    for (parameter, &argument) in join.parameters.iter().zip(arguments) {
        if !matches!(parameter.scalar_type, ScalarType::Integer(_)) {
            continue;
        }
        int_param_count += 1;
        let already = if unique_overflow.is_empty() {
            unique_inline[..unique_inline_len].contains(&argument)
        } else {
            unique_inline.contains(&argument) || unique_overflow.contains(&argument)
        };
        if !already {
            if unique_overflow.is_empty() && unique_inline_len < unique_inline.len() {
                unique_inline[unique_inline_len] = argument;
                unique_inline_len += 1;
            } else {
                unique_overflow.push(argument);
            }
        }
    }
    if int_param_count == 0 {
        return bounds;
    }
    let mut seen = ArgumentBoundsLookup::with_capacity(int_param_count);
    // When an edge carries 2+ distinct integer arguments, prepare one shared
    // `Prover` over their union component instead of rebuilding `Known::prepare`
    // separately for every argument.
    if unique_inline_len >= 2 {
        let mut combined_buf = Vec::new();
        let combined: &[ValueId] = if unique_overflow.is_empty() {
            &unique_inline[..unique_inline_len]
        } else {
            combined_buf.reserve(unique_inline_len + unique_overflow.len());
            combined_buf.extend_from_slice(&unique_inline[..unique_inline_len]);
            combined_buf.extend_from_slice(&unique_overflow);
            &combined_buf
        };
        if let Ok(known) = knowledge.narrowed_for_values(
            graph,
            tables,
            id,
            Construct::Edge(edge),
            at_edge,
            combined,
        ) {
            let mut prover = crate::prove::Prover::from_slice(
                context,
                crate::prove::PropositionSlice::Borrowed(&known.assumptions),
                &known.axioms,
                &tables.values,
                activity,
            );
            for &argument in combined {
                let computed = prover.literal_bounds(argument);
                seen.insert(argument, computed);
            }
            prover.recycle_scratch();
        }
    }
    for (parameter, argument) in join.parameters.iter().zip(arguments) {
        let ScalarType::Integer(integer) = parameter.scalar_type else {
            continue;
        };
        let subject = ScalarTerm::value(parameter.id, parameter.scalar_type);
        let literal = |value| ScalarTerm::Integer {
            scalar_type: integer,
            value,
        };
        let (lower, upper) = if let Some(reused) = seen.get(*argument) {
            reused
        } else {
            let Ok(known) = knowledge.narrowed_for_values(
                graph,
                tables,
                id,
                Construct::Edge(edge),
                at_edge,
                &[*argument],
            ) else {
                seen.insert(*argument, (None, None));
                continue;
            };
            let mut prover = crate::prove::Prover::from_slice(
                context,
                crate::prove::PropositionSlice::Borrowed(&known.assumptions),
                &known.axioms,
                &tables.values,
                activity,
            );
            let computed = prover.literal_bounds(*argument);
            prover.recycle_scratch();
            seen.insert(*argument, computed);
            computed
        };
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
fn is_pure_scalar_term(term: &ScalarTerm) -> bool {
    match term {
        ScalarTerm::Value { .. } | ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. } => true,
        ScalarTerm::BooleanNot { operand } => is_pure_scalar_term(operand),
        ScalarTerm::BooleanEqual { left, right }
        | ScalarTerm::IntegerEqual { left, right, .. }
        | ScalarTerm::IntegerLessThan { left, right, .. }
        | ScalarTerm::IntegerLessOrEqual { left, right, .. }
        | ScalarTerm::IntegerBitwiseAnd { left, right, .. }
        | ScalarTerm::IntegerBitwiseOr { left, right, .. }
        | ScalarTerm::IntegerBitwiseXor { left, right, .. } => {
            is_pure_scalar_term(left) && is_pure_scalar_term(right)
        }
        ScalarTerm::WrappingIntegerShiftLeft { value, count, .. }
        | ScalarTerm::WrappingIntegerShiftRight { value, count, .. }
        | ScalarTerm::ExactIntegerShiftLeft { value, count, .. }
        | ScalarTerm::ExactIntegerShiftRight { value, count, .. } => {
            is_pure_scalar_term(value) && is_pure_scalar_term(count)
        }
        ScalarTerm::ExactIntegerAdd { left, right, .. }
        | ScalarTerm::ExactIntegerSubtract { left, right, .. }
        | ScalarTerm::ExactIntegerMultiply { left, right, .. }
        | ScalarTerm::ExactIntegerDivide { left, right, .. }
        | ScalarTerm::ExactIntegerRemainder { left, right, .. }
        | ScalarTerm::WrappingIntegerDivide { left, right, .. }
        | ScalarTerm::WrappingIntegerRemainder { left, right, .. }
        | ScalarTerm::SaturatingIntegerDivide { left, right, .. }
        | ScalarTerm::SaturatingIntegerRemainder { left, right, .. }
        | ScalarTerm::WrappingIntegerAdd { left, right, .. }
        | ScalarTerm::SaturatingIntegerAdd { left, right, .. }
        | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
        | ScalarTerm::SaturatingIntegerSubtract { left, right, .. }
        | ScalarTerm::WrappingIntegerMultiply { left, right, .. }
        | ScalarTerm::SaturatingIntegerMultiply { left, right, .. } => {
            is_pure_scalar_term(left) && is_pure_scalar_term(right)
        }
        ScalarTerm::IntegerBitwiseNot { operand, .. }
        | ScalarTerm::IntegerWiden { operand, .. }
        | ScalarTerm::IntegerExactCast { operand, .. } => is_pure_scalar_term(operand),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::IeeeFloatBits { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. } => false,
    }
}

fn is_pure_scalar_renameable(proposition: &Proposition, tables: &MachineTables) -> bool {
    let mut ok = true;
    fn check_prop(proposition: &Proposition, ok: &mut bool) {
        if !*ok {
            return;
        }
        match proposition {
            Proposition::Truth | Proposition::Falsehood | Proposition::CpuSupports(_) => {}
            Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                for part in parts {
                    check_prop(part, ok);
                }
            }
            Proposition::Equal(left, right) => {
                if matches!(left, ScalarTerm::Boolean(_))
                    || matches!(right, ScalarTerm::Boolean(_))
                    || !is_pure_scalar_term(left)
                    || !is_pure_scalar_term(right)
                {
                    *ok = false;
                }
            }
            Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
                if !is_pure_scalar_term(left) || !is_pure_scalar_term(right) {
                    *ok = false;
                }
            }
            Proposition::IntegerMathLessThan(..) | Proposition::IntegerMathLessOrEqual(..) => {
                proposition.visit_scalar_terms(|term| {
                    if *ok && !is_pure_scalar_term(term) {
                        *ok = false;
                    }
                });
            }
            Proposition::Atom(_)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => *ok = false,
        }
    }
    check_prop(proposition, &mut ok);
    if !ok {
        return false;
    }
    proposition.visit_value_ids(|value| {
        if ok
            && matches!(
                tables.values.get(value).map(|row| row.origin),
                Some(terminal_check_tables::values::ValueOrigin::StorageContent {
                    after: None,
                    ..
                }) | None
            )
        {
            ok = false;
        }
    });
    ok
}

pub(super) struct PreparedTargetPredicate {
    fact: terminal_check_tables::FactId,
    predicate: Proposition,
    has_structural_term: bool,
    pure_scalar_renameable: bool,
    entry_reads: Vec<crate::places::bindings::join::EntryRead>,
}

pub(super) fn arrival_goal_reusing<'a>(
    lowered: &TerminalMachine,
    id: MachineId,
    obligation: ObligationId,
    edge: EdgeId,
    tables: &MachineTables,
    storage: &crate::places::Storage<'a>,
    invariants: &[ScalarBlockInvariant],
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    predicates: Option<&BlockPredicates<'_>>,
    prepared_targets: &mut [Option<PreparedTargetPredicate>],
) -> Checked<Proposition> {
    arrival_goal_inner(
        lowered,
        id,
        obligation,
        edge,
        tables,
        storage,
        invariants,
        references,
        predicates,
        Some(prepared_targets),
    )
}

pub(crate) fn arrival_goal<'a>(
    lowered: &TerminalMachine,
    id: MachineId,
    obligation: ObligationId,
    edge: EdgeId,
    tables: &MachineTables,
    storage: &crate::places::Storage<'a>,
    invariants: &[ScalarBlockInvariant],
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    predicates: Option<&BlockPredicates<'_>>,
) -> Checked<Proposition> {
    arrival_goal_inner(
        lowered, id, obligation, edge, tables, storage, invariants, references, predicates, None,
    )
}

fn arrival_goal_inner<'a>(
    lowered: &TerminalMachine,
    id: MachineId,
    obligation: ObligationId,
    edge: EdgeId,
    tables: &MachineTables,
    storage: &crate::places::Storage<'a>,
    invariants: &[ScalarBlockInvariant],
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    predicates: Option<&BlockPredicates<'_>>,
    prepared_targets: Option<&mut [Option<PreparedTargetPredicate>]>,
) -> Checked<Proposition> {
    let concerns = Construct::Obligation(obligation);
    let (target, arguments, structural) = storage.arrival(edge, concerns)?;
    let row = match predicates {
        Some(index) => index.row(target),
        None => predicate_row(tables, target),
    };
    let Some(row) = row else {
        return Ok(Proposition::Truth);
    };
    let join = block(lowered, target).ok_or_else(|| {
        refusal(
            RefusalReason::ForeignIdentity,
            id,
            concerns,
            "the arrival enters a block past the end",
        )
    })?;
    let target_slot = usize::try_from(target.get() - 1).unwrap_or(usize::MAX);
    let fact = tables
        .knowledge
        .get(row)
        .map(|entry| entry.proposition)
        .ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                concerns,
                "a join predicate row has no proposition",
            )
        })?;
    let owned_target;
    let prepared = if let Some(slots) = prepared_targets
        && let Some(slot) = slots.get_mut(target_slot)
    {
        let cached_matches = matches!(slot.as_ref(), Some(entry) if entry.fact == fact);
        if !cached_matches {
            let predicate = tables.propositions.get(fact).ok_or_else(|| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "a join predicate row has no proposition",
                )
            })?;
            let mut has_structural_term = false;
            let mut entry_reads = Vec::new();
            let pure_scalar_renameable = is_pure_scalar_renameable(&predicate, tables);
            if !matches!(predicate, Proposition::Truth) {
                predicate.visit_scalar_terms(|term| {
                    if matches!(term, ScalarTerm::StructuralRead { .. }) {
                        has_structural_term = true;
                    }
                });
                for read in storage.entry_reads(join)? {
                    if predicate.any_value_id(|value| value == read.value) {
                        entry_reads.push(read);
                    }
                }
            }
            *slot = Some(PreparedTargetPredicate {
                fact,
                predicate,
                has_structural_term,
                pure_scalar_renameable,
                entry_reads,
            });
        }
        slot.as_ref().expect("populated target predicate")
    } else {
        let predicate = tables.propositions.get(fact).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                concerns,
                "a join predicate row has no proposition",
            )
        })?;
        let mut has_structural_term = false;
        let mut entry_reads = Vec::new();
        let pure_scalar_renameable = is_pure_scalar_renameable(&predicate, tables);
        if !matches!(predicate, Proposition::Truth) {
            predicate.visit_scalar_terms(|term| {
                if matches!(term, ScalarTerm::StructuralRead { .. }) {
                    has_structural_term = true;
                }
            });
            for read in storage.entry_reads(join)? {
                if predicate.any_value_id(|value| value == read.value) {
                    entry_reads.push(read);
                }
            }
        }
        owned_target = PreparedTargetPredicate {
            fact,
            predicate,
            has_structural_term,
            pure_scalar_renameable,
            entry_reads,
        };
        &owned_target
    };
    let predicate = &prepared.predicate;
    if matches!(predicate, Proposition::Truth) {
        return Ok(Proposition::Truth);
    }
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
        .map(|(formal, term)| {
            if term.scalar_type() == formal.scalar_type {
                Ok((formal.id, term.clone()))
            } else {
                Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    concerns,
                    "erased arrival actual type differs from the join formal",
                ))
            }
        })
        .collect::<Checked<Vec<_>>>()?;
    let renaming: Vec<(ValueId, ValueId)> = join
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .zip(arguments.iter().copied())
        .collect();
    let entry_reads = prepared.entry_reads.as_slice();
    // Keep the original declared invariant as an arrival goal alongside substituted facts.
    let original = match predicates {
        Some(index) => index.authored(target),
        None => invariants
            .iter()
            .find(|row| row.machine == id && row.header == target),
    };
    if original.is_none()
        && erased_bindings.is_empty()
        && entry_reads.is_empty()
        && !prepared.has_structural_term
        && ((join.structural_parameters.is_empty() && structural.is_empty())
            || (prepared.pure_scalar_renameable
                && join
                    .parameters
                    .iter()
                    .zip(arguments)
                    .all(|(formal, &actual)| {
                        formal.id == actual
                            || tables.values.get(actual).is_some_and(|row| {
                                row.scalar_type == formal.scalar_type
                                    && !matches!(
                                        row.origin,
                                        terminal_check_tables::values::ValueOrigin::StorageContent {
                                            after: None,
                                            ..
                                        }
                                    )
                            })
                    })))
    {
        return rename(predicate.clone(), &renaming)
            .map_err(|detail| refusal(RefusalReason::ForeignIdentity, id, concerns, detail));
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
        .reading(entry_reads, observable);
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
        crate::substitute_goal(predicate, &mut bindings).map_err(explain)?
    } else {
        let mut with_erased = crate::discharge::ErasedTerms {
            terms: &erased_bindings,
            runtime: &mut bindings,
        };
        crate::substitute_goal(predicate, &mut with_erased).map_err(explain)?
    };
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
            let roots: Vec<_> = join
                .structural_parameters
                .iter()
                .zip(structural)
                .map(|(formal, actual)| (formal.place, (actual.place, Vec::new())))
                .collect();
            let incoming =
                terminal_semantics::substitution::substitute_proposition_structural_places(
                    &rename(original.predicate.clone(), &renaming).map_err(|detail| {
                        refusal(RefusalReason::ForeignIdentity, id, concerns, detail)
                    })?,
                    roots.as_slice(),
                )
                .map_err(|detail| refusal(RefusalReason::ForeignIdentity, id, concerns, detail))?;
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

/// Stream one arrival edge for a tracked view place directly into `roots` and
/// `dep_edges`, avoiding an intermediate `Vec<Option<Vec<...>>>` per place.
fn record_forwarded_view_arrival(
    place: usize,
    edge: Option<(semantic_vocabulary::PlaceId, bool)>,
    roots: &mut [Option<ViewRoot>],
    has_arrival: &mut crate::storage::places::InlineBitset,
    dep_edges: &mut Vec<(usize, usize, bool)>,
    slot_of: impl Fn(semantic_vocabulary::PlaceId) -> Option<usize>,
    is_formal: impl Fn(semantic_vocabulary::PlaceId) -> bool,
) {
    let Some(current) = roots[place] else {
        return;
    };
    has_arrival.insert(place);
    match edge {
        None => {
            roots[place] = Some(ViewRoot::None);
        }
        Some((actual, edge_exact)) => {
            if let Some(actual_slot) = slot_of(actual)
                && roots[actual_slot].is_some()
            {
                dep_edges.push((actual_slot, place, edge_exact));
            } else if is_formal(actual) {
                roots[place] = Some(merge_view_root(
                    current,
                    ViewRoot::Formal {
                        place: actual,
                        exact: edge_exact,
                    },
                ));
            } else {
                roots[place] = Some(ViewRoot::None);
            }
        }
    }
}

fn finalize_unreached_view_roots(
    roots: &mut [Option<ViewRoot>],
    has_arrival: &crate::storage::places::InlineBitset,
) {
    for (slot, root) in roots.iter_mut().enumerate() {
        if root.is_some() && !has_arrival.contains(slot) {
            *root = Some(ViewRoot::None);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ViewRoot, solve_forwarded_view_roots_worklist};
    use crate::RouteVerdict;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarTerm};
    use terminal_check_tables::RefusalReason;
    use terminal_check_tables::obligations::ObligationKind;

    fn lower_entry(source: &str) -> terminal_check_tables::program::Elaboration {
        crate::test_pipeline::lower_entry_with_core(source)
    }

    const ERASED_JOIN_SOURCE: &str = r#"
machine entry(remaining: u64, cap [erased]: u64) -> u64
requires remaining <= cap
requires cap < 100u64
terminates by remaining
{
    transition remaining > 0u64 {
        true -> entry(remaining - 1u64, cap),
        false -> 0u64
    }
}
"#;

    #[test]
    fn declared_join_refuses_an_unproved_invariant_on_its_arrival() {
        let valid = lower_entry(ERASED_JOIN_SOURCE);
        let mut invalid = valid.clone();
        let machine = invalid.module.machines[0].id;
        let invariant = invalid
            .module
            .proofs
            .scalar_block_invariants
            .iter_mut()
            .find(|invariant| invariant.machine == machine && !invariant.arrivals.is_empty())
            .expect("lowered loop carries a declared invariant");
        let arrivals = invariant.arrivals.clone();
        invariant.predicate = semantic_vocabulary::Proposition::Falsehood;
        assert!(matches!(
            crate::judge(Ok(valid)).unwrap(),
            RouteVerdict::Accepted(_)
        ));
        let verdict = crate::judge(Ok(invalid)).expect("judge the declared loop invariant");
        assert!(
            matches!(
                &verdict,
                RouteVerdict::Rejected { unproved, .. } if unproved.iter().any(|failure| {
                    arrivals.iter().any(|arrival| {
                        failure.kind == ObligationKind::ArrivalInvariant { edge: arrival.edge }
                    })
                })
            ),
            "a reachable arrival must prove the declared predicate: {verdict:?}"
        );
    }

    #[test]
    fn erased_arithmetic_arrival_actuals_are_judged_on_join_edges() {
        let base = lower_entry(ERASED_JOIN_SOURCE);
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let one = ScalarTerm::integer(u64_ty, IntegerValue::Unsigned(1)).unwrap();

        let rewrite_backedge_erased = |term_fn: &dyn Fn(ScalarTerm) -> ScalarTerm| {
            let mut form = base.clone();
            let machine = &mut form.module.machines[0];
            let entry = machine.entry;
            let mut updated = 0usize;
            for block in &mut machine.blocks {
                if block.id == entry {
                    continue;
                }
                if let terminal_psi::Terminator::Jump {
                    erased_arguments, ..
                } = &mut block.terminator
                    && let Some(arg) = erased_arguments.first_mut()
                {
                    *arg = term_fn(arg.clone());
                    updated += 1;
                }
            }
            assert_eq!(
                updated, 1,
                "expected one backedge erased argument to rewrite"
            );
            form
        };

        // Positive: `cap - 1u64` is an `ExactIntegerSubtract` erased arrival
        // actual; under `remaining > 0 && remaining <= cap && cap < 100`, both
        // `remaining - 1 <= cap - 1` and `cap - 1 < 100` hold on the backedge.
        let valid = rewrite_backedge_erased(&|cap| {
            ScalarTerm::exact_integer_subtract(u64_ty, cap, one.clone()).unwrap()
        });
        let accepted = crate::judge(Ok(valid)).expect("judge valid erased arithmetic join");
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "erased arithmetic arrival actual on join edge must be judged: {accepted:?}"
        );

        // Negative twin: `cap + 1u64` breaks `requires cap < 100u64` when `cap == 99`.
        let invalid = rewrite_backedge_erased(&|cap| {
            ScalarTerm::exact_integer_add(u64_ty, cap, one.clone()).unwrap()
        });
        let rejected = crate::judge(Ok(invalid)).expect("judge invalid erased arithmetic join");
        assert!(
            matches!(
                rejected,
                RouteVerdict::Rejected { ref unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::ArrivalInvariant { .. }))
            ),
            "violated erased arithmetic join invariant must reject at ArrivalInvariant: {rejected:?}"
        );

        // Malformed IR: a `bool` erased arrival actual for a `u64` formal
        // reports `ForeignIdentity`, not `Unsupported`.
        let mismatched = rewrite_backedge_erased(&|_| ScalarTerm::Boolean(true));
        let refused = crate::judge(Ok(mismatched)).expect_err("type mismatch must refuse");
        assert_eq!(refused.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn unsigned_midpoint_binary_search_proves_both_endpoint_bounds() {
        let div_source = r#"
machine entry(arr: @[u64; 16], lo: u64, hi: u64, target: u64) -> u64
requires lo <= hi && hi <= 16u64
ensures result >= lo, result <= hi
terminates?
{
    transition lo < hi {
        true -> {
            let mid: u64 = lo + ((hi - lo) / 2u64);
            transition arr[mid] < target {
                true -> entry(arr, mid + 1u64, hi, target),
                _ -> entry(arr, lo, mid, target)
            }
        },
        _ -> lo
    }
}
"#;
        let accepted_div =
            crate::judge(Ok(lower_entry(div_source))).expect("judge division midpoint search");
        assert!(
            matches!(accepted_div, RouteVerdict::Accepted(_)),
            "division midpoint binary search must prove result >= lo and result <= hi: {accepted_div:?}"
        );

        let halve_source = r#"
machine entry(n: u64) -> u64
ensures result <= n
terminates?
{
    transition n > 1u64 {
        true -> entry(n / 2u64),
        _ -> n
    }
}
"#;
        let accepted_halve =
            crate::judge(Ok(lower_entry(halve_source))).expect("judge unsigned halving loop");
        assert!(
            matches!(accepted_halve, RouteVerdict::Accepted(_)),
            "unsigned halving loop must prove result <= n: {accepted_halve:?}"
        );

        // Negative twin: returning `lo + 1u64` violates `result <= hi` when `lo == hi`.
        let invalid_source = r#"
machine entry(arr: @[u64; 16], lo: u64, hi: u64, target: u64) -> u64
requires lo <= hi && hi < 16u64
ensures result >= lo, result <= hi
terminates?
{
    transition lo < hi {
        true -> {
            let mid: u64 = lo + ((hi - lo) / 2u64);
            transition arr[mid] < target {
                true -> entry(arr, mid + 1u64, hi, target),
                _ -> entry(arr, lo, mid, target)
            }
        },
        _ -> { lo + 1u64 }
    }
}
"#;
        let rejected =
            crate::judge(Ok(lower_entry(invalid_source))).expect("judge invalid midpoint search");
        assert!(
            matches!(
                rejected,
                RouteVerdict::Rejected { ref unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
            ),
            "out-of-range binary search exit must still reject at NormalGuarantee: {rejected:?}"
        );
    }

    #[test]
    fn forwarded_view_roots_worklist_handles_subslice_cycles_and_conflicts() {
        use super::{ViewRoot, solve_forwarded_view_roots_worklist};
        use semantic_vocabulary::PlaceId;

        let formal_a = PlaceId::new(10).unwrap();
        let formal_b = PlaceId::new(20).unwrap();
        let mut roots = vec![
            Some(ViewRoot::Formal {
                place: formal_a,
                exact: true,
            }),
            Some(ViewRoot::Unknown),
            Some(ViewRoot::Unknown),
            Some(ViewRoot::Formal {
                place: formal_b,
                exact: true,
            }),
            Some(ViewRoot::Unknown),
        ];
        let mut dep_edges = vec![
            (0, 1, true),
            (1, 2, true),
            (2, 1, false),
            (2, 3, true),
            (3, 4, true),
            (0, 1, true),
        ];
        solve_forwarded_view_roots_worklist(&mut roots, &mut dep_edges);
        assert_eq!(
            roots,
            vec![
                Some(ViewRoot::Formal {
                    place: formal_a,
                    exact: true,
                }),
                Some(ViewRoot::Formal {
                    place: formal_a,
                    exact: false,
                }),
                Some(ViewRoot::Formal {
                    place: formal_a,
                    exact: false,
                }),
                Some(ViewRoot::None),
                Some(ViewRoot::None),
            ]
        );
    }

    #[test]
    fn argument_bounds_lookup_matches_inline_and_open_spill() {
        let mut lookup = super::ArgumentBoundsLookup::with_capacity(40);
        for raw in 1u64..=40u64 {
            let value_id = semantic_vocabulary::ValueId::new(raw).unwrap();
            let bound = (
                Some(semantic_vocabulary::IntegerValue::Unsigned(u128::from(raw))),
                Some(semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                    raw + 10,
                ))),
            );
            assert_eq!(lookup.get(value_id), None);
            lookup.insert(value_id, bound);
            assert_eq!(lookup.get(value_id), Some(bound));
        }
        assert!(!lookup.slots.is_empty());
        for raw in 1u64..=40u64 {
            let value_id = semantic_vocabulary::ValueId::new(raw).unwrap();
            assert_eq!(
                lookup.get(value_id),
                Some((
                    Some(semantic_vocabulary::IntegerValue::Unsigned(u128::from(raw))),
                    Some(semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                        raw + 10
                    ))),
                ))
            );
        }
        assert_eq!(
            lookup.get(semantic_vocabulary::ValueId::new(999).unwrap()),
            None
        );
    }

    #[test]
    fn streamed_forwarded_view_arrivals_match_worklist_inputs() {
        let formal_a = semantic_vocabulary::PlaceId::new(10).expect("nonzero place");
        let p0 = semantic_vocabulary::PlaceId::new(1).expect("nonzero place");
        let p1 = semantic_vocabulary::PlaceId::new(2).expect("nonzero place");
        let unknown = semantic_vocabulary::PlaceId::new(99).expect("nonzero place");
        let mut roots = vec![
            Some(ViewRoot::Unknown),
            Some(ViewRoot::Unknown),
            Some(ViewRoot::Unknown),
            None,
        ];
        let mut has_arrival = crate::storage::places::InlineBitset::new();
        let mut dep_edges = Vec::new();
        let slot_of = |p: semantic_vocabulary::PlaceId| match p.get() {
            1 => Some(0),
            2 => Some(1),
            3 => Some(2),
            _ => None,
        };
        let is_formal = |p: semantic_vocabulary::PlaceId| p == formal_a;

        super::record_forwarded_view_arrival(
            0,
            Some((formal_a, true)),
            &mut roots,
            &mut has_arrival,
            &mut dep_edges,
            slot_of,
            is_formal,
        );
        super::record_forwarded_view_arrival(
            1,
            Some((p0, false)),
            &mut roots,
            &mut has_arrival,
            &mut dep_edges,
            slot_of,
            is_formal,
        );
        super::record_forwarded_view_arrival(
            3,
            Some((unknown, true)),
            &mut roots,
            &mut has_arrival,
            &mut dep_edges,
            slot_of,
            is_formal,
        );
        super::finalize_unreached_view_roots(&mut roots, &has_arrival);
        solve_forwarded_view_roots_worklist(&mut roots, &mut dep_edges);

        assert_eq!(
            roots,
            vec![
                Some(ViewRoot::Formal {
                    place: formal_a,
                    exact: true,
                }),
                Some(ViewRoot::Formal {
                    place: formal_a,
                    exact: false,
                }),
                Some(ViewRoot::None),
                None,
            ]
        );
        assert_eq!(p1.get(), 2);
    }
}
