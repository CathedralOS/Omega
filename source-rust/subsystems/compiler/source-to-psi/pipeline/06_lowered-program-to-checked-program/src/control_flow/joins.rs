/*
What a block parameter carries across a join.

A branch fact holds only on its edge, and fact_validity.md says "A fact from
one arm does not survive the join." A use after the join therefore learns
nothing about a join parameter from the arms' facts unless the join has a
checked predicate: "Scalar block invariant arrival questions come from the
semantic predicate roster and every actual incoming edge ... Every arrival
must check before the destination predicate can justify downstream
obligations" (fact_validity.md), and "Every arrival proves the predicate
under simultaneous destination-parameter to actual-argument substitution"
(control_flow.md, "Equality relations").

Lowering mints one `ArrivalInvariant` obligation per edge into a block with
parameters. The checker infers a predicate from the facts on each arrival.
Besides the join's own parameters, inference can keep a formal whose binding
dominates the join. Authored invariant scope follows control_flow.md.

- for each parameter `p` and its argument `a` on that arrival, `p == a`,
  with `a` replaced by the exact scalar definitions available on the
  arrival edge, through the same bounded substitution that
  `ValueEqualityTransport` checks;
- for each integer parameter, the literal range the prover finds for its
  argument on that arrival (`argument_bounds`), which the unfolded
  definition alone may no longer give;
- each fact available on the arrival edge but not at the join, transported
  through those definitions into its denotation;
- each preceding join's predicate that names a value this edge fixes to a
  literal, read with that value fixed. `a && b && c` is two joins, and the
  first's result is free again at the second; on the edge where it is true
  the first's predicate is the one alternative that produced it, and that
  is what the second join can still say.

Demanded entry snapshots of structural formals also gain candidate equalities
to the contents supplied by each incoming edge. The ordinary arrival check
substitutes those snapshots again and proves every alternative before use.

An exact storage snapshot has the same scope as the formal that owns it.
A block formal's snapshot is rebound at every entry. A read with no
overlapping store sees that snapshot, so a guard over a field crosses the
same join as a guard over the formal itself.

A part that still names a value outside the scope is left out, which only
weakens the disjunct. Each arrival's obligation is then that predicate under
its parameter-to-argument substitution, proved by the one prover and decided
by the kernel. When some arrival cannot be proved, the inferred facts are
discarded and the join is reported in `MachineDischarge::weakened_joins`.
The original declared predicate, if any, stays mandatory and its arrivals are
checked again. A join that dominates one of its arrivals needs an induction
hypothesis. A ranked recursive head may take the input expression of a return
equality as a candidate, checked on entry and on every backedge. A dispatch arm's payload parameters are
bound by `DispatchBinding` rows, and lowering mints no arrival for them.

Nothing here reads a name or text: values are compared by identity.
*/

use proof_admission::CheckedValueEquations;
use semantic_vocabulary::{
    BlockId, EdgeId, MachineId, ObligationId, PlaceId, Proposition, PropositionContext, ScalarTerm,
    ScalarType, StructuralPlaceKind, ValueId,
};
use std::cell::LazyCell;
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::values::{Justification, ValueOrigin};
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, NumericId, ProgramPoint, RefusalReason,
};
use terminal_psi::{ScalarBlockInvariant, SuccessorEdge, TerminalMachine, Terminator};

use crate::arrivals::{self, block};
use crate::graph::Graph;
use crate::{Discharged, goal, push_knowledge, refusal};

/// Lowering fixes the candidate headers, incoming edges and obligations.
pub(crate) struct JoinPlan {
    checked: std::sync::Mutex<Option<CheckedJoinFacts>>,
    /// Per-obligation kernel-verified arrival evidence that survives
    /// `discard_checked()`. When a caller is re-checked after a callee
    /// contract change, unchanged arrivals reuse their verified certificate.
    verified_arrivals: std::sync::Mutex<Vec<Option<crate::VerifiedArrivalEvidence>>>,
    candidates: Vec<Candidate>,
    incoming: Vec<(EdgeId, usize)>,
    obligations: Vec<(usize, ObligationId, EdgeId, ProgramPoint)>,
}

// A copied loop head can depend on another machine's entry contract. The
// checker discards all saved join facts when it publishes a contract.
enum SavedJoinVerdict {
    Cached {
        slot: usize,
        assumptions: Vec<KnowledgeId>,
        axioms: Vec<KnowledgeId>,
    },
    Inline(Discharged),
}

struct CheckedJoinFacts {
    unreached: Vec<ValueId>,
    premises: Vec<(terminal_check_tables::values::KnowledgeRow, Proposition)>,
    additions: Vec<(terminal_check_tables::values::KnowledgeRow, Proposition)>,
    declared: Vec<(BlockId, Proposition)>,
    /// Blocks whose inferred join predicates were weakened to reach the cached
    /// fixed point, returned directly when `restore` succeeds.
    weakened: Vec<BlockId>,
    /// Kernel-verified `Discharged::Certificate` verdicts from the inference
    /// pass when every arrival was discharged by a bounded certificate (none
    /// depended on `law_instances`). Non-trivial certificates stay in
    /// `JoinPlan::verified_arrivals` rather than being duplicated here.
    verdicts: Option<Vec<(usize, SavedJoinVerdict)>>,
}

impl CheckedJoinFacts {
    fn restore(&self, tables: &mut MachineTables, unreached: &[ValueId]) -> bool {
        let Some(phase) = tables.knowledge.contract_and_join_rows() else {
            return false;
        };
        if unreached != self.unreached
            || phase.len() != self.premises.len()
            || !phase
                .iter()
                .zip(&self.premises)
                .all(|(row, (prior, proposition))| {
                    row == prior
                        && tables.propositions.get(row.proposition).as_ref() == Some(proposition)
                })
        {
            return false;
        }
        for (row, proposition) in &self.additions {
            let mut row = row.clone();
            row.proposition = tables.propositions.intern(proposition.clone());
            tables.knowledge.push(row);
        }
        true
    }
}

struct Candidate {
    position: usize,
    snapshots: Vec<(ValueId, ScalarType)>,
    edges: std::ops::Range<usize>,
    cyclic: bool,
    recurrence: bool,
    skip: bool,
}

impl JoinPlan {
    pub(crate) fn form(
        lowered: &TerminalMachine,
        tables: &MachineTables,
        graph: &Graph,
    ) -> Checked<Self> {
        let id = lowered.id;
        // Only actual demanded snapshots participate. Group them once by the
        // owning block, using the already validated dense block roster rather
        // than scanning all values again for each join or allocating by raw IDs.
        let mut snapshots = vec![Vec::new(); lowered.blocks.len()];
        for (value, row) in tables.values.iter() {
            let ValueOrigin::StorageContent { place, after: None } = row.origin else {
                continue;
            };
            let Some(root) = crate::places::content_root(lowered, tables, place) else {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Value(value),
                    "a storage snapshot names no structural root",
                ));
            };
            let StructuralPlaceKind::BlockParameter {
                block,
                position: formal_position,
            } = root.kind
            else {
                continue;
            };
            let position = usize::try_from(block.get() - 1)
                .ok()
                .filter(|position| {
                    lowered
                        .blocks
                        .get(*position)
                        .is_some_and(|row| row.id == block)
                })
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        id,
                        Construct::Value(value),
                        "a join snapshot names no actual block",
                    )
                })?;
            if !usize::try_from(formal_position)
                .ok()
                .and_then(|formal| lowered.blocks[position].structural_parameters.get(formal))
                .is_some_and(|formal| formal.place == root.id && formal.position == formal_position)
            {
                return Err(refusal(
                    RefusalReason::ForeignIdentity,
                    id,
                    Construct::Value(value),
                    "a join snapshot is not rooted at its exact destination formal",
                ));
            }
            if !matches!(row.scalar_type, ScalarType::Callable(_)) {
                snapshots[position].push((value, row.scalar_type));
            }
        }
        let obligations: Vec<_> = tables
            .obligations
            .iter()
            .enumerate()
            .filter_map(|(index, (obligation, row))| match row.kind {
                ObligationKind::ArrivalInvariant { edge } => {
                    Some((index, obligation, edge, row.created_at))
                }
                _ => None,
            })
            .collect();
        let mut candidates = Vec::new();
        let mut incoming = Vec::new();
        for &block in graph.reverse_postorder()? {
            let position = usize::try_from(block.get() - 1).expect("dense block");
            let join = &lowered.blocks[position];
            if join.parameters.is_empty() && join.structural_parameters.is_empty() {
                continue;
            }
            let start = incoming.len();
            let mut skip = false;
            let mut backedge = false;
            let mut all_bind_parameters = true;
            for &edge in graph.incoming_edges(block)? {
                let point = ProgramPoint::Edge(edge);
                let (source, _) = graph.locate(point)?;
                let source = usize::try_from(source.get() - 1).expect("dense block");
                let arguments = arrival(&lowered.blocks[source].terminator, edge);
                // Dispatch payloads use their own evidence. A recurrence predicate
                // needs ordinary argument bindings on every edge, including backedges.
                all_bind_parameters &=
                    arguments.is_some_and(|(_, values)| values.len() == join.parameters.len());
                if !skip {
                    backedge = graph.dominates(ProgramPoint::BlockEntry(block), point)?;
                    skip = backedge || arguments.is_none();
                    if !skip {
                        incoming.push((edge, source));
                    }
                }
            }
            candidates.push(Candidate {
                position,
                snapshots: std::mem::take(&mut snapshots[position]),
                edges: start..incoming.len(),
                cyclic: graph.in_cycle(block)?,
                recurrence: backedge && all_bind_parameters,
                skip,
            });
        }
        let verified_arrivals =
            std::sync::Mutex::new((0..obligations.len()).map(|_| None).collect());
        Ok(Self {
            checked: Default::default(),
            verified_arrivals,
            candidates,
            incoming,
            obligations,
        })
    }

    pub(crate) fn discard_checked(&self) {
        artifacts::compile_timings::counters::record_join_plan_discard();
        self.checked.lock().expect("join facts").take();
    }

    /// Drop inference caches once final discharge has taken its verdicts so
    /// deferred diagnostics keeping `Arc<MachineStructure>` do not retain
    /// per-obligation certificates.
    pub(crate) fn release_caches(&self) {
        self.checked.lock().expect("join facts").take();
        let mut arrivals = self.verified_arrivals.lock().expect("verified arrivals");
        for entry in arrivals.iter_mut() {
            *entry = None;
        }
    }

    pub(crate) fn has_work(&self) -> bool {
        !self.candidates.is_empty() || !self.obligations.is_empty()
    }
}

/// The declared and inferred predicates available at block entries. Both
/// ordinary discharge and private-input inference prepare the same rows;
/// `check` verifies their arrivals before downstream obligations use them.
#[allow(clippy::too_many_arguments)]
fn prepare<'a>(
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

/// The arguments an edge passes to its destination, and that destination.
fn arrival(terminator: &Terminator, edge: EdgeId) -> Option<(BlockId, &[ValueId])> {
    fn successor(successor: &SuccessorEdge, edge: EdgeId) -> Option<(BlockId, &[ValueId])> {
        (successor.edge == edge).then_some((successor.target, successor.arguments.as_slice()))
    }
    match terminator {
        Terminator::Jump {
            edge: jump,
            target,
            arguments,
            ..
        } if *jump == edge => Some((*target, arguments.as_slice())),
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => successor(when_true, edge).or_else(|| successor(when_false, edge)),
        _ => None,
    }
}

/// The knowledge row holding `block`'s predicate, if it has one.
fn predicate_row(tables: &MachineTables, block: BlockId) -> Option<KnowledgeId> {
    tables
        .knowledge
        .iter()
        .find(|(_, row)| row.justification == Justification::BlockInvariant { block })
        .map(|(row, _)| row)
}

/// Whether the inferred predicate uses values bound on every arrival.
/// A dominating block parameter is already bound when the join runs, and
/// any use the join dominates must revisit the join after a new binding.
/// The authored invariant roster keeps its scope in `arrivals::admit`.
fn in_scope(
    lowered: &TerminalMachine,
    tables: &MachineTables,
    dominating_bindings: Option<&Graph>,
    block: BlockId,
    proposition: &Proposition,
) -> bool {
    let mut inside = true;
    let scalar_only = proposition.visit_value_ids(|value| {
        inside &= available_value(lowered, tables, dominating_bindings, block, value);
    });
    if !inside || scalar_only {
        return inside;
    }
    proposition.visit_scalar_terms(|term| {
        if let semantic_vocabulary::scalar_term_predicate_quint_pattern!(root, ..)
        | ScalarTerm::StructuralRead { root, .. } = term
        {
            inside &= available_place(lowered, dominating_bindings, block, *root);
        }
    });
    // Structural propositions have no scalar-term traversal. They are not
    // candidates for this scalar arrival protocol, even when they name no
    // ValueId that the check above could reject.
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        match proposition {
            Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                pending.extend(parts);
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                pending.push(premise);
                pending.push(conclusion);
            }
            Proposition::Atom(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::ContentConservation(_) => inside = false,
            _ => {}
        }
    }
    inside
}

/// A raw storage term needs an actual formal at a binding that is in scope.
/// An operation-created or branch-local place cannot become a destination
/// fact merely because visiting its term finds no scalar IDs.
fn available_place(
    lowered: &TerminalMachine,
    dominating_bindings: Option<&Graph>,
    destination: BlockId,
    place: PlaceId,
) -> bool {
    let Some(root) = usize::try_from(place.get() - 1)
        .ok()
        .and_then(|position| lowered.structural_places.get(position))
        .filter(|root| root.id == place)
    else {
        return false;
    };
    let (formals, position) = match root.kind {
        StructuralPlaceKind::Parameter { position } => {
            (lowered.structural_parameters.as_slice(), position)
        }
        StructuralPlaceKind::BlockParameter {
            block: owner,
            position,
        } if owner == destination
            || dominating_bindings.is_some_and(|graph| {
                graph
                    .dominates(
                        ProgramPoint::BlockEntry(owner),
                        ProgramPoint::BlockEntry(destination),
                    )
                    .is_ok_and(|dominates| dominates)
            }) =>
        {
            let Some(owner) = block(lowered, owner) else {
                return false;
            };
            (owner.structural_parameters.as_slice(), position)
        }
        _ => return false,
    };
    usize::try_from(position)
        .ok()
        .and_then(|position| formals.get(position))
        .is_some_and(|formal| formal.place == place && formal.position == position)
}

/// An arrival may name a dominating integer, the case at an established
/// storage boundary, or a dominating Boolean whose identity is not defined by
/// a pure scalar comparison (an external call, a byte-view comparison or
/// predicate, or a read of a Boolean field). Pure scalar comparisons expand
/// directly into facts about their operands so joins do not accumulate
/// redundant intermediate Boolean alternatives.
fn available_value(
    lowered: &TerminalMachine,
    tables: &MachineTables,
    dominating_bindings: Option<&Graph>,
    block: BlockId,
    value: ValueId,
) -> bool {
    let dominates = |point: ProgramPoint| {
        dominating_bindings.is_some_and(|graph| {
            graph
                .dominates(point, ProgramPoint::BlockEntry(block))
                .is_ok_and(|dominates| dominates)
        })
    };
    match tables
        .values
        .get(value)
        .map(|row| (row.origin, row.scalar_type))
    {
        Some((ValueOrigin::MachineParameter { .. }, _)) => true,
        Some((
            ValueOrigin::StorageContent { place, after: None }
            | ValueOrigin::StorageCase {
                place, after: None, ..
            },
            _,
        )) => match crate::places::content_root_kind(lowered, tables, place) {
            Some(StructuralPlaceKind::Parameter { .. }) => true,
            Some(StructuralPlaceKind::BlockParameter { block: owner, .. }) => {
                owner == block || dominates(ProgramPoint::BlockEntry(owner))
            }
            _ => false,
        },
        Some((ValueOrigin::Operation(operation), ScalarType::Boolean)) => {
            let point = ProgramPoint::AfterOperation(operation);
            dominates(point)
                && dominating_bindings
                    .and_then(|graph| graph.locate(point).ok())
                    .and_then(|(owner, after)| {
                        crate::arrivals::block(lowered, owner)?
                            .operations
                            .get(after.checked_sub(1)?)
                    })
                    .is_some_and(|operation| {
                        operation.kind.external_reach().is_some()
                            || matches!(
                                operation.kind,
                                terminal_psi::OperationKind::ByteSequenceEqual { .. }
                                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                                    | terminal_psi::OperationKind::BooleanStructuralField { .. }
                            )
                    })
        }
        Some((ValueOrigin::BlockParameter { block: owner, .. }, _)) => {
            owner == block || dominates(ProgramPoint::BlockEntry(owner))
        }
        Some((
            ValueOrigin::StorageCase {
                after: Some(operation),
                ..
            },
            ScalarType::Boolean,
        ))
        | Some((ValueOrigin::Operation(operation), ScalarType::Integer(_)))
        | Some((
            ValueOrigin::StorageContent {
                after: Some(operation),
                ..
            },
            ScalarType::Integer(_),
        )) => dominates(ProgramPoint::AfterOperation(operation)),
        _ => false,
    }
}

pub(crate) fn connective(mut parts: Vec<Proposition>, conjunction: bool) -> Proposition {
    let (unit, zero) = if conjunction {
        (Proposition::Truth, Proposition::Falsehood)
    } else {
        (Proposition::Falsehood, Proposition::Truth)
    };
    if parts.contains(&zero) {
        return zero;
    }
    parts.retain(|part| *part != unit);
    parts.sort_unstable();
    parts.dedup();
    match parts.len() {
        0 => unit,
        1 => parts.pop().unwrap_or(unit),
        _ => {
            // Arrivals retain this list. Discard storage for projections that
            // became unit facts or duplicates before publishing its operands.
            parts.shrink_to_fit();
            if conjunction {
                Proposition::Conjunction(parts)
            } else {
                Proposition::Disjunction(parts)
            }
        }
    }
}

/// State what every arrival proves before the alternatives. The prover can
/// then use a common fact without splitting on how control reached the block.
fn joined_predicate(arrivals: Vec<Proposition>) -> Proposition {
    let arms = match connective(arrivals, false) {
        Proposition::Disjunction(arms) if arms.len() >= 2 => arms,
        predicate => return predicate,
    };
    fn conjuncts<'a>(predicate: &'a Proposition, leaves: &mut Vec<&'a Proposition>) {
        match predicate {
            Proposition::Conjunction(parts) => {
                for part in parts {
                    conjuncts(part, leaves);
                }
            }
            leaf => leaves.push(leaf),
        }
    }

    fn residual(predicate: Proposition, common: &[Proposition]) -> Proposition {
        match predicate {
            Proposition::Conjunction(parts) => connective(
                parts.into_iter().map(|p| residual(p, common)).collect(),
                true,
            ),
            leaf if common.binary_search(&leaf).is_ok() => Proposition::Truth,
            leaf => leaf,
        }
    }

    let mut shared = Vec::new();
    conjuncts(&arms[0], &mut shared);
    shared.sort_unstable();
    shared.dedup();
    let mut leaves = Vec::new();
    for arm in &arms[1..] {
        leaves.clear();
        conjuncts(arm, &mut leaves);
        leaves.sort_unstable();
        shared.retain(|leaf| leaves.binary_search(leaf).is_ok());
        if shared.is_empty() {
            return Proposition::Disjunction(arms);
        }
    }
    let mut common: Vec<_> = shared.into_iter().cloned().collect();
    let alternatives = arms.into_iter().map(|arm| residual(arm, &common)).collect();
    common.push(connective(alternatives, false));
    connective(common, true)
}

/// Forget atoms whose values cannot cross this boundary. Both connectives
/// are monotone: replacing an unavailable atom with `Truth` weakens the
/// predicate, including inside a disjunction. Dropping a disjunct instead
/// would strengthen it and incorrectly lose a possible arrival.
pub(crate) fn project(
    proposition: &Proposition,
    atom: &mut impl FnMut(&Proposition) -> Option<Proposition>,
) -> Proposition {
    match proposition {
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => connective(
            parts.iter().map(|part| project(part, atom)).collect(),
            matches!(proposition, Proposition::Conjunction(_)),
        ),
        other => atom(other).unwrap_or(Proposition::Truth),
    }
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
        if !skip && !incoming.is_empty() && dom_index.is_none() {
            dom_index = Some(DominanceRowIndex::new(graph, tables)?);
        }
        let mut knowledge = if has_int_params && !incoming.is_empty() {
            Some(crate::KnowledgeIndex::new(graph, tables)?)
        } else {
            None
        };
        let mut disjuncts = Vec::new();
        for &(edge, source) in incoming {
            let (_, arguments) = arrival(&lowered.blocks[source].terminator, edge)
                .expect("the prepared arrival belongs to this body");
            let at_edge = ProgramPoint::Edge(edge);
            // A later backedge or dispatch arm discards the whole predicate.
            // Keep validating the preceding snapshot arrivals even in that case,
            // without spending work building a disjunct that will be discarded.
            let mut snapshot_bindings = Vec::new();
            if !snapshots.is_empty() {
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
            }
            if skip {
                continue;
            }
            let bounds = if let Some(knowledge) = &mut knowledge {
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
                let strengthened = connective(vec![previous, predicate], true);
                let id = tables.propositions.intern(strengthened);
                tables
                    .knowledge
                    .get_mut(row)
                    .expect("read the knowledge row above")
                    .proposition = id;
            } else {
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
    Ok(())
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
    for clause in &machine.ensures {
        let Proposition::Equal(left, right) = &clause.proposition else {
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

/// Lightweight dominator-tree index of knowledge rows for `joins::describe`.
/// Built once per `joins::infer` call and updated in O(1) when a new
/// `BlockInvariant` row is appended at a block entry.
struct DominanceRowIndex {
    row_ids: Vec<KnowledgeId>,
    row_points: Vec<ProgramPoint>,
    row_block: Vec<Option<(BlockId, usize)>>,
    edge_target: Vec<Option<BlockId>>,
    block_rows: Vec<Vec<(usize, u32)>>,
    edge_target_rows: Vec<Vec<u32>>,
    exact_edge_rows: Vec<(EdgeId, u32)>,
    cleanup_rows: Vec<u32>,
    kept: Vec<u32>,
}

impl DominanceRowIndex {
    fn new(graph: &Graph, tables: &MachineTables) -> Checked<Self> {
        let block_count = graph.block_count();
        let row_count = tables.knowledge.len();
        let mut row_ids = Vec::with_capacity(row_count);
        let mut row_points = Vec::with_capacity(row_count);
        let mut row_block = Vec::with_capacity(row_count);
        let mut edge_target = Vec::with_capacity(row_count);
        let mut block_rows = vec![Vec::new(); block_count];
        let mut edge_target_rows = vec![Vec::new(); block_count];
        let mut exact_edge_rows = Vec::new();
        let mut cleanup_rows = Vec::new();
        for (row_pos, (row_id, row)) in tables.knowledge.iter().enumerate() {
            let row_idx = u32::try_from(row_pos).unwrap_or(u32::MAX);
            row_ids.push(row_id);
            row_points.push(row.available_from);
            match row.available_from {
                ProgramPoint::BlockEntry(_) | ProgramPoint::AfterOperation(_) => {
                    let (block, pos, _) = graph.locate_with_dominance_info(row.available_from)?;
                    block_rows[usize::try_from(block.get() - 1).unwrap_or(usize::MAX)]
                        .push((pos, row_idx));
                    row_block.push(Some((block, pos)));
                    edge_target.push(None);
                }
                ProgramPoint::Edge(edge) => {
                    exact_edge_rows.push((edge, row_idx));
                    row_block.push(None);
                    if let Some(target) = graph.edge_dominator(edge)? {
                        edge_target_rows[usize::try_from(target.get() - 1).unwrap_or(usize::MAX)]
                            .push(row_idx);
                        edge_target.push(Some(target));
                    } else {
                        edge_target.push(None);
                    }
                }
                ProgramPoint::BeforeCleanup { .. } | ProgramPoint::AfterCleanup { .. } => {
                    cleanup_rows.push(row_idx);
                    row_block.push(None);
                    edge_target.push(None);
                }
            }
        }
        for rows in &mut block_rows {
            rows.sort_unstable();
        }
        exact_edge_rows.sort_unstable();
        Ok(Self {
            row_ids,
            row_points,
            row_block,
            edge_target,
            block_rows,
            edge_target_rows,
            exact_edge_rows,
            cleanup_rows,
            kept: Vec::new(),
        })
    }

    fn push_block_entry(&mut self, block: BlockId, row_id: KnowledgeId) {
        let row_idx = u32::try_from(self.row_ids.len()).unwrap_or(u32::MAX);
        self.row_ids.push(row_id);
        self.row_points.push(ProgramPoint::BlockEntry(block));
        self.row_block.push(Some((block, 0)));
        self.edge_target.push(None);
        let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
        let rows = &mut self.block_rows[slot];
        let insert_at = rows.partition_point(|&(pos, _)| pos == 0);
        rows.insert(insert_at, (0, row_idx));
    }

    fn dominating_rows(
        &mut self,
        graph: &Graph,
        at_edge: ProgramPoint,
        entry: ProgramPoint,
        out: &mut Vec<(KnowledgeId, bool)>,
    ) -> Checked<()> {
        let (used_block, used_pos, used_dom) = graph.locate_with_dominance_info(at_edge)?;
        self.kept.clear();
        let mut cur = Some(used_block);
        while let Some(block) = cur {
            let slot = usize::try_from(block.get() - 1).unwrap_or(usize::MAX);
            let rows = &self.block_rows[slot];
            let limit = if block == used_block {
                rows.partition_point(|&(pos, _)| pos <= used_pos)
            } else {
                rows.len()
            };
            for &(_, row_idx) in &rows[..limit] {
                self.kept.push(row_idx);
            }
            self.kept.extend_from_slice(&self.edge_target_rows[slot]);
            cur = graph.immediate_dominator(block)?;
        }
        if let ProgramPoint::Edge(used_edge) = at_edge {
            let start = self
                .exact_edge_rows
                .partition_point(|&(edge, _)| edge < used_edge);
            for &(edge, row_idx) in &self.exact_edge_rows[start..] {
                if edge != used_edge {
                    break;
                }
                let already_counted = self.edge_target[row_idx as usize].is_some_and(|target| {
                    graph
                        .dominance_of(target)
                        .is_ok_and(|dom| dom.dominates(used_dom))
                });
                if !already_counted {
                    self.kept.push(row_idx);
                }
            }
        }
        for &row_idx in &self.cleanup_rows {
            if graph.dominates(self.row_points[row_idx as usize], at_edge)? {
                self.kept.push(row_idx);
            }
        }
        self.kept.sort_unstable();
        let (entry_block, entry_pos, entry_dom) = graph.locate_with_dominance_info(entry)?;
        out.clear();
        out.reserve(self.kept.len());
        for &row_idx in &self.kept {
            let idx = row_idx as usize;
            let dominates_entry = match self.row_block[idx] {
                Some((block, pos)) => {
                    if block == entry_block {
                        pos <= entry_pos
                    } else {
                        graph.dominance_of(block)?.dominates(entry_dom)
                    }
                }
                None => graph.dominates(self.row_points[idx], entry)?,
            };
            out.push((self.row_ids[idx], !dominates_entry));
        }
        Ok(())
    }
}

/// What one arrival knows that the join does not, in the join's scope.
#[allow(clippy::too_many_arguments)]
fn describe(
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &MachineTables,
    graph: &Graph,
    dom_index: &mut DominanceRowIndex,
    dominating_rows: &mut Vec<(KnowledgeId, bool)>,
    context: &PropositionContext,
    join: &terminal_psi::Block,
    at_edge: ProgramPoint,
    dominating_bindings: Option<&Graph>,
    binding_scope: Option<&Graph>,
    arguments: &[ValueId],
    snapshot_bindings: Vec<Proposition>,
    bounds: Vec<Proposition>,
) -> Checked<Proposition> {
    let entry = ProgramPoint::BlockEntry(join.id);
    let in_binding_scope =
        |proposition: &Proposition| in_scope(lowered, tables, binding_scope, join.id, proposition);
    let in_scope = |proposition: &Proposition| {
        in_scope(lowered, tables, dominating_bindings, join.id, proposition)
    };
    dom_index.dominating_rows(graph, at_edge, entry, dominating_rows)?;
    let mut available = Vec::with_capacity(dominating_rows.len());
    for &(row_id, path) in dominating_rows.iter() {
        let Some(row) = tables.knowledge.get(row_id) else {
            continue;
        };
        let proposition = tables.propositions.get(row.proposition).ok_or_else(|| {
            refusal(
                RefusalReason::ForeignIdentity,
                id,
                Construct::Block(join.id),
                "a knowledge row has no proposition",
            )
        })?;
        available.push((row.justification, proposition, path));
    }
    // Operation equations name immutable scalar results, including computed
    // integers. Storage-read equations come from the write log, so expanding
    // one preserves its exact reaching version. The final scope projection
    // still rejects branch-local values that cannot be restated at this join.
    // Other carriers retain only what a formal's storage held at entry.
    let entry_content = |term: &ScalarTerm| {
        matches!(term, ScalarTerm::Value { id, .. }
        if matches!(
            tables.values.get(*id).map(|row| row.origin),
            Some(ValueOrigin::StorageContent { after: None, .. })
                if available_value(lowered, tables, dominating_bindings, join.id, *id)
        ))
    };
    // Keep an in-scope read under its own name when expanding its definition
    // would make a guard mention a value outside the join's scope.
    let visible_as_itself = |subject: &ScalarTerm, proposition: &Proposition| {
        matches!(subject, ScalarTerm::Value { id, .. }
            if available_value(lowered, tables, dominating_bindings, join.id, *id))
            && !in_scope(proposition)
    };
    let mut equations: Vec<&Proposition> = available
        .iter()
        .filter(|(justification, proposition, _)| {
            matches!(justification, Justification::OperationSemantics(_))
                && matches!(
                    proposition,
                    Proposition::Equal(subject @ ScalarTerm::Value { .. }, definition)
                        if (matches!(subject.scalar_type(), ScalarType::Boolean | ScalarType::Integer(_))
                            || entry_content(definition))
                            && !visible_as_itself(subject, proposition)
                )
        })
        .map(|(_, proposition, _)| proposition)
        .collect();
    let mut defined_values: Vec<ValueId> = equations
        .iter()
        .filter_map(|equation| match equation {
            Proposition::Equal(ScalarTerm::Value { id, .. }, _) => Some(*id),
            _ => None,
        })
        .collect();
    defined_values.sort_unstable();
    defined_values.dedup();
    // What this edge fixes: a value it knows equal to a literal and that no
    // operation defines, which is a preceding join's result under the guard
    // that chose this edge. A fact that names such a value says more here
    // than it does at the join, where the value is free again.
    let fixed: Vec<&Proposition> = available
        .iter()
        .filter(|(justification, proposition, path)| {
            *path
                && !matches!(justification, Justification::OperationSemantics(_))
                && matches!(
                    proposition,
                    Proposition::Equal(
                        ScalarTerm::Value { id, .. },
                        ScalarTerm::Integer { .. } | ScalarTerm::Boolean(_)
                    ) if defined_values.binary_search(id).is_err()
                )
        })
        .map(|(_, proposition, _)| proposition)
        .collect();
    let operation_equations = equations.len();
    // A checked block predicate can also relate an earlier parameter to its
    // argument. These conjuncts extend transport after the operation roster
    // above has identified true definitions: an edge fixing a join result to
    // a literal must remain a path selection, not become its definition.
    // Operation equations keep priority, and alternatives are never flattened.
    // Keep an already visible value as itself. The guard and the next call
    // use the current head parameter, even when an earlier arrival proved
    // an equality between that parameter and an incoming expression.
    let mut pending: Vec<&Proposition> = available
        .iter()
        .filter(|(justification, _, _)| {
            matches!(justification, Justification::BlockInvariant { .. })
        })
        .map(|(_, proposition, _)| proposition)
        .collect();
    while let Some(proposition) = pending.pop() {
        match proposition {
            Proposition::Conjunction(parts) => pending.extend(parts),
            Proposition::Equal(subject @ ScalarTerm::Value { id: value, .. }, definition)
                if (dominating_bindings.is_none()
                    || !available_value(lowered, tables, dominating_bindings, join.id, *value))
                    && (matches!(
                        subject.scalar_type(),
                        ScalarType::Boolean | ScalarType::Integer(_)
                    ) || entry_content(definition)) =>
            {
                equations.push(proposition)
            }
            _ => {}
        }
    }
    // Every candidate on this arrival sees the same ordered definitions. A
    // path fixing a preceding result has its own roster and its own scope.
    let definitions =
        LazyCell::new(|| CheckedValueEquations::check(context, equations.iter().copied()).ok());
    let fixed_definitions = LazyCell::new(|| {
        CheckedValueEquations::check(
            context,
            equations[..operation_equations]
                .iter()
                .chain(&fixed)
                .chain(&equations[operation_equations..])
                .copied(),
        )
        .ok()
    });
    let names_fixed = |proposition: &Proposition| {
        let mut named = false;
        proposition.visit_value_ids(|value| {
            named |= fixed.iter().any(|equation| {
                matches!(equation, Proposition::Equal(ScalarTerm::Value { id, .. }, _) if *id == value)
            });
        });
        named
    };
    let mut parts = bounds;
    parts.retain(|part| *part != Proposition::Falsehood && in_scope(part));
    let mut renaming: Vec<_> = arguments
        .iter()
        .copied()
        .zip(join.parameters.iter().map(|parameter| parameter.id))
        .collect();
    for binding in &snapshot_bindings {
        if let Proposition::Equal(
            ScalarTerm::Value { id: snapshot, .. },
            ScalarTerm::Value { id: actual, .. },
        ) = binding
            && !renaming.iter().any(|(from, _)| *from == *actual)
        {
            renaming.push((*actual, *snapshot));
        }
    }
    let scalar_bindings = join
        .parameters
        .iter()
        .zip(arguments)
        .filter(|(parameter, _)| !matches!(parameter.scalar_type, ScalarType::Callable(_)))
        .map(|(parameter, argument)| {
            Proposition::Equal(
                ScalarTerm::value(parameter.id, parameter.scalar_type),
                ScalarTerm::value(*argument, parameter.scalar_type),
            )
        });
    let acyclic = !graph.in_cycle(join.id)?;
    for binding in scalar_bindings.chain(snapshot_bindings) {
        // A dominating argument keeps its exact identity even if substituting
        // definitions would expand the arithmetic. Later proofs can cite its
        // operation equation. An out-of-scope identity is filtered below.
        if let Some(definitions) = definitions.as_ref()
            && let Ok(defined) = definitions.substitute(&binding)
            && defined != binding
        {
            if in_binding_scope(&defined) {
                parts.push(defined);
            }
            // A cyclic parameter is rebound. Its expanded arrival describes
            // that iteration; the incoming identity must not shadow it when
            // checking arithmetic on the next visit to a ranked head.
            if !acyclic {
                continue;
            }
        }
        if in_binding_scope(&binding) {
            parts.push(binding);
        }
    }
    for (justification, proposition, path) in &available {
        // A dominating fact about an argument is not yet a fact about the
        // destination's fresh parameter. Carry its exact renaming even when
        // the original fact dominates this join (including read premises
        // supplied by operation semantics). Every arrival still proves the
        // inferred predicate; no storage observation is re-read here.
        let mut renamed_pushed = false;
        let stated = if renaming.is_empty() {
            None
        } else {
            let stated = rename(proposition, &renaming);
            if stated != *proposition && in_scope(&stated) {
                parts.push(stated);
                renamed_pushed = true;
                None
            } else {
                Some(stated)
            }
        };
        if matches!(justification, Justification::OperationSemantics(_)) {
            continue;
        }
        if !path {
            // Known at the join too, so it is restated only for what this
            // edge adds to it: a preceding join's predicate, read with that
            // join's result fixed, is the one alternative that produced it.
            if matches!(justification, Justification::BlockInvariant { .. })
                && names_fixed(proposition)
                && let Some(definitions) = fixed_definitions.as_ref()
                && let Ok(denotation) = definitions.denotation(proposition)
            {
                let denotation = rename(&denotation, &renaming);
                parts.push(project(&denotation, &mut |atom| {
                    in_scope(atom).then(|| atom.clone())
                }));
            }
            continue;
        }
        // Keep a predicate that already crosses under the exact argument
        // substitution. Expanding its Boolean equalities into cases would
        // discard the reusable form the preceding join established.
        if renamed_pushed {
            continue;
        }
        if let Some(stated) = stated {
            if in_scope(&stated) {
                parts.push(stated);
                continue;
            }
        } else if in_scope(proposition) {
            parts.push(proposition.clone());
            continue;
        }
        let denotation = definitions
            .as_ref()
            .and_then(|definitions| definitions.denotation(proposition).ok())
            .unwrap_or_else(|| (*proposition).clone());
        // A preceding join's result becomes this join's formal on this
        // exact edge. Its predicate follows that identity too, rather than
        // being discarded for naming the preceding result.
        let denotation = rename(&denotation, &renaming);
        parts.push(project(&denotation, &mut |atom| {
            in_scope(atom).then(|| atom.clone())
        }));
    }
    // A part outside the scope, or one this route does not state (a
    // contradiction, which would make the disjunct unprovable here), is left
    // out: that weakens the disjunct, never strengthens it.
    parts.retain(|part| *part != Proposition::Falsehood);
    Ok(connective(parts, true))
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
    let renaming: Vec<(ValueId, ValueId)> = join
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .zip(arguments.iter().copied())
        .collect();
    let mut bindings = storage.at_join(
        references,
        tables,
        &join.structural_parameters,
        structural,
        &renaming,
        ProgramPoint::Edge(edge),
        concerns,
    )?;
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
    let stated = crate::substitute_goal(&predicate, &mut bindings).map_err(explain)?;
    // The original contract remains an arrival goal after its header's
    // storage observations have been stated over exact logical values.
    let original = invariants
        .iter()
        .find(|row| row.machine == id && row.header == target);
    if let Some(original) = original {
        // The entry-to-head transfer can forward a whole requirement even
        // when no scalar read names one of its fields. On any changed input,
        // the ordinary binders must reestablish the contract at this edge.
        let forwarded = if structural.iter().all(|actual| {
            actual.path.is_empty()
                && lowered
                    .signature_structural_parameter(actual.place)
                    .is_some()
        }) && bindings.preserves_entry_storage(edge)?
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
            None => crate::substitute_goal(&original.predicate, &mut bindings).map_err(explain)?,
        };
        Ok(connective(vec![stated, original], true))
    } else {
        Ok(stated)
    }
}

/// Rename scalar identities simultaneously within the same machine. Storage
/// observations keep their full subject and are resolved separately at the
/// actual arrival point; renaming cannot decide a case or an extent.
pub(crate) fn rename(proposition: &Proposition, renaming: &[(ValueId, ValueId)]) -> Proposition {
    let mut renamed = proposition.clone();
    renamed.remap_value_ids(|value| {
        renaming
            .iter()
            .find(|(from, _)| *from == value)
            .map_or(value, |(_, to)| *to)
    });
    renamed
}

/// The analysis can outlive this check's locally prepared predicates.
pub(crate) struct Machine<'view, 'analysis> {
    pub(crate) formed_body_facts: bool,
    pub(crate) plan: &'view JoinPlan,
    pub(crate) module: &'analysis terminal_psi::TerminalModule,
    pub(crate) lowered: &'analysis TerminalMachine,
    pub(crate) storage: &'view crate::places::Storage<'analysis>,
    pub(crate) id: MachineId,
    pub(crate) types: &'view arena::IdTable<ValueId, ScalarType>,
    pub(crate) graph: &'view Graph,
    pub(crate) context: &'view PropositionContext,
    pub(crate) ranking_bindings: &'view crate::rankings::Bindings,
    /// The machine's values the integer rules do not reach
    /// (`crate::Unreached`).
    pub(crate) unreached: &'view [ValueId],
    pub(crate) law_instances: crate::equality::LawScope<'view>,
}

/// Admits the declared join predicates and infers the others (`prepare`),
/// then decides every `ArrivalInvariant` obligation into `decided`. An inferred
/// join any of whose arrivals is not proved loses its inferred predicate.
/// Its original declared predicate, when present, remains mandatory. Then
/// revisit arrivals whose goal changed or whose available premises include a
/// weakened block. All other arrivals have the same goal and proof inputs.
/// Each round weakens at least one predicate, so this ends.
pub(crate) fn check<'a>(
    machine: &Machine<'_, 'a>,
    tables: &mut MachineTables,
    mut decided: Option<&mut [Option<Checked<Discharged>>]>,
    mut counterexamples: Option<&mut Vec<(ObligationId, crate::prove::OrderCounterexample)>>,
    activity: &mut crate::ProofSearchActivity,
    references: &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
) -> Checked<Vec<BlockId>> {
    // Keep the producer's original predicates separate from inferred facts.
    // An inference can be discarded; a failed declared claim still rejects.
    let prior_len = tables.knowledge.contract_and_join_rows().map(<[_]>::len);
    let reuse = machine.formed_body_facts && prior_len.is_some() && machine.plan.has_work();
    let restored = if reuse {
        let mut checked = machine.plan.checked.lock().expect("join facts");
        if decided.is_some() {
            if checked
                .as_ref()
                .is_some_and(|facts| facts.restore(tables, machine.unreached))
            {
                let facts = checked.take().expect("checked present");
                let materialized = facts.verdicts.and_then(|saved| {
                    let mut arrivals = machine
                        .plan
                        .verified_arrivals
                        .lock()
                        .expect("verified arrivals");
                    let mut out = Vec::with_capacity(saved.len());
                    for (index, item) in saved {
                        let discharged = match item {
                            SavedJoinVerdict::Cached {
                                slot,
                                assumptions,
                                axioms,
                            } => {
                                let cached = arrivals.get_mut(slot)?.take()?;
                                Discharged::Certificate(cached.into_evidence(assumptions, axioms))
                            }
                            SavedJoinVerdict::Inline(discharged) => discharged,
                        };
                        out.push((index, discharged));
                    }
                    Some(out)
                });
                Some((facts.declared, facts.weakened, materialized))
            } else {
                None
            }
        } else {
            checked.as_ref().and_then(|facts| {
                facts
                    .restore(tables, machine.unreached)
                    .then(|| (facts.declared.clone(), facts.weakened.clone(), None))
            })
        }
    } else {
        None
    };
    let declared = if let Some((declared, cached_weakened, cached_verdicts)) = restored {
        if decided.is_none() {
            return Ok(cached_weakened);
        }
        if let (Some(verdicts), Some(cached)) = (decided.as_deref_mut(), cached_verdicts) {
            for (index, discharged) in cached {
                let slot = verdicts.get_mut(index).ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        machine.id,
                        Construct::Machine,
                        "cached join verdict is past the end of the verdicts",
                    )
                })?;
                *slot = Some(Ok(discharged));
            }
            machine.plan.release_caches();
            return Ok(cached_weakened);
        }
        // Final discharge must issue identity verdicts in the final law scope.
        declared
    } else {
        artifacts::compile_timings::counters::record_join_prepare();
        prepare(
            machine.plan,
            machine.lowered,
            machine.id,
            tables,
            machine.graph,
            machine.context,
            &machine.module.proofs.scalar_block_invariants,
            machine.storage,
            references,
            activity,
        )?
    };
    let mut slot_proved = vec![false; machine.plan.obligations.len()];
    let mut weakened = Vec::new();
    let mut changed_since = 0;
    let save_verdicts = reuse && decided.is_none();
    let mut saved_verdicts: Option<Vec<Option<(usize, SavedJoinVerdict)>>> =
        save_verdicts.then(|| (0..machine.plan.obligations.len()).map(|_| None).collect());
    let save_verdict =
        |slot: usize,
         index: usize,
         verdict: Checked<Discharged>,
         saved_verdicts: &mut Option<Vec<Option<(usize, SavedJoinVerdict)>>>| {
            let Some(saved) = saved_verdicts.as_mut() else {
                return;
            };
            match verdict {
                Ok(Discharged::Certificate(evidence)) => {
                    let cached = evidence.goal != Proposition::Truth
                        && machine
                            .plan
                            .verified_arrivals
                            .lock()
                            .expect("verified arrivals")
                            .get(slot)
                            .and_then(Option::as_ref)
                            .is_some();
                    if cached {
                        saved[slot] = Some((
                            index,
                            SavedJoinVerdict::Cached {
                                slot,
                                assumptions: evidence.assumptions,
                                axioms: evidence.axioms,
                            },
                        ));
                    } else {
                        saved[slot] = Some((
                            index,
                            SavedJoinVerdict::Inline(Discharged::Certificate(evidence)),
                        ));
                    }
                }
                Err(_) => {
                    saved[slot] = None;
                }
                Ok(_) => {
                    *saved_verdicts = None;
                }
            }
        };
    loop {
        // An arrival wave reads one set of predicates. A failed arrival can change
        // a predicate only after all arrivals in this wave have been decided.
        let mut knowledge = None;
        let changes = &weakened[changed_since..];
        let mut failed = Vec::new();
        let mut will_weaken: Vec<BlockId> = Vec::new();
        let try_parallel = worker_budget::current_workers() > 1
            && activity.has_constant_search_budget()
            && machine.plan.obligations.len() >= 16;
        let mut parallel_groups: Vec<(
            BlockId,
            bool,
            Vec<(
                usize,
                usize,
                ObligationId,
                EdgeId,
                ProgramPoint,
                Proposition,
            )>,
        )> = Vec::new();
        let mut parallel_count = 0usize;
        let mut sequential_slots = Vec::new();
        if try_parallel {
            for (slot, &(index, obligation, edge, point)) in
                machine.plan.obligations.iter().enumerate()
            {
                let (target, _, _) = machine
                    .storage
                    .arrival(edge, Construct::Obligation(obligation))?;
                if !changes.is_empty() {
                    let mut affected = changes.contains(&target);
                    for &block in changes {
                        if affected {
                            break;
                        }
                        affected = machine
                            .graph
                            .dominates(ProgramPoint::BlockEntry(block), point)?;
                    }
                    if !affected {
                        continue;
                    }
                }
                let kind = ObligationKind::ArrivalInvariant { edge };
                let formed = goal(
                    machine.module,
                    machine.lowered,
                    (machine.storage, references),
                    machine.id,
                    obligation,
                    &kind,
                    tables,
                    machine.types,
                    machine.ranking_bindings,
                );
                match formed {
                    Ok(prop) if !matches!(prop, Proposition::DeclarationIdentity(ref clause) if !clause.is_float_meaning()) =>
                    {
                        parallel_count += 1;
                        if let Some(group) =
                            parallel_groups.iter_mut().find(|(t, _, _)| *t == target)
                        {
                            group.2.push((slot, index, obligation, edge, point, prop));
                        } else {
                            let can_weaken = predicate_row(tables, target).is_some_and(|row| {
                                let required = declared
                                    .iter()
                                    .find(|(block, _)| *block == target)
                                    .map_or(&Proposition::Truth, |(_, predicate)| predicate);
                                tables
                                    .knowledge
                                    .get(row)
                                    .and_then(|entry| tables.propositions.get(entry.proposition))
                                    .is_some_and(|current| current != *required)
                            });
                            parallel_groups.push((
                                target,
                                can_weaken,
                                vec![(slot, index, obligation, edge, point, prop)],
                            ));
                        }
                    }
                    other => {
                        sequential_slots.push((slot, index, obligation, edge, point, Some(other)));
                    }
                }
            }
            if parallel_count < 16 || parallel_groups.len() < 2 {
                // Below parallel threshold: hand all collected items to sequential path.
                for (_, _, items) in parallel_groups.drain(..) {
                    for (slot, index, obligation, edge, point, prop) in items {
                        sequential_slots.push((
                            slot,
                            index,
                            obligation,
                            edge,
                            point,
                            Some(Ok(prop)),
                        ));
                    }
                }
                sequential_slots.sort_unstable_by_key(|(slot, ..)| *slot);
            }
        } else {
            for (slot, &(index, obligation, edge, point)) in
                machine.plan.obligations.iter().enumerate()
            {
                sequential_slots.push((slot, index, obligation, edge, point, None));
            }
        }
        if !parallel_groups.is_empty() {
            use rayon::prelude::*;
            let record_counterexamples = counterexamples.is_some();
            let want_diagnose = decided.is_some();
            let context = machine.context;
            let graph = machine.graph;
            let id = machine.id;
            let unreached = machine.unreached;
            let verified_arrivals = &machine.plan.verified_arrivals;
            let tables_ref: &MachineTables = tables;
            let mut group_results: Vec<_> = parallel_groups
                .into_par_iter()
                .with_max_len(1)
                .map_init(
                    || crate::KnowledgeIndex::new(graph, tables_ref),
                    |knowledge, (target, can_weaken, items)| {
                        let mut local_activity = activity.continuation();
                        let mut local_ce = Vec::new();
                        let mut verdicts = Vec::with_capacity(items.len());
                        for (slot, index, obligation, edge, point, prop) in items {
                            let verdict = match knowledge {
                                Ok(knowledge) => crate::decide_indexed_with_arrivals(
                                    context,
                                    graph,
                                    tables_ref,
                                    knowledge,
                                    id,
                                    obligation,
                                    point,
                                    prop,
                                    unreached,
                                    verified_arrivals,
                                    slot,
                                    &mut local_activity,
                                    record_counterexamples.then_some(&mut local_ce),
                                    want_diagnose && !can_weaken,
                                )
                                .map(Discharged::Certificate),
                                Err(refused) => Err(refused.clone()),
                            };
                            let err = verdict.is_err();
                            verdicts.push((slot, index, obligation, edge, verdict));
                            if err && can_weaken {
                                break;
                            }
                        }
                        (target, verdicts, local_activity, local_ce)
                    },
                )
                .collect();
            for (_, _, local_activity, _) in &mut group_results {
                activity.record_continuation_work(local_activity);
            }
            for (target, verdicts, local_activity, local_ce) in group_results {
                activity.finish_continuation(local_activity);
                if let Some(ce_out) = counterexamples.as_deref_mut() {
                    ce_out.extend(local_ce);
                }
                for (slot, index, obligation, _edge, verdict) in verdicts {
                    let refuse = |detail: &str| {
                        refusal(
                            RefusalReason::ForeignIdentity,
                            machine.id,
                            Construct::Obligation(obligation),
                            detail,
                        )
                    };
                    slot_proved[slot] = verdict.is_ok();
                    if verdict.is_err()
                        && let Some(row) = predicate_row(tables, target)
                        && !failed.contains(&(target, row))
                    {
                        let required = declared
                            .iter()
                            .find(|(block, _)| *block == target)
                            .map_or(&Proposition::Truth, |(_, predicate)| predicate);
                        if tables
                            .knowledge
                            .get(row)
                            .and_then(|entry| tables.propositions.get(entry.proposition))
                            .is_some_and(|current| current != *required)
                        {
                            will_weaken.push(target);
                        }
                        failed.push((target, row));
                    }
                    if let Some(verdicts_out) = decided.as_deref_mut() {
                        *verdicts_out.get_mut(index).ok_or_else(|| {
                            refuse("the obligation is past the end of the verdicts")
                        })? = Some(verdict);
                    } else {
                        save_verdict(slot, index, verdict, &mut saved_verdicts);
                    }
                }
            }
        }
        for (slot, index, obligation, edge, point, precomputed_goal) in sequential_slots {
            if precomputed_goal.is_none() && (!changes.is_empty() || !will_weaken.is_empty()) {
                let (target, _, _) = machine
                    .storage
                    .arrival(edge, Construct::Obligation(obligation))?;
                // Another arrival to `target` already failed and will weaken
                // `target`'s predicate before the next wave re-checks all of
                // its arrivals, so proving more arrivals to `target` now is
                // discarded work.
                if will_weaken.contains(&target) {
                    continue;
                }
                if !changes.is_empty() {
                    let mut affected = changes.contains(&target);
                    for &block in changes {
                        if affected {
                            break;
                        }
                        affected = machine
                            .graph
                            .dominates(ProgramPoint::BlockEntry(block), point)?;
                    }
                    if !affected {
                        continue;
                    }
                }
            } else if precomputed_goal.is_some() && !will_weaken.is_empty() {
                let (target, _, _) = machine
                    .storage
                    .arrival(edge, Construct::Obligation(obligation))?;
                if will_weaken.contains(&target) {
                    continue;
                }
            }
            let kind = ObligationKind::ArrivalInvariant { edge };
            let formed = match precomputed_goal {
                Some(formed) => formed,
                None => goal(
                    machine.module,
                    machine.lowered,
                    (machine.storage, references),
                    machine.id,
                    obligation,
                    &kind,
                    tables,
                    machine.types,
                    machine.ranking_bindings,
                ),
            };
            let verdict = formed.and_then(|goal| {
                let mut certify = |goal| {
                    let knowledge = match &mut knowledge {
                        Some(index) => index,
                        None => {
                            knowledge.insert(crate::KnowledgeIndex::new(machine.graph, tables)?)
                        }
                    };
                    crate::decide_indexed_with_arrivals(
                        machine.context,
                        machine.graph,
                        tables,
                        knowledge,
                        machine.id,
                        obligation,
                        point,
                        goal,
                        machine.unreached,
                        &machine.plan.verified_arrivals,
                        slot,
                        activity,
                        counterexamples.as_deref_mut(),
                        decided.is_some(),
                    )
                    .map(Discharged::Certificate)
                };
                if let Proposition::DeclarationIdentity(clause) = &goal
                    && !clause.is_float_meaning()
                {
                    return crate::decide_identity(clause, certify, || {
                        crate::equality::discharge(
                            machine.module,
                            machine.lowered,
                            tables,
                            machine.graph,
                            machine.storage,
                            point,
                            obligation,
                            clause,
                            machine.law_instances.instances,
                            machine.law_instances.identities,
                            &mut machine.storage.at_entry(references, tables),
                        )
                        .map(Discharged::Identity)
                    });
                }
                certify(goal)
            });
            let refuse = |detail: &str| {
                refusal(
                    RefusalReason::ForeignIdentity,
                    machine.id,
                    Construct::Obligation(obligation),
                    detail,
                )
            };
            slot_proved[slot] = verdict.is_ok();
            if verdict.is_err() {
                let (target, _, _) = machine
                    .storage
                    .arrival(edge, Construct::Obligation(obligation))?;
                if let Some(row) = predicate_row(tables, target)
                    && !failed.contains(&(target, row))
                {
                    let required = declared
                        .iter()
                        .find(|(block, _)| *block == target)
                        .map_or(&Proposition::Truth, |(_, predicate)| predicate);
                    if tables
                        .knowledge
                        .get(row)
                        .and_then(|entry| tables.propositions.get(entry.proposition))
                        .is_some_and(|current| current != *required)
                    {
                        will_weaken.push(target);
                    }
                    failed.push((target, row));
                }
            }
            if let Some(verdicts) = decided.as_deref_mut() {
                *verdicts
                    .get_mut(index)
                    .ok_or_else(|| refuse("the obligation is past the end of the verdicts"))? =
                    Some(verdict);
            } else {
                save_verdict(slot, index, verdict, &mut saved_verdicts);
            }
        }
        changed_since = weakened.len();
        for (target, row) in failed {
            let predicate = tables
                .knowledge
                .get(row)
                .map(|row| row.proposition)
                .ok_or_else(|| {
                    refusal(
                        RefusalReason::ForeignIdentity,
                        machine.id,
                        Construct::Block(target),
                        "a join predicate row has no proposition",
                    )
                })?;
            let required = declared
                .iter()
                .find(|(block, _)| *block == target)
                .map_or(Proposition::Truth, |(_, predicate)| predicate.clone());
            let id = tables.propositions.intern(required);
            if predicate != id {
                tables
                    .knowledge
                    .get_mut(row)
                    .expect("read the knowledge row above")
                    .proposition = id;
                weakened.push(target);
            }
        }
        if weakened.len() == changed_since {
            if reuse
                && decided.is_none()
                && slot_proved.iter().all(|&ok| ok)
                && let Some(rows) = tables.knowledge.contract_and_join_rows()
            {
                let (prior, added) = rows.split_at(prior_len.expect("shared body"));
                let retain = |rows: &[terminal_check_tables::values::KnowledgeRow]| {
                    rows.iter()
                        .map(|row| Some((row.clone(), tables.propositions.get(row.proposition)?)))
                        .collect::<Option<Vec<_>>>()
                };
                // A phase that already contained a block invariant could have
                // had that row strengthened in place rather than appended.
                if !prior
                    .iter()
                    .any(|row| matches!(row.justification, Justification::BlockInvariant { .. }))
                    && let (Some(premises), Some(additions)) = (retain(prior), retain(added))
                {
                    let verdicts = saved_verdicts
                        .and_then(|slots| slots.into_iter().collect::<Option<Vec<_>>>());
                    *machine.plan.checked.lock().expect("join facts") = Some(CheckedJoinFacts {
                        unreached: machine.unreached.to_vec(),
                        premises,
                        additions,
                        declared,
                        weakened: weakened.clone(),
                        verdicts,
                    });
                }
            }
            if decided.is_some() {
                machine.plan.release_caches();
            }
            return Ok(weakened);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn join_factors_nested_conjuncts_and_keeps_alternatives_intact() {
        use Proposition::{Conjunction as And, Disjunction as Or, Implication};
        let atom = |n| Proposition::Atom(semantic_vocabulary::PropositionId::new(n).unwrap());
        let either = Or(vec![atom(1), atom(2)]);
        let implies = Implication {
            premise: Box::new(atom(3)),
            conclusion: Box::new(atom(4)),
        };
        let common = vec![either.clone(), implies.clone()];
        let prefix = connective(common.clone(), true);
        let left = And(vec![either.clone(), And(vec![implies.clone(), atom(5)])]);
        let right = And(vec![implies, either, atom(6)]);
        let mut expected = common;
        expected.push(Or(vec![atom(5), atom(6)]));
        assert_eq!(
            joined_predicate(vec![left.clone(), right.clone()]),
            connective(expected, true)
        );
        assert_eq!(joined_predicate(vec![left, right, prefix.clone()]), prefix);
        let disjoint = vec![Or(vec![atom(1), atom(2)]), And(vec![atom(1), atom(3)])];
        assert_eq!(
            joined_predicate(disjoint.clone()),
            connective(disjoint, false)
        );
    }

    #[test]
    fn retained_connectives_store_their_distinct_operands() {
        let first = Proposition::Equal(ScalarTerm::Boolean(false), ScalarTerm::Boolean(true));
        let second = Proposition::Equal(ScalarTerm::Boolean(true), ScalarTerm::Boolean(false));
        for conjunction in [true, false] {
            let unit = if conjunction {
                Proposition::Truth
            } else {
                Proposition::Falsehood
            };
            let candidates = [second.clone(), unit, first.clone(), second.clone()];
            let parts = candidates.iter().cycle().take(4096).cloned().collect();
            let result = connective(parts, conjunction);
            let retained = match (conjunction, result) {
                (true, Proposition::Conjunction(parts))
                | (false, Proposition::Disjunction(parts)) => parts,
                _ => panic!("two distinct operands must retain their connective"),
            };
            assert_eq!(retained, [first.clone(), second.clone()]);
            assert!(retained.capacity() <= 2 * retained.len());
        }
    }

    #[test]
    fn structural_only_join_snapshots_keep_every_distinct_arrival() {
        fn judged(text: &str) -> Vec<crate::RouteVerdict> {
            let mut sources = crate::source_inputs::SourceMap::default();
            let source = sources
                .add_checked_instance(
                    "package/main.omg".into(),
                    text.to_owned(),
                    "package".into(),
                    None,
                    source_admission::SourceOrigin::User,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Product,
                )
                .source_id;
            let tokens = crate::frontend_fixture::Lexer::new(text)
                .tokenize()
                .unwrap();
            let syntax =
                crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
            let mut request = crate::resolution::ResolutionRequest::new(syntax);
            request.sources = Some(std::sync::Arc::new(sources));
            let resolved = crate::resolution::test_support::resolve_complete(request).unwrap();
            let typed = crate::prepare_fixture(
                crate::typing::lower_symbol_resolved_trees(&resolved).unwrap(),
            );
            let prepared = crate::lowering::prepare_compilation(
                &typed,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[],
                    subjects: &[None],
                    purpose: source_provenance::DependencyScope::Product,
                    selected: &[],
                    bindings: &[],
                    supplies: &[],
                },
                terminal_codec::TerminalPublication::Invocation,
            )
            .expect("fixture must lower to checker input");
            let verdicts = crate::judge_compilation(prepared.program);
            assert!(!verdicts.is_empty(), "the real source must be checked");
            verdicts.into_iter().map(Result::unwrap).collect()
        }
        let source = r#"
            data Cell [copy] requires value <= 2u8 { value: u8; }
            public machine main(flag: bool) -> u8
            ensures result == 1u8 || result == 2u8 {
                let cell: Cell = match flag {
                    true -> Cell { value: 1u8 },
                    false -> Cell { value: 2u8 }
                };
                cell.value
            }
        "#;
        let positive = judged(source);
        assert!(
            positive
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "{positive:?}"
        );
        let changed = source.replace("result == 1u8 || result == 2u8", "result == 1u8");
        assert_ne!(source, changed);
        let negative = judged(&changed);
        let mut guarantee_refused = false;
        for verdict in negative {
            match verdict {
                crate::RouteVerdict::Accepted(_) => {}
                crate::RouteVerdict::Rejected {
                    formations,
                    violations,
                    unproved,
                    unestablished,
                    conflicts,
                    exceeded,
                } => {
                    assert!(
                        formations.is_empty()
                            && violations.is_empty()
                            && unestablished.is_empty()
                            && conflicts.is_empty()
                            && exceeded.is_empty(),
                        "the twin must fail only its actual result guarantee"
                    );
                    assert!(!unproved.is_empty());
                    assert!(
                        unproved.iter().all(|failure| matches!(
                            failure.kind,
                            ObligationKind::NormalGuarantee { .. }
                                | ObligationKind::PublishedGuarantee { .. }
                        )),
                        "an unrelated proof refusal is not the intended twin: {unproved:?}"
                    );
                    guarantee_refused = true;
                }
                other => panic!("an unserved or malformed program is not the twin: {other:?}"),
            }
        }
        assert!(guarantee_refused, "both real arrivals must remain possible");
    }

    #[test]
    fn structural_join_snapshots_preserve_branch_local_call_postconditions() {
        fn judged(text: &str) -> Vec<crate::RouteVerdict> {
            let mut sources = crate::source_inputs::SourceMap::default();
            let source = sources
                .add_checked_instance(
                    "package/main.omg".into(),
                    text.to_owned(),
                    "package".into(),
                    None,
                    source_admission::SourceOrigin::User,
                    source_admission::SourceResolutionStratum::Base,
                    source_provenance::DependencyScope::Product,
                )
                .source_id;
            let tokens = crate::frontend_fixture::Lexer::new(text)
                .tokenize()
                .unwrap();
            let syntax =
                crate::frontend_fixture::parse_syntax_trees_with_id(source, &tokens).unwrap();
            let mut request = crate::resolution::ResolutionRequest::new(syntax);
            request.sources = Some(std::sync::Arc::new(sources));
            let resolved = crate::resolution::test_support::resolve_complete(request).unwrap();
            let typed = crate::prepare_fixture(
                crate::typing::lower_symbol_resolved_trees(&resolved).unwrap(),
            );
            let prepared = crate::lowering::prepare_compilation(
                &typed,
                crate::lowering::Compilation {
                    calling: None,
                    providers: None,
                    declaration_metadata: &[],
                    entries: &[],
                    subjects: &[None],
                    purpose: source_provenance::DependencyScope::Product,
                    selected: &[],
                    bindings: &[],
                    supplies: &[],
                },
                terminal_codec::TerminalPublication::Invocation,
            )
            .expect("fixture must lower to checker input");
            crate::judge_compilation(prepared.program)
                .into_iter()
                .map(Result::unwrap)
                .collect()
        }
        let source = r#"
            data Carrier [copy] { total: u64; tag: u64; }
            public machine reading(x: u64) -> u64 ensures result >= 1000u64 {
                match x >= 1000u64 { true -> x, false -> 1000u64 }
            }
            public machine main(flag: bool, x: u64) -> u64 {
                let carrier: Carrier = match flag {
                    true -> Carrier { total: reading(x), tag: 17u64 },
                    false -> Carrier { total: reading(x), tag: 29u64 }
                };
                carrier.total - 1000u64
            }
        "#;
        let positive = judged(source);
        assert!(
            positive
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "{positive:?}"
        );
        let weak = source.replace(
            "ensures result >= 1000u64 {\n                match x >= 1000u64 { true -> x, false -> 1000u64 }",
            "ensures result >= 999u64 {\n                match x >= 999u64 { true -> x, false -> 999u64 }",
        );
        let negative = judged(&weak);
        assert!(
            negative
                .iter()
                .any(|verdict| matches!(verdict, crate::RouteVerdict::Rejected { unproved, .. } if !unproved.is_empty())),
            "weak postcondition must not prove subtraction without underflow: {negative:?}"
        );
    }

    #[test]
    fn renaming_preserves_local_storage_subjects_and_swaps_values_simultaneously() {
        let from = ValueId::new(1).unwrap();
        let to = ValueId::new(2).unwrap();
        let root = semantic_vocabulary::PlaceId::new(7).unwrap();
        let integer =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap();
        let extent = ScalarTerm::ViewExtent {
            root,
            path: Vec::new(),
            scalar_type: integer,
        };
        let membership = Proposition::StructuralCaseMembership {
            subject: semantic_vocabulary::StructuralCaseSubject::new(root, Vec::new()),
            case: semantic_vocabulary::StructuralCaseId::new(3).unwrap(),
        };
        let predicate = Proposition::Conjunction(vec![
            Proposition::LessThan(
                ScalarTerm::value(from, ScalarType::Integer(integer)),
                extent.clone(),
            ),
            Proposition::Equal(
                ScalarTerm::value(to, ScalarType::Integer(integer)),
                ScalarTerm::value(from, ScalarType::Integer(integer)),
            ),
            membership.clone(),
        ]);
        let renamed = rename(&predicate, &[(from, to), (to, from)]);
        assert_eq!(
            renamed,
            Proposition::Conjunction(vec![
                Proposition::LessThan(ScalarTerm::value(to, ScalarType::Integer(integer)), extent),
                Proposition::Equal(
                    ScalarTerm::value(from, ScalarType::Integer(integer)),
                    ScalarTerm::value(to, ScalarType::Integer(integer))
                ),
                membership,
            ])
        );
    }
}
