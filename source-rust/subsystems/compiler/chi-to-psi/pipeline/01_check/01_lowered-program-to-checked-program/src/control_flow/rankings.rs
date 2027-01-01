// Validates natural-ranking termination cycles, normalizes rank observations, forms lexicographic comparison goals, and settles preserving edges.

use crate::control_flow::csr_scc::CsrGraph;
use crate::storage::places::InlineBitset;
use crate::{graph::Graph, places::Storage, refusal};
use semantic_vocabulary::{
    BlockId, CycleComponentId, EdgeId, IntegerType, IntegerValue, MachineId, ObligationId,
    Proposition, ScalarTerm, ScalarType, ValueId,
};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{Checked, Construct, MachineTables, ProgramPoint, RefusalReason};
use terminal_psi::{
    OperationKind, StructuralArgument, TerminalIntegerRankValue, TerminalMachine,
    TerminalNaturalCycle, TerminalNaturalRankComparison, TerminalRankedScc,
};
use terminal_semantics::descriptor_results::DescriptorAnalysis;

/// A finite integer tuple cannot decrease forever in lexicographic order.
/// Keep its carriers and private value bindings with this judgment, so the
/// graph alone cannot stand in for the relation that was checked.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteIntegerRanking {
    pub component: CycleComponentId,
    pub carriers: Vec<IntegerType>,
    pub bindings: TerminalNaturalCycle,
}

fn foreign(machine: MachineId, detail: &str) -> terminal_check_tables::Refusal {
    refusal(
        RefusalReason::ForeignIdentity,
        machine,
        Construct::Machine,
        detail,
    )
}

fn cycles(machine: &TerminalMachine) -> &[TerminalNaturalCycle] {
    match &machine.ranked_scc {
        Some(TerminalRankedScc::Natural(cycles)) => cycles,
        Some(TerminalRankedScc::SynchronizationRetry(_)) | None => &[],
    }
}

/// A ranked cycle owes one well-foundedness question and a comparison at
/// every internal edge. The lowered form fixes each question's location.
pub(crate) fn owed(
    machine: &TerminalMachine,
) -> impl Iterator<Item = (ObligationKind, ProgramPoint, Construct)> + '_ {
    cycles(machine).iter().flat_map(move |cycle| {
        let component = terminal_semantics::control_graph::control_cycle_identity(machine, cycle);
        cycle
            .ranks
            .first()
            .map(|rank| {
                (
                    ObligationKind::WellFoundedness { component },
                    ProgramPoint::BlockEntry(rank.block),
                    Construct::Block(rank.block),
                )
            })
            .into_iter()
            .chain(cycle.edges.iter().map(move |edge| {
                (
                    ObligationKind::RankComparison {
                        component,
                        edge: edge.edge,
                    },
                    ProgramPoint::Edge(edge.edge),
                    Construct::Edge(edge.edge),
                )
            }))
    })
}

pub(crate) fn claims_strict(machine: &TerminalMachine, edge: EdgeId) -> Option<bool> {
    cycles(machine)
        .iter()
        .flat_map(|cycle| &cycle.edges)
        .find(|row| row.edge == edge)
        .map(|row| row.comparison == TerminalNaturalRankComparison::Strict)
}

#[derive(Clone, Copy)]
struct Binding {
    component: CycleComponentId,
    cycle: usize,
    comparison: Option<usize>,
}

/// Keep the associations established during admission. Later proof queries
/// borrow the checked rows instead of hashing and searching the graph again.
pub(crate) struct Bindings {
    machine: MachineId,
    rows: arena::FlatFnvMap<u64, Binding>,
    contains_preserving_cycle: InlineBitset, // Set for each cycle_index whose Preserving-only subgraph still has a cycle.
}

impl Bindings {
    fn get<'a>(
        &self,
        machine: &'a TerminalMachine,
        obligation: ObligationId,
        component: CycleComponentId,
    ) -> Checked<(Binding, &'a TerminalNaturalCycle)> {
        let binding = self
            .rows
            .get(obligation.get())
            .copied()
            .filter(|binding| self.machine == machine.id && binding.component == component)
            .ok_or_else(|| {
                foreign(
                    machine.id,
                    "ranking obligation has no checked component binding",
                )
            })?;
        let cycle = cycles(machine).get(binding.cycle).ok_or_else(|| {
            foreign(
                machine.id,
                "ranking component binding is outside the machine",
            )
        })?;
        Ok((binding, cycle))
    }
}

/// Control-flow and rank identities are fixed by lowering. A rank that
/// observes a borrowed descriptor or scalar field also depends on the currently
/// published callee write effects, so keep the exact interval that must preserve it.
#[derive(Debug, Clone, Copy)]
enum ObservedStorageKind {
    Extent,
    ScalarField,
}

#[derive(Debug, Clone)]
struct DescriptorInterval {
    source: StructuralArgument,
    block: BlockId,
    from: usize,
    until: usize,
    kind: ObservedStorageKind,
    refusal: &'static str,
}

pub(crate) struct Plan {
    bindings: std::sync::Arc<Bindings>,
    descriptors: std::sync::Arc<[DescriptorInterval]>, // Storage intervals that must stay unmodified between observation and use.
    pure_callees: std::sync::Arc<[MachineId]>, // Deduplicated callees invoked inside rank expressions; checked pure/terminating at admit time.
    verify_sync_retry: bool, // True when this machine relies on `TerminalRankedScc::SynchronizationRetry`.
}

impl Plan {
    pub(crate) fn admit<'source>(
        &self,
        storage: &Storage<'source>,
        references: &mut DescriptorAnalysis<'source>,
        module: &terminal_psi::TerminalModule,
        slots: &terminal_semantics::MachineSlots,
    ) -> Checked<std::sync::Arc<Bindings>> {
        let machine_at = |id| {
            slots
                .slot(id)
                .and_then(|slot| module.machines.get(slot))
                .filter(|body| body.id == id)
        };
        if self.verify_sync_retry {
            let machine = machine_at(self.bindings.machine).ok_or_else(|| {
                foreign(
                    self.bindings.machine,
                    "synchronization retry machine is outside the module",
                )
            })?;
            let Some(TerminalRankedScc::SynchronizationRetry(sync_cycles)) = &machine.ranked_scc
            else {
                return Err(foreign(
                    self.bindings.machine,
                    "expected synchronization retry ranking witness",
                ));
            };
            crate::control_flow::sync_termination::verify_retry_cycles(
                module,
                machine,
                sync_cycles,
            )?;
        }
        for &callee in self.pure_callees.iter() {
            if callee == self.bindings.machine {
                return Err(foreign(
                    self.bindings.machine,
                    "ranking observation cannot call its own machine",
                ));
            }
            let target = machine_at(callee);
            let Some(target) = target else {
                return Err(foreign(
                    self.bindings.machine,
                    "ranking call targets a machine outside the module",
                ));
            };
            if !target.structural_parameters.is_empty()
                || target.contract.termination != semantic_vocabulary::Termination::Terminates
                || target.contract.published_may_suspend
                || target.contract.published_may_block
                || !target.contract.crash_routes.is_empty()
                || !target.contract.published_service_ceiling.is_empty()
                || !target.contract.published_synchronous_entries.is_empty()
            {
                return Err(foreign(
                    self.bindings.machine,
                    "ranking call requires a pure, terminating, crash-free scalar machine",
                ));
            }
        }
        for interval in self.descriptors.iter() {
            let kept = match interval.kind {
                ObservedStorageKind::Extent => storage.rank_descriptor_kept(
                    references,
                    &interval.source,
                    interval.block,
                    interval.from,
                    interval.until,
                )?,
                ObservedStorageKind::ScalarField => storage.rank_scalar_field_kept(
                    references,
                    &interval.source,
                    interval.block,
                    interval.from,
                    interval.until,
                )?,
            };
            if !kept {
                return Err(foreign(self.bindings.machine, interval.refusal));
            }
        }
        Ok(self.bindings.clone())
    }
}

pub(crate) fn form(
    machine: &TerminalMachine,
    tables: &MachineTables,
    graph: &Graph,
    declarations: &[terminal_psi::StructuralTypeDeclaration],
) -> Checked<Plan> {
    let ranked = cycles(machine);
    let is_single_block_acyclic = machine.ranked_scc.is_none()
        && machine.blocks.len() == 1
        && machine.blocks[0].id == machine.entry
        && matches!(
            machine.blocks[0].terminator,
            terminal_psi::Terminator::Return { .. }
                | terminal_psi::Terminator::ReturnUnit { .. }
                | terminal_psi::Terminator::ReturnStructural { .. }
                | terminal_psi::Terminator::Crash { .. }
                | terminal_psi::Terminator::EliminateEmpty { .. }
                | terminal_psi::Terminator::InvokeNoNormal { .. }
                | terminal_psi::Terminator::ExternalCompletion { .. }
                | terminal_psi::Terminator::PrivilegeExit { .. }
        );
    let actual = if !is_single_block_acyclic
        && (machine.ranked_scc.is_some()
            || machine.contract.termination == semantic_vocabulary::Termination::Terminates)
    {
        terminal_semantics::control_graph::control_cycle_members(machine).map_err(|_| {
            foreign(
                machine.id,
                "ranking requires a complete valid reachable control graph",
            )
        })?
    } else {
        Vec::new()
    };
    if let Some(TerminalRankedScc::SynchronizationRetry(sync_cycles)) = &machine.ranked_scc {
        if machine.contract.termination != semantic_vocabulary::Termination::Terminates {
            return Err(refusal(
                RefusalReason::Violation,
                machine.id,
                Construct::Machine,
                "synchronization retry witness requires a terminating machine contract",
            ));
        }
        if sync_cycles.len() != actual.len() {
            return Err(foreign(
                machine.id,
                "synchronization retry components do not cover the actual cyclic control graph",
            ));
        }
        for (cycle, members) in sync_cycles.iter().zip(&actual) {
            if cycle.blocks != *members {
                return Err(foreign(
                    machine.id,
                    "synchronization retry blocks do not follow exact cyclic component membership",
                ));
            }
            let mut internal = Vec::new();
            for member in members {
                let block = machine
                    .blocks
                    .get(usize::try_from(member.get() - 1).unwrap_or(usize::MAX))
                    .filter(|block| block.id == *member)
                    .ok_or_else(|| {
                        foreign(machine.id, "sync retry component member has no block")
                    })?;
                internal.extend(
                    block
                        .terminator
                        .successor_edges()
                        .into_iter()
                        .filter(|(_, target)| members.binary_search(target).is_ok())
                        .map(|(edge, target)| (edge, block.id, target)),
                );
            }
            if cycle.edges.len() != internal.len()
                || cycle
                    .edges
                    .iter()
                    .zip(&internal)
                    .any(|(edge, &(edge_id, source, target))| {
                        (edge.edge, edge.source, edge.target) != (edge_id, source, target)
                    })
            {
                return Err(foreign(
                    machine.id,
                    "synchronization retry edges do not match every actual internal edge in canonical order",
                ));
            }
        }
        return Ok(Plan {
            bindings: std::sync::Arc::new(Bindings {
                machine: machine.id,
                rows: arena::FlatFnvMap::new(),
                contains_preserving_cycle: InlineBitset::new(),
            }),
            descriptors: std::sync::Arc::from([]),
            pure_callees: std::sync::Arc::from([]),
            verify_sync_retry: true,
        });
    }
    if machine.contract.termination == semantic_vocabulary::Termination::Terminates
        && ranked.is_empty()
        && let Some(members) = actual.first()
    {
        return Err(refusal(
            RefusalReason::Violation,
            machine.id,
            members
                .first()
                .copied()
                .map_or(Construct::Machine, Construct::Block),
            "contract termination promise over an unranked cycle",
        ));
    }
    if machine.ranked_scc.is_some() && ranked.len() != actual.len() {
        return Err(foreign(
            machine.id,
            "ranked components do not cover the actual cyclic control graph",
        ));
    }
    let arguments = if ranked.is_empty() {
        Vec::new()
    } else {
        edge_arguments(machine)
    };
    if arguments.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(foreign(
            machine.id,
            "rank edge has more than one successor argument list",
        ));
    }
    let mut expected = Vec::new();
    let mut rank_slots = Vec::new();
    let mut contains_preserving_cycle = InlineBitset::new();
    let mut descriptors = Vec::new();
    let mut pure_callees = Vec::new();
    let mut normalizer = Normalize {
        declarations,
        machine,
        tables,
        graph,
        descriptors: &mut descriptors,
        pure_callees: &mut pure_callees,
        arguments: &arguments,
        ranks: RankArena::default(),
    };
    for (cycle_index, (cycle, members)) in ranked.iter().zip(&actual).enumerate() {
        if cycle.ranks.len() != members.len()
            || cycle
                .ranks
                .iter()
                .zip(members)
                .any(|(rank, member)| rank.block != *member)
        {
            return Err(foreign(
                machine.id,
                "rank bindings do not follow exact cyclic component membership",
            ));
        }
        let mut internal = Vec::new();
        for member in members {
            let block = machine
                .blocks
                .get(usize::try_from(member.get() - 1).unwrap_or(usize::MAX))
                .filter(|block| block.id == *member)
                .ok_or_else(|| foreign(machine.id, "rank component member has no block"))?;
            internal.extend(
                block
                    .terminator
                    .successor_edges()
                    .into_iter()
                    .filter(|(_, target)| members.binary_search(target).is_ok())
                    .map(|(edge, target)| (edge, block.id, target)),
            );
        }
        if cycle.edges.len() != internal.len()
            || cycle
                .edges
                .iter()
                .zip(&internal)
                .any(|(edge, &(edge_id, source, target))| {
                    (edge.edge, edge.source, edge.target) != (edge_id, source, target)
                })
        {
            return Err(foreign(
                machine.id,
                "rank edges do not match every actual internal edge in canonical order",
            ));
        }
        let first = cycle
            .ranks
            .first()
            .ok_or_else(|| foreign(machine.id, "empty ranking component"))?;
        let signature = cycle
            .rank_values(first.values)
            .ok_or_else(|| foreign(machine.id, "ranking has no complete nonempty carrier tuple"))?;
        if signature.iter().any(|rank| {
            !rank
                .integer_type
                .width()
                .is_some_and(|width| !matches!(width, semantic_vocabulary::IntegerWidth::Bits(0)))
        }) {
            return Err(foreign(
                machine.id,
                "ranking requires finite integer carriers",
            ));
        }
        let observation_slots = cycle.observations.len() + 1;
        let mut used = InlineBitset::new();
        for rank in &cycle.ranks {
            let values = cycle
                .rank_values(rank.values)
                .ok_or_else(|| foreign(machine.id, "rank tuple changes carrier or arity"))?;
            for handle in rank.values.handles() {
                let slot = handle.arena_index() as usize;
                if slot >= observation_slots {
                    return Err(foreign(machine.id, "rank observation is outside its arena"));
                }
                used.insert(slot);
            }
            for value in values {
                normalizer.typed(*value)?;
                let at = machine
                    .blocks
                    .get(usize::try_from(rank.block.get() - 1).unwrap_or(usize::MAX))
                    .filter(|block| block.id == rank.block)
                    .ok_or_else(|| foreign(machine.id, "rank has no block"))?;
                for (edge, _) in at.terminator.successor_edges() {
                    normalizer.available(value.value, ProgramPoint::Edge(edge))?;
                }
            }
        }
        let component = terminal_semantics::control_graph::control_cycle_identity(machine, cycle);
        expected.push((
            (component, None),
            ProgramPoint::BlockEntry(first.block),
            Binding {
                component,
                cycle: cycle_index,
                comparison: None,
            },
        ));
        for (comparison, edge) in cycle.edges.iter().enumerate() {
            let target = cycle
                .ranks
                .binary_search_by_key(&edge.target, |rank| rank.block)
                .ok()
                .map(|position| &cycle.ranks[position])
                .ok_or_else(|| foreign(machine.id, "rank edge has no target rank"))?;
            let target_values = cycle
                .rank_values(target.values)
                .ok_or_else(|| foreign(machine.id, "target rank has an invalid tuple"))?;
            let successors = cycle
                .rank_values(edge.successor_ranks)
                .ok_or_else(|| foreign(machine.id, "successor rank changes carrier or arity"))?;
            for handle in edge.successor_ranks.handles() {
                let slot = handle.arena_index() as usize;
                if slot >= observation_slots {
                    return Err(foreign(
                        machine.id,
                        "successor observation is outside its arena",
                    ));
                }
                used.insert(slot);
            }
            let (actuals, _) = edge_actuals(machine.id, &arguments, edge.edge)?;
            for (target_rank, successor) in target_values.iter().zip(successors) {
                normalizer.typed(*successor)?;
                normalizer.available(successor.value, ProgramPoint::Edge(edge.edge))?;
                normalizer.corresponds(
                    edge.target,
                    target_rank.value,
                    successor.value,
                    edge.edge,
                    actuals,
                )?;
            }
            expected.push((
                (component, Some(edge.edge)),
                ProgramPoint::Edge(edge.edge),
                Binding {
                    component,
                    cycle: cycle_index,
                    comparison: Some(comparison),
                },
            ));
        }
        if cycle
            .observations
            .iter()
            .any(|(handle, _)| !used.contains(handle.arena_index() as usize))
        {
            return Err(foreign(
                machine.id,
                "ranking has surplus unbound observations",
            ));
        }
        if !acyclic(machine, cycle, &mut rank_slots, |_, edge| {
            edge.comparison == TerminalNaturalRankComparison::Preserving
        })? {
            contains_preserving_cycle.insert(cycle_index);
        }
    }
    if expected.len() > 1 {
        expected.sort_by_key(|(key, _, _)| *key);
        if expected.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(foreign(
                machine.id,
                "duplicate ranking component or edge identity",
            ));
        }
    }
    let mut bindings = Bindings {
        machine: machine.id,
        rows: arena::FlatFnvMap::with_capacity(expected.len()),
        contains_preserving_cycle,
    };
    if expected.is_empty() {
        for (_, row) in tables.obligations.iter() {
            if matches!(
                row.kind,
                ObligationKind::WellFoundedness { .. } | ObligationKind::RankComparison { .. }
            ) {
                return Err(foreign(
                    machine.id,
                    "ranking obligation has no actual component or edge",
                ));
            }
        }
    } else {
        let mut claimed = InlineBitset::new();
        for (obligation, row) in tables.obligations.iter() {
            let key = match row.kind {
                ObligationKind::WellFoundedness { component } => (component, None),
                ObligationKind::RankComparison { component, edge } => (component, Some(edge)),
                ObligationKind::Claim { .. }
                | ObligationKind::Loan { .. }
                | ObligationKind::RestorationWindow { .. }
                | ObligationKind::DomainDebt { .. }
                | ObligationKind::EstablishmentDebt { .. }
                | ObligationKind::ExecutableMembership { .. }
                | ObligationKind::IrrefutableCase { .. }
                | ObligationKind::IntegerWidthPositive { .. }
                | ObligationKind::RecordIndexCompatibility { .. }
                | ObligationKind::TheoremRequirement { .. }
                | ObligationKind::CallRequirement { .. }
                | ObligationKind::CollectionRequirement { .. }
                | ObligationKind::OperationSafety { .. }
                | ObligationKind::AssemblyInstructionContract { .. }
                | ObligationKind::DataDomain { .. }
                | ObligationKind::ArrivalInvariant { .. }
                | ObligationKind::NormalGuarantee { .. }
                | ObligationKind::PublishedGuarantee { .. }
                | ObligationKind::CrashCoverage { .. } => continue,
            };
            let Some(index) = expected.binary_search_by_key(&key, |(key, _, _)| *key).ok() else {
                return Err(foreign(
                    machine.id,
                    "ranking obligation has no actual component or edge",
                ));
            };
            if expected[index].1 != row.created_at || !claimed.insert(index) {
                return Err(foreign(
                    machine.id,
                    "ranking obligation is duplicate, stale, surplus or at another point",
                ));
            }
            bindings.rows.insert(obligation.get(), expected[index].2);
        }
        if !claimed.all_set(expected.len()) {
            return Err(foreign(
                machine.id,
                "ranking is missing an exact relation or edge obligation",
            ));
        }
    }
    if pure_callees.len() > 1 {
        if !pure_callees.is_sorted() {
            pure_callees.sort_unstable();
        }
        pure_callees.dedup();
    }
    Ok(Plan {
        bindings: std::sync::Arc::new(bindings),
        descriptors: std::sync::Arc::from(descriptors),
        pure_callees: std::sync::Arc::from(pure_callees),
        verify_sync_retry: false,
    })
}

type EdgeArguments<'a> = (EdgeId, &'a [ValueId], &'a [StructuralArgument]);

/// Borrow successor arguments once, including every arm of a case terminator.
/// A later query must not walk all blocks or all case arms again.
fn edge_arguments(machine: &TerminalMachine) -> Vec<EdgeArguments<'_>> {
    let mut arguments = Vec::with_capacity(machine.blocks.len());
    for block in &machine.blocks {
        match &block.terminator {
            terminal_psi::Terminator::Jump {
                edge,
                arguments: scalars,
                structural_arguments,
                ..
            } => {
                arguments.push((*edge, scalars.as_slice(), structural_arguments.as_slice()));
            }
            terminal_psi::Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                for successor in [when_true, when_false] {
                    arguments.push((
                        successor.edge,
                        successor.arguments.as_slice(),
                        successor.structural_arguments.as_slice(),
                    ));
                }
            }
            terminal_psi::Terminator::StructuralCase { cases, .. } => {
                arguments.extend(cases.iter().map(|successor| {
                    (
                        successor.edge,
                        &[] as &[ValueId],
                        successor.structural_arguments.as_slice(),
                    )
                }));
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
    if arguments.len() > 1 && !arguments.is_sorted_by_key(|(edge, _, _)| *edge) {
        arguments.sort_unstable_by_key(|(edge, _, _)| *edge);
    }
    arguments
}

fn edge_actuals<'a>(
    machine: MachineId,
    arguments: &[EdgeArguments<'a>],
    edge: EdgeId,
) -> Checked<(&'a [ValueId], &'a [StructuralArgument])> {
    let position = arguments
        .binary_search_by_key(&edge, |(edge, _, _)| *edge)
        .map_err(|_| foreign(machine, "rank edge has no canonical successor arguments"))?;
    let (_, scalars, structural) = arguments[position];
    Ok((scalars, structural))
}

fn acyclic(
    machine: &TerminalMachine,
    cycle: &TerminalNaturalCycle,
    rank_slots: &mut Vec<usize>,
    retain: impl Fn(usize, &terminal_psi::TerminalNaturalRankEdge) -> bool,
) -> Checked<bool> {
    let mut retained = cycle
        .edges
        .iter()
        .enumerate()
        .filter(|(index, edge)| retain(*index, edge))
        .peekable();
    if retained.peek().is_none() {
        return Ok(true);
    }
    // Reuse machine-sized scratch across components. Check the block at the
    // resulting slot so an entry left by another component can never match.
    rank_slots.resize(machine.blocks.len(), usize::MAX);
    let missing = || foreign(machine.id, "rank comparison has no component member");
    for (slot, rank) in cycle.ranks.iter().enumerate() {
        *rank_slots
            .get_mut((rank.block.get() - 1) as usize)
            .ok_or_else(missing)? = slot;
    }
    let rank_index = |block: BlockId| {
        rank_slots
            .get((block.get() - 1) as usize)
            .copied()
            .filter(|&slot| {
                cycle
                    .ranks
                    .get(slot)
                    .is_some_and(|rank| rank.block == block)
            })
            .ok_or_else(missing)
    };
    let mut retained_edges = Vec::new();
    for (_, edge) in retained {
        retained_edges.push((rank_index(edge.source)?, rank_index(edge.target)?));
    }
    let graph = CsrGraph::from_edges(cycle.ranks.len(), &retained_edges)
        .ok_or_else(|| foreign(machine.id, "invalid ranking graph dimensions"))?;
    Ok(graph.is_acyclic())
}

/// A changed rank expression can preserve its value. Try a weaker proof on
/// each unsettled strict claim, then check the proposed edge labels together.
pub(crate) fn settle_comparisons(
    machine: &TerminalMachine,
    bindings: &Bindings,
    decided: &mut [Option<Checked<crate::Discharged>>],
    mut certify: impl FnMut(ObligationId, EdgeId, Proposition) -> Checked<crate::Discharged>,
) -> Checked<()> {
    use crate::Discharged;
    use terminal_check_tables::UnprovedCause::{
        NoDerivation, NoRuleForGoalForm, OrderCounterexample,
    };

    let slot = |id: ObligationId| (id.get() - 1) as usize;
    // A counterexample to strict descent can still allow nonincrease.
    // Certify the weaker comparison before testing the whole cycle.
    let missing = |error: &terminal_check_tables::Refusal| {
        matches!(
            error.reason,
            RefusalReason::Unproved(NoDerivation | NoRuleForGoalForm | OrderCounterexample)
        )
    };
    if !bindings.rows.iter().any(|&(raw_id, binding)| {
        let id = ObligationId::new(raw_id).expect("nonzero obligation");
        binding.comparison.is_some()
            && matches!(&decided[slot(id)], Some(Err(error)) if missing(error))
    }) {
        return Ok(());
    }
    let mut members = vec![(None, Vec::new()); cycles(machine).len()];
    for &(raw_id, binding) in bindings.rows.iter() {
        let id = ObligationId::new(raw_id).expect("nonzero obligation");
        let (relation, edges) = &mut members[binding.cycle];
        if let Some(edge) = binding.comparison {
            edges.push((id, edge));
        } else {
            *relation = Some((id, binding.component));
        }
    }
    let mut rank_slots = Vec::new();
    for (cycle, (relation, edges)) in cycles(machine).iter().zip(members) {
        let Some((well_founded, component)) = relation else {
            return Err(foreign(
                machine.id,
                "checked cycle has no well-foundedness obligation",
            ));
        };
        if !matches!(
            &decided[slot(well_founded)],
            Some(Ok(Discharged::FiniteIntegerRanking(_)))
        ) {
            continue;
        }
        let mut probe = |obligation, edge, comparison| {
            let question = goal(machine, bindings, obligation, component, edge, comparison)?;
            match certify(obligation, edge, question) {
                Ok(discharged) => Ok(Some(discharged)),
                Err(error) if missing(&error) => Ok(None),
                Err(error) => Err(error),
            }
        };
        let mut weak_mask = InlineBitset::new();
        let mut weak_updates: Vec<(ObligationId, usize, crate::Discharged)> = Vec::new();
        for &(obligation, edge_index) in &edges {
            let edge = &cycle.edges[edge_index];
            if edge.comparison == TerminalNaturalRankComparison::Strict
                && matches!(&decided[slot(obligation)], Some(Err(error)) if missing(error))
                && let Some(discharged) = probe(obligation, edge.edge, Comparison::Preserving)?
            {
                weak_mask.insert(edge_index);
                weak_updates.push((obligation, edge_index, discharged));
            }
        }
        if weak_updates.is_empty() {
            continue;
        }
        let preserves = |edge_index: usize, edge: &terminal_psi::TerminalNaturalRankEdge| {
            edge.comparison == TerminalNaturalRankComparison::Preserving
                || weak_mask.contains(edge_index)
        };
        if acyclic(machine, cycle, &mut rank_slots, preserves)? {
            let Some(Ok(Discharged::FiniteIntegerRanking(checked))) =
                &mut decided[slot(well_founded)]
            else {
                return Err(foreign(
                    machine.id,
                    "settling a rank comparison lost its checked finite relation",
                ));
            };
            let checked = std::sync::Arc::make_mut(checked);
            for &(_, edge_index, _) in &weak_updates {
                checked.bindings.edges[edge_index].comparison =
                    TerminalNaturalRankComparison::Preserving;
            }
            for (obligation, _, discharged) in weak_updates {
                decided[slot(obligation)] = Some(Ok(discharged));
            }
            continue;
        }

        // Search failure alone leaves unsupported inputs incomplete. Diagnose a
        // nondecreasing circuit only when its actual transfers prove equality.
        let mut fixed_mask = InlineBitset::new();
        for (obligation, edge_index) in edges {
            let edge = &cycle.edges[edge_index];
            if preserves(edge_index, edge)
                && probe(obligation, edge.edge, Comparison::Equal)?.is_some()
            {
                fixed_mask.insert(edge_index);
            }
        }
        if !acyclic(machine, cycle, &mut rank_slots, |edge_index, _| {
            fixed_mask.contains(edge_index)
        })? {
            for (obligation, edge_index, _) in weak_updates {
                if fixed_mask.contains(edge_index) {
                    decided[slot(obligation)] = Some(Err(refusal(
                        RefusalReason::Unproved(NoDerivation),
                        machine.id,
                        Construct::Obligation(obligation),
                        "the caller and successor measures are provably equal here; the component contains a complete cycle of such transfers",
                    )));
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn publish_comparisons(
    machine: &mut TerminalMachine,
    discharge: &crate::MachineDischarge,
) -> Checked<()> {
    for verdict in discharge.verdicts.values() {
        let Ok(crate::Discharged::FiniteIntegerRanking(relation)) = verdict else {
            continue;
        };
        let index = cycles(machine)
            .iter()
            .position(|cycle| {
                terminal_semantics::control_graph::control_cycle_identity(machine, cycle)
                    == relation.component
            })
            .ok_or_else(|| foreign(machine.id, "checked ranking no longer names a cycle"))?;
        if let Some(TerminalRankedScc::Natural(cycles)) = &mut machine.ranked_scc
            && cycles[index] != relation.bindings
        {
            cycles[index].clone_from(&relation.bindings);
        }
    }
    Ok(())
}

pub(crate) fn well_founded(
    machine: &TerminalMachine,
    bindings: &Bindings,
    obligation: ObligationId,
    identity: CycleComponentId,
) -> Checked<FiniteIntegerRanking> {
    let (binding, cycle) = bindings.get(machine, obligation, identity)?;
    if binding.comparison.is_some() {
        return Err(foreign(
            machine.id,
            "well-foundedness names an edge comparison",
        ));
    }
    if bindings.contains_preserving_cycle.contains(binding.cycle) {
        return Err(refusal(
            RefusalReason::Unproved(terminal_check_tables::UnprovedCause::NoDerivation),
            machine.id,
            Construct::Obligation(obligation),
            "a complete cycle preserves the measure on every edge",
        ));
    }
    let rank = cycle
        .ranks
        .first()
        .and_then(|rank| cycle.rank_values(rank.values))
        .ok_or_else(|| foreign(machine.id, "ranking has no finite relation"))?;
    Ok(FiniteIntegerRanking {
        component: identity,
        carriers: rank.iter().map(|rank| rank.integer_type).collect(),
        bindings: cycle.clone(),
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Comparison {
    Claimed,
    Preserving,
    Equal,
}

pub(crate) fn edge_is_strict(
    machine: &TerminalMachine,
    bindings: &Bindings,
    obligation: ObligationId,
    identity: CycleComponentId,
    edge: EdgeId,
) -> bool {
    let Ok((binding, cycle)) = bindings.get(machine, obligation, identity) else {
        return false;
    };
    binding
        .comparison
        .and_then(|index| cycle.edges.get(index))
        .is_some_and(|claim| {
            claim.edge == edge && claim.comparison == TerminalNaturalRankComparison::Strict
        })
}

pub(crate) fn goal(
    machine: &TerminalMachine,
    bindings: &Bindings,
    obligation: ObligationId,
    identity: CycleComponentId,
    edge: EdgeId,
    comparison: Comparison,
) -> Checked<Proposition> {
    let (binding, cycle) = bindings.get(machine, obligation, identity)?;
    let edge = binding
        .comparison
        .and_then(|index| cycle.edges.get(index))
        .filter(|claim| claim.edge == edge)
        .ok_or_else(|| foreign(machine.id, "ranking has no exact edge comparison"))?;
    let before = cycle
        .ranks
        .binary_search_by_key(&edge.source, |rank| rank.block)
        .ok()
        .and_then(|index| cycle.rank_values(cycle.ranks[index].values))
        .ok_or_else(|| foreign(machine.id, "ranking comparison has no source tuple"))?;
    let after = cycle
        .rank_values(edge.successor_ranks)
        .ok_or_else(|| foreign(machine.id, "ranking comparison has no successor tuple"))?;
    let pair = |index: usize| {
        let scalar = ScalarType::Integer(before[index].integer_type);
        (
            ScalarTerm::value(after[index].value, scalar),
            ScalarTerm::value(before[index].value, scalar),
        )
    };
    let last = before
        .len()
        .checked_sub(1)
        .ok_or_else(|| foreign(machine.id, "ranking comparison has an empty tuple"))?;
    if comparison == Comparison::Equal {
        let equal = |index| {
            let (after, before) = pair(index);
            Proposition::Equal(after, before)
        };
        return Ok(if last == 0 {
            equal(0)
        } else {
            Proposition::Conjunction((0..=last).map(equal).collect())
        });
    }
    let (after, before_value) = pair(last);
    let strength = if comparison == Comparison::Preserving {
        TerminalNaturalRankComparison::Preserving
    } else {
        edge.comparison
    };
    let mut goal = match strength {
        TerminalNaturalRankComparison::Strict => Proposition::LessThan(after, before_value),
        TerminalNaturalRankComparison::Preserving => Proposition::LessOrEqual(after, before_value),
    };
    for index in (0..last).rev() {
        let (after, before) = pair(index);
        goal = Proposition::Disjunction(vec![
            Proposition::LessThan(after.clone(), before.clone()),
            Proposition::Conjunction(vec![Proposition::Equal(after, before), goal]),
        ]);
    }
    Ok(goal)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RankBinaryOp {
    ExactAdd,
    SaturatingAdd,
    WrappingAdd,
    TrappingAdd,
    ExactSubtract,
    SaturatingSubtract,
    WrappingSubtract,
    TrappingSubtract,
    ExactMultiply,
    SaturatingMultiply,
    WrappingMultiply,
    TrappingMultiply,
    ExactDivide,
    SaturatingDivide,
    WrappingDivide,
    TrappingDivide,
    ExactRemainder,
    SaturatingRemainder,
    WrappingRemainder,
    TrappingRemainder,
    ExactShiftLeft,
    WrappingShiftLeft,
    TrappingShiftLeft,
    ExactShiftRight,
    WrappingShiftRight,
    TrappingShiftRight,
    BitwiseAnd,
    BitwiseOr,
    BitwiseXor,
}

#[derive(Clone, Copy, Debug)]
struct RankValueId(u32);

#[derive(Default)]
struct RankArena {
    nodes: Vec<RankValue>,
}

impl RankArena {
    fn clear(&mut self) {
        self.nodes.clear();
    }

    fn push(&mut self, value: RankValue) -> RankValueId {
        let index = u32::try_from(self.nodes.len()).expect("rank value arena overflow");
        self.nodes.push(value);
        RankValueId(index)
    }

    fn get(&self, id: RankValueId) -> &RankValue {
        &self.nodes[id.0 as usize]
    }
}

#[derive(Debug)]
enum RankValue {
    Scalar(ValueId),
    Integer(IntegerValue),
    Application(semantic_vocabulary::ScalarApplicationId),
    Cast {
        to: IntegerType,
        operand: RankValueId,
    },
    TrappingConvert {
        to: IntegerType,
        operand: RankValueId,
    },
    View {
        to: IntegerType,
        operand: RankValueId,
    },
    BitwiseNot(RankValueId),
    Binary {
        op: RankBinaryOp,
        left: RankValueId,
        right: RankValueId,
    },
    Length {
        place: semantic_vocabulary::PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        source_value: Option<ValueId>,
        interval: Option<DescriptorInterval>,
    },
    FieldLength {
        place: semantic_vocabulary::PlaceId,
        path: Vec<terminal_psi::StructuralPathSegment>,
        field: semantic_vocabulary::StructuralFieldId,
        source_value: Option<ValueId>,
        interval: Option<DescriptorInterval>,
    },
    ScalarField {
        place: semantic_vocabulary::PlaceId,
        segments: Vec<terminal_psi::StructuralPathSegment>,
        indices: Vec<RankValueId>,
        source_value: Option<ValueId>,
        interval: Option<DescriptorInterval>,
    },
    Call {
        callee: MachineId,
        arguments: Vec<RankValueId>,
    },
}

fn push_matched_intervals(
    expected: Option<&DescriptorInterval>,
    actual: Option<&DescriptorInterval>,
    required: &mut Vec<DescriptorInterval>,
) -> Result<(), &'static str> {
    if let Some(interval) = expected {
        required.push(interval.clone());
    }
    let Some(interval) = actual else {
        return Err("successor storage changed after its rank observation");
    };
    required.push(interval.clone());
    Ok(())
}

fn match_rank_values(
    ranks: &RankArena,
    expected: RankValueId,
    actual: RankValueId,
    required: &mut Vec<DescriptorInterval>,
) -> Result<bool, &'static str> {
    let matched = match (ranks.get(expected), ranks.get(actual)) {
        (RankValue::Scalar(expected_value), RankValue::Scalar(actual_value)) => {
            expected_value == actual_value
        }
        (RankValue::Integer(expected_value), RankValue::Integer(actual_value)) => {
            expected_value == actual_value
        }
        (RankValue::Application(expected_value), RankValue::Application(actual_value)) => {
            expected_value == actual_value
        }
        (
            RankValue::Cast {
                to: to_a,
                operand: op_a,
            },
            RankValue::Cast {
                to: to_b,
                operand: op_b,
            },
        )
        | (
            RankValue::TrappingConvert {
                to: to_a,
                operand: op_a,
            },
            RankValue::TrappingConvert {
                to: to_b,
                operand: op_b,
            },
        )
        | (
            RankValue::View {
                to: to_a,
                operand: op_a,
            },
            RankValue::View {
                to: to_b,
                operand: op_b,
            },
        ) => to_a == to_b && match_rank_values(ranks, *op_a, *op_b, required)?,
        (RankValue::BitwiseNot(expected_value), RankValue::BitwiseNot(actual_value)) => {
            match_rank_values(ranks, *expected_value, *actual_value, required)?
        }
        (
            RankValue::Binary {
                op: op_a,
                left: l_a,
                right: r_a,
            },
            RankValue::Binary {
                op: op_b,
                left: l_b,
                right: r_b,
            },
        ) => {
            op_a == op_b
                && match_rank_values(ranks, *l_a, *l_b, required)?
                && match_rank_values(ranks, *r_a, *r_b, required)?
        }
        (
            RankValue::Length {
                place: p_a,
                path: path_a,
                source_value: src_a,
                interval: iv_a,
            },
            RankValue::Length {
                place: p_b,
                path: path_b,
                source_value: src_b,
                interval: iv_b,
            },
        ) => {
            if src_a.is_some() && src_a == src_b {
                return Ok(true);
            }
            if p_a != p_b || path_a != path_b {
                return Ok(false);
            }
            push_matched_intervals(iv_a.as_ref(), iv_b.as_ref(), required)?;
            true
        }
        (
            RankValue::FieldLength {
                place: p_a,
                path: path_a,
                field: f_a,
                source_value: src_a,
                interval: iv_a,
            },
            RankValue::FieldLength {
                place: p_b,
                path: path_b,
                field: f_b,
                source_value: src_b,
                interval: iv_b,
            },
        ) => {
            if src_a.is_some() && src_a == src_b {
                return Ok(true);
            }
            if p_a != p_b || path_a != path_b || f_a != f_b {
                return Ok(false);
            }
            push_matched_intervals(iv_a.as_ref(), iv_b.as_ref(), required)?;
            true
        }
        (
            RankValue::ScalarField {
                place: p_a,
                segments: seg_a,
                indices: idx_a,
                source_value: src_a,
                interval: iv_a,
            },
            RankValue::ScalarField {
                place: p_b,
                segments: seg_b,
                indices: idx_b,
                source_value: src_b,
                interval: iv_b,
            },
        ) => {
            if src_a.is_some() && src_a == src_b {
                return Ok(true);
            }
            if p_a != p_b || seg_a != seg_b || idx_a.len() != idx_b.len() {
                return Ok(false);
            }
            for (&expected_index, &actual_index) in idx_a.iter().zip(idx_b) {
                if !match_rank_values(ranks, expected_index, actual_index, required)? {
                    return Ok(false);
                }
            }
            push_matched_intervals(iv_a.as_ref(), iv_b.as_ref(), required)?;
            true
        }
        (
            RankValue::Call {
                callee: c_a,
                arguments: args_a,
            },
            RankValue::Call {
                callee: c_b,
                arguments: args_b,
            },
        ) => {
            if c_a != c_b || args_a.len() != args_b.len() {
                return Ok(false);
            }
            for (&expected_argument, &actual_argument) in args_a.iter().zip(args_b) {
                if !match_rank_values(ranks, expected_argument, actual_argument, required)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => false,
    };
    Ok(matched)
}

struct Normalize<'a> {
    declarations: &'a [terminal_psi::StructuralTypeDeclaration],
    machine: &'a TerminalMachine,
    tables: &'a MachineTables,
    graph: &'a Graph,
    descriptors: &'a mut Vec<DescriptorInterval>,
    pure_callees: &'a mut Vec<MachineId>,
    arguments: &'a [EdgeArguments<'a>],
    ranks: RankArena,
}

impl Normalize<'_> {
    fn typed(&self, rank: TerminalIntegerRankValue) -> Checked<()> {
        if !self.tables.values.get(rank.value).is_some_and(|row| {
            row.rigid.is_none() && row.scalar_type == ScalarType::Integer(rank.integer_type)
        }) {
            return Err(foreign(
                self.machine.id,
                "rank observation has another carrier or no executable value",
            ));
        }
        Ok(())
    }
    fn available(&self, value: ValueId, used: ProgramPoint) -> Checked<()> {
        let point = match self.tables.values.get(value).map(|row| row.origin) {
            Some(ValueOrigin::MachineParameter { .. }) => {
                ProgramPoint::BlockEntry(self.machine.entry)
            }
            Some(ValueOrigin::BlockParameter { block, .. }) => ProgramPoint::BlockEntry(block),
            Some(ValueOrigin::Operation(operation)) => ProgramPoint::AfterOperation(operation),
            _ => {
                return Err(foreign(
                    self.machine.id,
                    "ranking names a non-executable or undefined value",
                ));
            }
        };
        if !self.graph.dominates(point, used)? {
            return Err(foreign(
                self.machine.id,
                "rank observation is outside its actual scope",
            ));
        }
        Ok(())
    }
    fn corresponds(
        &mut self,
        target: BlockId,
        rank: ValueId,
        successor: ValueId,
        edge: EdgeId,
        actuals: &[ValueId],
    ) -> Checked<()> {
        let origin = self
            .tables
            .values
            .get(rank)
            .ok_or_else(|| foreign(self.machine.id, "target rank is undefined"))?
            .origin;
        match origin {
            ValueOrigin::BlockParameter { block, position } if block == target => {
                if actuals.get(position as usize).copied() == Some(successor) {
                    return Ok(());
                }
            }
            ValueOrigin::MachineParameter { .. } => {
                if rank == successor {
                    return Ok(());
                }
            }
            ValueOrigin::BlockParameter { block, .. } if block != target => {
                self.available(rank, ProgramPoint::BlockEntry(target))?;
                if rank == successor {
                    return Ok(());
                }
            }
            ValueOrigin::Operation(operation) => {
                let (owner, _) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
                if owner != target {
                    self.available(rank, ProgramPoint::BlockEntry(target))?;
                    if rank == successor {
                        return Ok(());
                    }
                } else {
                    self.ranks.clear();
                    let expected = self.value(
                        rank,
                        Some((target, edge, actuals)),
                        ProgramPoint::AfterOperation(operation),
                        &mut (self.tables.values.len() + 1),
                    )?;
                    let actual = self.value(
                        successor,
                        None,
                        ProgramPoint::Edge(edge),
                        &mut (self.tables.values.len() + 1),
                    )?;
                    let mut matched_intervals = Vec::new();
                    if match_rank_values(&self.ranks, expected, actual, &mut matched_intervals)
                        .map_err(|detail| foreign(self.machine.id, detail))?
                    {
                        self.descriptors.extend(matched_intervals);
                        return Ok(());
                    }
                }
            }
            ValueOrigin::MachineResult
            | ValueOrigin::BlockParameter { .. }
            | ValueOrigin::StorageContent { .. }
            | ValueOrigin::StorageCase { .. } => {}
        }
        Err(foreign(
            self.machine.id,
            "successor rank is not the target observation under its exact actual arguments",
        ))
    }
    fn value(
        &mut self,
        value: ValueId,
        substitution: Option<(BlockId, EdgeId, &[ValueId])>,
        used: ProgramPoint,
        budget: &mut usize,
    ) -> Checked<RankValueId> {
        *budget = budget
            .checked_sub(1)
            .ok_or_else(|| foreign(self.machine.id, "rank normalization does not end"))?;
        self.available(value, used)?;
        let origin = self
            .tables
            .values
            .get(value)
            .map(|row| row.origin)
            .ok_or_else(|| foreign(self.machine.id, "rank value is undefined"))?;
        match origin {
            ValueOrigin::MachineParameter { .. } => Ok(self.ranks.push(RankValue::Scalar(value))),
            ValueOrigin::BlockParameter { block, position } => {
                if let Some((target, edge, actuals)) = substitution
                    && target == block
                {
                    let actual = actuals.get(position as usize).copied().ok_or_else(|| {
                        foreign(self.machine.id, "rank substitution lost a scalar actual")
                    })?;
                    self.value(actual, None, ProgramPoint::Edge(edge), budget)
                } else {
                    Ok(self.ranks.push(RankValue::Scalar(value)))
                }
            }
            ValueOrigin::Operation(producer) => {
                let before = self.graph.locate(ProgramPoint::AfterOperation(producer))?;
                let machine = self.machine;
                let operation = machine
                    .blocks
                    .get(usize::try_from(before.0.get() - 1).unwrap_or(usize::MAX))
                    .and_then(|block| block.operations.get(before.1 - 1))
                    .filter(|operation| operation.id == producer)
                    .ok_or_else(|| foreign(self.machine.id, "rank producer is absent"))?;
                match &operation.kind {
                    OperationKind::IntegerConstant { value } => {
                        Ok(self.ranks.push(RankValue::Integer(*value)))
                    }
                    OperationKind::ReadScalarApplication { application } => {
                        Ok(self.ranks.push(RankValue::Application(*application)))
                    }
                    OperationKind::FixedArrayLength { .. } => {
                        let extent = terminal_semantics::fixed_array_length(
                            self.declarations.iter(),
                            machine,
                            operation,
                        )
                        .map_err(|reason| {
                            crate::refusal(
                                RefusalReason::ForeignIdentity,
                                machine.id,
                                Construct::Operation(operation.id),
                                reason,
                            )
                        })?;
                        match extent {
                            terminal_psi::ArrayExtent::Literal(length) => Ok(self
                                .ranks
                                .push(RankValue::Integer(IntegerValue::Unsigned(length.into())))),
                            terminal_psi::ArrayExtent::Application(application) => {
                                Ok(self.ranks.push(RankValue::Application(application)))
                            }
                            terminal_psi::ArrayExtent::Parameter { owner, value }
                                if owner == machine.id =>
                            {
                                self.value(value, substitution, used, budget)
                            }
                            terminal_psi::ArrayExtent::Parameter { .. } => Err(foreign(
                                machine.id,
                                "fixed-array rank has another machine's extent",
                            )),
                        }
                    }
                    OperationKind::ExactIntegerAdd { left, right, .. }
                    | OperationKind::SaturatingIntegerAdd { left, right }
                    | OperationKind::WrappingIntegerAdd { left, right }
                    | OperationKind::ExactIntegerSubtract { left, right, .. }
                    | OperationKind::SaturatingIntegerSubtract { left, right }
                    | OperationKind::WrappingIntegerSubtract { left, right }
                    | OperationKind::ExactIntegerMultiply { left, right, .. }
                    | OperationKind::SaturatingIntegerMultiply { left, right }
                    | OperationKind::WrappingIntegerMultiply { left, right }
                    | OperationKind::ExactIntegerDivide { left, right, .. }
                    | OperationKind::SaturatingIntegerDivide { left, right, .. }
                    | OperationKind::WrappingIntegerDivide { left, right, .. }
                    | OperationKind::ExactIntegerRemainder { left, right, .. }
                    | OperationKind::SaturatingIntegerRemainder { left, right, .. }
                    | OperationKind::WrappingIntegerRemainder { left, right, .. }
                    | OperationKind::IntegerBitwiseAnd { left, right }
                    | OperationKind::IntegerBitwiseOr { left, right }
                    | OperationKind::IntegerBitwiseXor { left, right } => {
                        let binary_operator = match operation.kind {
                            OperationKind::ExactIntegerAdd { .. } => RankBinaryOp::ExactAdd,
                            OperationKind::SaturatingIntegerAdd { .. } => {
                                RankBinaryOp::SaturatingAdd
                            }
                            OperationKind::WrappingIntegerAdd { .. } => RankBinaryOp::WrappingAdd,
                            OperationKind::ExactIntegerSubtract { .. } => {
                                RankBinaryOp::ExactSubtract
                            }
                            OperationKind::SaturatingIntegerSubtract { .. } => {
                                RankBinaryOp::SaturatingSubtract
                            }
                            OperationKind::WrappingIntegerSubtract { .. } => {
                                RankBinaryOp::WrappingSubtract
                            }
                            OperationKind::ExactIntegerMultiply { .. } => {
                                RankBinaryOp::ExactMultiply
                            }
                            OperationKind::SaturatingIntegerMultiply { .. } => {
                                RankBinaryOp::SaturatingMultiply
                            }
                            OperationKind::WrappingIntegerMultiply { .. } => {
                                RankBinaryOp::WrappingMultiply
                            }
                            OperationKind::ExactIntegerDivide { .. } => RankBinaryOp::ExactDivide,
                            OperationKind::SaturatingIntegerDivide { .. } => {
                                RankBinaryOp::SaturatingDivide
                            }
                            OperationKind::WrappingIntegerDivide { .. } => {
                                RankBinaryOp::WrappingDivide
                            }
                            OperationKind::ExactIntegerRemainder { .. } => {
                                RankBinaryOp::ExactRemainder
                            }
                            OperationKind::SaturatingIntegerRemainder { .. } => {
                                RankBinaryOp::SaturatingRemainder
                            }
                            OperationKind::WrappingIntegerRemainder { .. } => {
                                RankBinaryOp::WrappingRemainder
                            }
                            OperationKind::IntegerBitwiseAnd { .. } => RankBinaryOp::BitwiseAnd,
                            OperationKind::IntegerBitwiseOr { .. } => RankBinaryOp::BitwiseOr,
                            OperationKind::IntegerBitwiseXor { .. } => RankBinaryOp::BitwiseXor,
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
                            | OperationKind::Call { .. }
                            | OperationKind::CallUnit { .. }
                            | OperationKind::CallStructuralScalar { .. }
                            | OperationKind::CallStructural { .. }
                            | OperationKind::CallStructuralWithScalarArguments { .. }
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
                            | OperationKind::WrappingIntegerShiftLeft { .. }
                            | OperationKind::WrappingIntegerShiftRight { .. }
                            | OperationKind::ExactIntegerShiftLeft { .. }
                            | OperationKind::ExactIntegerShiftRight { .. }
                            | OperationKind::TrappingInteger { .. }
                            | OperationKind::AtomicAccess { .. }
                            | OperationKind::ScalarSelect { .. }
                            | OperationKind::ScalarClassify { .. }
                            | OperationKind::ScalarDeclassify { .. }
                            | OperationKind::ReclassifyStorage { .. }
                            | OperationKind::AtomicFence { .. } => unreachable!(),
                        };
                        let left = self.value(
                            *left,
                            substitution,
                            ProgramPoint::AfterOperation(producer),
                            budget,
                        )?;
                        let right = self.value(
                            *right,
                            substitution,
                            ProgramPoint::AfterOperation(producer),
                            budget,
                        )?;
                        Ok(self.ranks.push(RankValue::Binary {
                            op: binary_operator,
                            left,
                            right,
                        }))
                    }
                    OperationKind::ExactIntegerShiftLeft {
                        value: left,
                        count: right,
                        ..
                    }
                    | OperationKind::WrappingIntegerShiftLeft {
                        value: left,
                        count: right,
                    }
                    | OperationKind::ExactIntegerShiftRight {
                        value: left,
                        count: right,
                        ..
                    }
                    | OperationKind::WrappingIntegerShiftRight {
                        value: left,
                        count: right,
                    } => {
                        let binary_operator = match operation.kind {
                            OperationKind::ExactIntegerShiftLeft { .. } => {
                                RankBinaryOp::ExactShiftLeft
                            }
                            OperationKind::WrappingIntegerShiftLeft { .. } => {
                                RankBinaryOp::WrappingShiftLeft
                            }
                            OperationKind::ExactIntegerShiftRight { .. } => {
                                RankBinaryOp::ExactShiftRight
                            }
                            OperationKind::WrappingIntegerShiftRight { .. } => {
                                RankBinaryOp::WrappingShiftRight
                            }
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
                            | OperationKind::Call { .. }
                            | OperationKind::CallUnit { .. }
                            | OperationKind::CallStructuralScalar { .. }
                            | OperationKind::CallStructural { .. }
                            | OperationKind::CallStructuralWithScalarArguments { .. }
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
                            | OperationKind::AtomicFence { .. } => unreachable!(),
                        };
                        let left = self.value(
                            *left,
                            substitution,
                            ProgramPoint::AfterOperation(producer),
                            budget,
                        )?;
                        let right = self.value(
                            *right,
                            substitution,
                            ProgramPoint::AfterOperation(producer),
                            budget,
                        )?;
                        Ok(self.ranks.push(RankValue::Binary {
                            op: binary_operator,
                            left,
                            right,
                        }))
                    }
                    OperationKind::TrappingInteger {
                        operation: trapping,
                    } => {
                        use terminal_psi::TrappingIntegerOperation as Trapping;
                        match *trapping {
                            Trapping::Convert { operand } => {
                                let Some(ScalarType::Integer(to)) =
                                    self.tables.values.get(value).map(|row| row.scalar_type)
                                else {
                                    return Err(foreign(
                                        self.machine.id,
                                        "rank trapping cast result has no integer carrier",
                                    ));
                                };
                                let operand = self.value(
                                    operand,
                                    substitution,
                                    ProgramPoint::AfterOperation(producer),
                                    budget,
                                )?;
                                Ok(self.ranks.push(RankValue::TrappingConvert { to, operand }))
                            }
                            Trapping::Add { left, right }
                            | Trapping::Subtract { left, right }
                            | Trapping::Multiply { left, right }
                            | Trapping::Divide { left, right }
                            | Trapping::Remainder { left, right } => {
                                let binary_operator = match *trapping {
                                    Trapping::Add { .. } => RankBinaryOp::TrappingAdd,
                                    Trapping::Subtract { .. } => RankBinaryOp::TrappingSubtract,
                                    Trapping::Multiply { .. } => RankBinaryOp::TrappingMultiply,
                                    Trapping::Divide { .. } => RankBinaryOp::TrappingDivide,
                                    Trapping::Remainder { .. } => RankBinaryOp::TrappingRemainder,
                                    Trapping::ShiftLeft { .. }
                                    | Trapping::ShiftRight { .. }
                                    | Trapping::Convert { .. } => unreachable!(),
                                };
                                let left = self.value(
                                    left,
                                    substitution,
                                    ProgramPoint::AfterOperation(producer),
                                    budget,
                                )?;
                                let right = self.value(
                                    right,
                                    substitution,
                                    ProgramPoint::AfterOperation(producer),
                                    budget,
                                )?;
                                Ok(self.ranks.push(RankValue::Binary {
                                    op: binary_operator,
                                    left,
                                    right,
                                }))
                            }
                            Trapping::ShiftLeft {
                                value: left,
                                count: right,
                            }
                            | Trapping::ShiftRight {
                                value: left,
                                count: right,
                            } => {
                                let binary_operator = match *trapping {
                                    Trapping::ShiftLeft { .. } => RankBinaryOp::TrappingShiftLeft,
                                    Trapping::ShiftRight { .. } => RankBinaryOp::TrappingShiftRight,
                                    Trapping::Add { .. }
                                    | Trapping::Subtract { .. }
                                    | Trapping::Multiply { .. }
                                    | Trapping::Divide { .. }
                                    | Trapping::Remainder { .. }
                                    | Trapping::Convert { .. } => unreachable!(),
                                };
                                let left = self.value(
                                    left,
                                    substitution,
                                    ProgramPoint::AfterOperation(producer),
                                    budget,
                                )?;
                                let right = self.value(
                                    right,
                                    substitution,
                                    ProgramPoint::AfterOperation(producer),
                                    budget,
                                )?;
                                Ok(self.ranks.push(RankValue::Binary {
                                    op: binary_operator,
                                    left,
                                    right,
                                }))
                            }
                        }
                    }
                    OperationKind::IntegerBitwiseNot { operand } => {
                        let operand = self.value(
                            *operand,
                            substitution,
                            ProgramPoint::AfterOperation(producer),
                            budget,
                        )?;
                        Ok(self.ranks.push(RankValue::BitwiseNot(operand)))
                    }
                    OperationKind::ScalarRepresentationView { operand, .. } => {
                        let Some(ScalarType::Integer(to)) =
                            self.tables.values.get(value).map(|row| row.scalar_type)
                        else {
                            return Err(foreign(
                                self.machine.id,
                                "rank scalar view result has no integer carrier",
                            ));
                        };
                        let operand = self.value(
                            *operand,
                            substitution,
                            ProgramPoint::AfterOperation(producer),
                            budget,
                        )?;
                        Ok(self.ranks.push(RankValue::View { to, operand }))
                    }
                    OperationKind::ByteSequenceLength { source }
                    | OperationKind::ElementViewLength { source } => {
                        let (source, interval) = self.normalize_storage_observation(
                            source.clone(),
                            before,
                            substitution,
                            used,
                            ObservedStorageKind::Extent,
                        )?;
                        Ok(self.ranks.push(RankValue::Length {
                            place: source.place,
                            path: source.path.into_vec(),
                            source_value: substitution.is_none().then_some(value),
                            interval,
                        }))
                    }
                    OperationKind::StructuralByteSequenceFieldLength {
                        source,
                        path,
                        field,
                    } => {
                        let root_type = self.root_type(*source)?;
                        let declaration = terminal_semantics::projected_field_declaration(
                            self.declarations.iter(),
                            root_type,
                            path,
                            *field,
                        )
                        .ok_or_else(|| {
                            foreign(self.machine.id, "field length rank names no declared field")
                        })?;
                        let mut full_path = path.clone();
                        full_path.push(terminal_psi::StructuralPathSegment::Field(
                            declaration.identity,
                        ));
                        let observed = StructuralArgument {
                            place: *source,
                            path: full_path.into(),
                            access: terminal_psi::StructuralAccess::SharedBorrow,
                        };
                        let (mut resolved, interval) = self.normalize_storage_observation(
                            observed,
                            before,
                            substitution,
                            used,
                            ObservedStorageKind::Extent,
                        )?;
                        if resolved.path.pop().is_none() {
                            return Err(foreign(
                                self.machine.id,
                                "field length rank lost its final field segment",
                            ));
                        }
                        Ok(self.ranks.push(RankValue::FieldLength {
                            place: resolved.place,
                            path: resolved.path.into_vec(),
                            field: *field,
                            source_value: substitution.is_none().then_some(value),
                            interval,
                        }))
                    }
                    OperationKind::PrimitiveScalarRead { source, path } => {
                        let observed = StructuralArgument {
                            place: *source,
                            path: path.clone().into(),
                            access: terminal_psi::StructuralAccess::SharedBorrow,
                        };
                        let (resolved, interval) = self.normalize_storage_observation(
                            observed,
                            before,
                            substitution,
                            used,
                            ObservedStorageKind::ScalarField,
                        )?;
                        let mut segments = Vec::with_capacity(resolved.path.len());
                        let mut indices = Vec::new();
                        for segment in resolved.path {
                            match segment {
                                terminal_psi::StructuralPathSegment::RuntimeIndex {
                                    index, ..
                                } => {
                                    indices.push(self.value(
                                        index,
                                        substitution,
                                        ProgramPoint::AfterOperation(producer),
                                        budget,
                                    )?);
                                    segments.push(terminal_psi::StructuralPathSegment::AllElements);
                                }
                                other @ terminal_psi::StructuralPathSegment::AllElements | other @ terminal_psi::StructuralPathSegment::Case(_) | other @ terminal_psi::StructuralPathSegment::Field(_) | other @ terminal_psi::StructuralPathSegment::FixedIndex(_) | other @ terminal_psi::StructuralPathSegment::FixedRange { .. } | other @ terminal_psi::StructuralPathSegment::RepresentationView { .. } | other @ terminal_psi::StructuralPathSegment::Referent => segments.push(other),
                            }
                        }
                        Ok(self.ranks.push(RankValue::ScalarField {
                            place: resolved.place,
                            segments,
                            indices,
                            source_value: substitution.is_none().then_some(value),
                            interval,
                        }))
                    }
                    OperationKind::IntegerWiden { operand }
                    | OperationKind::IntegerExactCast { operand, .. } => {
                        let Some(ScalarType::Integer(to)) =
                            self.tables.values.get(value).map(|row| row.scalar_type)
                        else {
                            return Err(foreign(
                                self.machine.id,
                                "rank cast result has no integer carrier",
                            ));
                        };
                        let operand = self.value(
                            *operand,
                            substitution,
                            ProgramPoint::AfterOperation(producer),
                            budget,
                        )?;
                        Ok(self.ranks.push(RankValue::Cast { to, operand }))
                    }
                    OperationKind::Call {
                        callee,
                        arguments,
                        erased_arguments,
                        erased_proof_arguments,
                        crash_continuations,
                        ..
                    } if erased_arguments.is_empty()
                        && erased_proof_arguments.is_empty()
                        && crash_continuations.is_empty() =>
                    {
                        self.pure_callees.push(*callee);
                        let normalized = arguments
                            .iter()
                            .map(|argument| {
                                self.value(
                                    *argument,
                                    substitution,
                                    ProgramPoint::AfterOperation(producer),
                                    budget,
                                )
                            })
                            .collect::<Checked<Vec<_>>>()?;
                        Ok(self.ranks.push(RankValue::Call {
                            callee: *callee,
                            arguments: normalized,
                        }))
                    }
                    _ if substitution.is_none() => Ok(self.ranks.push(RankValue::Scalar(value))),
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
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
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
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::BoundaryCall { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanNot { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::ScalarSelect { .. }
                    | OperationKind::ScalarClassify { .. }
                    | OperationKind::ScalarDeclassify { .. }
                    | OperationKind::ReclassifyStorage { .. }
                    | OperationKind::AtomicFence { .. } => Err(refusal(
                        RefusalReason::ForeignIdentity,
                        self.machine.id,
                        Construct::Operation(producer),
                        "ranking observation names an operation outside pure integer ranking expressions",
                    )),
                }
            }
            ValueOrigin::MachineResult
            | ValueOrigin::StorageContent { .. }
            | ValueOrigin::StorageCase { .. } => Err(foreign(
                self.machine.id,
                "ranking uses a non-executable value",
            )),
        }
    }

    fn root_type(
        &self,
        root: semantic_vocabulary::PlaceId,
    ) -> Checked<semantic_vocabulary::StructuralTypeId> {
        use semantic_vocabulary::StructuralPlaceKind;
        let place = self
            .machine
            .structural_places
            .get(usize::try_from(root.get() - 1).unwrap_or(usize::MAX))
            .filter(|place| place.id == root)
            .ok_or_else(|| foreign(self.machine.id, "rank descriptor has no root"))?;
        match place.kind {
            StructuralPlaceKind::OperationResult {
                structural_type, ..
            }
            | StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            }
            | StructuralPlaceKind::TrivialAffineLocal {
                structural_type, ..
            } => Ok(structural_type),
            StructuralPlaceKind::Parameter { position } => self
                .machine
                .structural_parameters
                .iter()
                .find(|parameter| parameter.position == position && parameter.place == root)
                .map(|parameter| parameter.structural_type)
                .ok_or_else(|| foreign(self.machine.id, "rank formal place has no declaration")),
            StructuralPlaceKind::Result => match &self.machine.result {
                terminal_psi::TerminalMachineResult::Structural(result) if result.place == root => {
                    Ok(result.structural_type)
                }
                terminal_psi::TerminalMachineResult::Unit
                | terminal_psi::TerminalMachineResult::Scalar(_)
                | terminal_psi::TerminalMachineResult::Structural(_) => Err(foreign(
                    self.machine.id,
                    "rank result place on a machine with none",
                )),
            },
            StructuralPlaceKind::BlockParameter { block, position } => self
                .machine
                .blocks
                .get(usize::try_from(block.get() - 1).unwrap_or(usize::MAX))
                .filter(|row| row.id == block)
                .and_then(|row| {
                    row.structural_parameters
                        .get(usize::try_from(position).unwrap_or(usize::MAX))
                })
                .filter(|parameter| parameter.position == position && parameter.place == root)
                .map(|parameter| parameter.structural_type)
                .ok_or_else(|| {
                    foreign(
                        self.machine.id,
                        "rank block formal place has no declaration",
                    )
                }),
            StructuralPlaceKind::ProviderAttachment { .. } => Err(foreign(
                self.machine.id,
                "rank descriptor root kind is unsupported",
            )),
        }
    }

    fn normalize_storage_observation(
        &mut self,
        mut source: StructuralArgument,
        before: (BlockId, usize),
        substitution: Option<(BlockId, EdgeId, &[ValueId])>,
        used: ProgramPoint,
        kind: ObservedStorageKind,
    ) -> Checked<(StructuralArgument, Option<DescriptorInterval>)> {
        if let Some((target, edge, _)) = substitution {
            if before.0 != target {
                return Err(foreign(
                    self.machine.id,
                    "target rank storage changes before its observation",
                ));
            }
            let interval = DescriptorInterval {
                source: source.clone(),
                block: target,
                from: 0,
                until: before.1 - 1,
                kind,
                refusal: "target rank storage changes before its observation",
            };
            if let semantic_vocabulary::StructuralPlaceKind::BlockParameter { block, position } =
                self.machine
                    .structural_places
                    .get(usize::try_from(source.place.get() - 1).unwrap_or(usize::MAX))
                    .filter(|place| place.id == source.place)
                    .ok_or_else(|| foreign(self.machine.id, "rank descriptor has no root"))?
                    .kind
                && block == target
            {
                let actual = edge_actuals(self.machine.id, self.arguments, edge)?
                    .1
                    .get(position as usize)
                    .ok_or_else(|| {
                        foreign(
                            self.machine.id,
                            "rank substitution lost its structural actual",
                        )
                    })?;
                source.path = actual.path.iter().cloned().chain(source.path).collect();
                source.place = actual.place;
            }
            Ok((source, Some(interval)))
        } else {
            let (block, last) = self.graph.locate(used)?;
            let end = self
                .machine
                .blocks
                .get(usize::try_from(block.get() - 1).unwrap_or(usize::MAX))
                .filter(|row| row.id == block)
                .ok_or_else(|| foreign(self.machine.id, "rank edge has no block"))?
                .operations
                .len()
                .min(last);
            let interval = (before.0 == block).then(|| DescriptorInterval {
                source: source.clone(),
                block,
                from: before.1,
                until: end,
                kind,
                refusal: "successor storage changed after its rank observation",
            });
            Ok((source, interval))
        }
    }
}

#[cfg(test)]
mod refusal_tests {
    use super::*;
    use crate::RouteVerdict;
    use semantic_vocabulary::IntegerSign;

    fn lower_entry(source: &str) -> terminal_check_tables::program::Elaboration {
        crate::test_pipeline::lower_entry_with_core(source)
    }

    #[test]
    fn unranked_cycle_with_termination_promise_rejects_as_violation() {
        let source = r#"
machine entry(n: u64) -> u64 terminates? {
    transition n == 0u64 {
        true -> 0u64,
        false -> entry(n - 1u64)
    }
}
"#;
        // Positive twin: `terminates?` allows an unranked cycle.
        let allowed = lower_entry(source);
        assert!(
            matches!(
                crate::judge(Ok(allowed.clone())).unwrap(),
                RouteVerdict::Accepted(_)
            ),
            "terminates? unranked cycle must accept"
        );

        // Negative twin: promising `Terminates` over an unranked cycle is a rule violation.
        let mut promised = allowed;
        promised.module.machines[0].contract.termination =
            semantic_vocabulary::Termination::Terminates;
        let verdict = crate::judge(Ok(promised)).unwrap();
        let RouteVerdict::Rejected { violations, .. } = verdict else {
            panic!("expected rule violation rejection, got {verdict:?}");
        };
        assert_eq!(violations.len(), 1, "{violations:?}");
        assert!(
            violations[0]
                .statement
                .contains("contract termination promise over an unranked cycle"),
            "{violations:?}"
        );
    }

    #[test]
    fn non_finite_carrier_and_non_ranking_operation_refuse_as_foreign_identity() {
        let source = r#"
machine entry(k: u64) -> u64 requires k <= 100u64 terminates by k + 1u64 {
    transition k == 0u64 {
        true -> 0u64,
        false -> entry(k - 1u64)
    }
}
"#;
        // Positive twin: valid computed integer rank accepts.
        let valid = lower_entry(source);
        let verdict = crate::judge(Ok(valid.clone())).unwrap();
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "valid computed integer rank must accept: {verdict:?}"
        );

        // Tampered non-finite carrier in TerminalNaturalCycle is a Stage 05 -> 06 IR defect.
        let mut unbounded = valid.clone();
        let Some(TerminalRankedScc::Natural(cycles)) = &mut unbounded.module.machines[0].ranked_scc
        else {
            panic!("expected natural ranking cycle");
        };
        let mut rebuilt = arena::Arena::default();
        rebuilt.insert_many(cycles[0].observations.iter().map(|(_, observation)| {
            TerminalIntegerRankValue {
                integer_type: IntegerType::unbounded(IntegerSign::Unsigned),
                value: observation.value,
            }
        }));
        cycles[0].observations = rebuilt;
        let err = crate::discharge(&mut unbounded, &mut crate::ProofSearchActivity::default())
            .expect_err("unbounded rank carrier must refuse as IR defect");
        assert_eq!(err.reason, RefusalReason::ForeignIdentity, "{err:?}");
        assert_eq!(
            err.detail.as_ref(),
            "ranking requires finite integer carriers"
        );

        // Tampered non-ranking operation producing a target rank observation is a Stage 05 -> 06 IR defect.
        let mut impure = valid;
        let machine = &mut impure.module.machines[0];
        let Some(TerminalRankedScc::Natural(cycles)) = &machine.ranked_scc else {
            panic!("expected natural ranking cycle");
        };
        let target_rank = cycles[0]
            .ranks
            .iter()
            .find_map(|rank| {
                cycles[0]
                    .rank_values(rank.values)
                    .and_then(|vals| vals.first().copied())
                    .filter(|obs| {
                        matches!(
                            impure
                                .tables
                                .machines
                                .get(machine.id)
                                .unwrap()
                                .values
                                .get(obs.value)
                                .map(|row| row.origin),
                            Some(ValueOrigin::Operation(_))
                        )
                    })
            })
            .expect("computed rank observation must come from an operation");
        let ValueOrigin::Operation(producer) = impure
            .tables
            .machines
            .get(machine.id)
            .unwrap()
            .values
            .get(target_rank.value)
            .unwrap()
            .origin
        else {
            unreachable!()
        };
        for block in &mut machine.blocks {
            for operation in &mut block.operations {
                if operation.id == producer {
                    operation.kind = OperationKind::PortWrite {
                        service: semantic_vocabulary::ServiceId::new(1).unwrap(),
                        port: 0,
                        value: 0,
                    };
                }
            }
        }
        let err = form(
            &impure.module.machines[0],
            impure
                .tables
                .machines
                .get(impure.module.machines[0].id)
                .unwrap(),
            &Graph::new(
                impure.module.machines[0].id,
                &impure.module.machines[0],
                impure
                    .tables
                    .machines
                    .get(impure.module.machines[0].id)
                    .unwrap(),
            )
            .unwrap(),
            &impure.module.types.structural_types,
        )
        .err()
        .expect("impure operation in target rank observation must refuse");
        assert_eq!(err.reason, RefusalReason::ForeignIdentity, "{err:?}");
        assert!(
            err.detail
                .contains("outside pure integer ranking expressions"),
            "{err:?}"
        );
    }

    #[test]
    fn trapping_integer_rank_observation_normalizes_and_judges() {
        // Positive twin: `Normalize::value` handles `TrappingInteger` arithmetic in a
        // computed rank expression (preserving policy identity).
        let source = r#"
machine entry(k: u64) -> u64 requires k <= 100u64 terminates by k + 1u64 {
    transition k == 0u64 {
        true -> 0u64,
        false -> entry(k - 1u64)
    }
}
"#;
        let mut form_data = lower_entry(source);
        let machine = &mut form_data.module.machines[0];
        let mut converted = 0usize;
        for block in &mut machine.blocks {
            for operation in &mut block.operations {
                if let OperationKind::ExactIntegerAdd { left, right, .. } = operation.kind {
                    operation.kind = OperationKind::TrappingInteger {
                        operation: terminal_psi::TrappingIntegerOperation::Add { left, right },
                    };
                    converted += 1;
                }
            }
        }
        assert!(converted >= 2, "expected rank and successor add operations");
        let tables = form_data
            .tables
            .machines
            .get(machine.id)
            .expect("machine tables");
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        assert!(
            form(
                machine,
                tables,
                &graph,
                &form_data.module.types.structural_types
            )
            .is_ok(),
            "matching TrappingInteger target and successor rank computations must admit"
        );

        // Negative twin: changing only the successor's arithmetic policy from Trapping
        // to Wrapping changes the normalized witness and is refused as ForeignIdentity.
        let mut mismatched = form_data;
        let machine = &mut mismatched.module.machines[0];
        let Some(operation) = machine
            .blocks
            .iter_mut()
            .flat_map(|operation_block| &mut operation_block.operations)
            .rev()
            .find(|operation| matches!(operation.kind, OperationKind::TrappingInteger { .. }))
        else {
            panic!("expected trapping add operation");
        };
        let OperationKind::TrappingInteger {
            operation: terminal_psi::TrappingIntegerOperation::Add { left, right },
        } = operation.kind
        else {
            unreachable!()
        };
        operation.kind = OperationKind::WrappingIntegerAdd { left, right };
        let tables = mismatched
            .tables
            .machines
            .get(machine.id)
            .expect("machine tables");
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let err = form(
            machine,
            tables,
            &graph,
            &mismatched.module.types.structural_types,
        )
        .err()
        .expect("mismatched rank arithmetic policy must be refused");
        assert_eq!(err.reason, RefusalReason::ForeignIdentity, "{err:?}");
        assert!(err.detail.contains("successor rank"), "{err:?}");
    }

    #[test]
    fn scalar_field_read_across_branch_and_mutation_in_successor_rank_argument_accepts() {
        let source = r#"
data State {
    step: u64;
    acc: u64;
}

machine entry(s: @mutable State, n: u64) -> u64 {
    transition { _ -> pump(s, 0u64, n) }

    machine pump(s: @mutable State, pos: u64, limit: u64) -> u64
        terminates by (pos, limit) -> |nat|::Nat::BoundedDistance
    {
        transition pos < limit {
            true -> hit(s, pos, limit),
            false -> pos
        }
    }

    machine hit(s: @mutable State, pos: u64, limit: u64) -> u64
        requires pos < limit
        terminates by (pos, limit) -> |nat|::Nat::BoundedDistance
    {
        let step: u64 = s.step;
        s.acc = pos;
        transition step > 0u64 && step <= limit - pos {
            true -> pump(s, pos + step, limit),
            false -> pos
        }
    }
}
"#;
        let lowered = lower_entry(source);
        let verdict = crate::judge(Ok(lowered)).unwrap();
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "scalar field read used in successor rank argument must accept: {verdict:?}"
        );
    }
}
