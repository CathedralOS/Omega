// Support submodule for `runtime_spill::recovery`: certifies interference-clique
// register shortages independently of placement and scores alternative recovery
// routes (never reusing a certificate to admit a rewritten program).
use super::*;
use crate::allocation::RegisterHomeError;
use crate::allocation::home_assignment::compute::ipra;
use register_homes::FunctionAllocationLegality;
use selected_instruction_analyses::RecoverySearch;
use selected_instructions::{FunctionLiveRanges, SelectedFunction};
use std::cmp::Reverse;

pub(super) const MAX_STEPS: usize = 8;
const MAX_PEERS: usize = 64; // Matches the 64-bit `u64` adjacency bitmask width used by `clique` and `cover_shortages`.
const MAX_REGISTERS: usize = 2048;
const MAX_EDGES: usize = 32768;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Compare(RecoverySearch),
    #[cfg(test)]
    Predict,
}

impl Mode {
    pub(super) fn selected(search: RecoverySearch) -> Option<Self> {
        search
            .has_frontier_search()
            .then_some(Self::Compare(search))
    }
}

type Register = VirtualRegisterId;
type Trial = (
    Result<SingleFunctionRecovered, RuntimeSpillAllocationError>,
    bool,
);

struct Certificate {
    obstruction: Vec<Register>, // `deficit` eligible clique members ordered by seed/degree priority.
    rematerialize: Vec<Register>, // Same deficit budget, prioritizing cheap-to-rematerialize frame values first.
    simultaneous: Vec<Register>, // Joint hitting set covering multiple overlapping short cliques, if enabled.
}

pub(super) fn failed(error: &RegisterHomeError) -> Option<Register> {
    match error {
        RegisterHomeError::NoCompatibleHome {
            function: 0,
            register,
        } => Some(VirtualRegisterId(*register)),
        RegisterHomeError::RootMismatch
        | RegisterHomeError::FunctionMismatch { .. }
        | RegisterHomeError::VirtualRegisterMismatch { .. }
        | RegisterHomeError::UnresolvedEntryTransitions { .. }
        | RegisterHomeError::NoLivePoints { .. }
        | RegisterHomeError::IntervalOverflow { .. }
        | RegisterHomeError::NoCommonCandidate { .. }
        | RegisterHomeError::UnknownOrIncompatibleView { .. }
        | RegisterHomeError::NoCompatibleHome { .. }
        | RegisterHomeError::UnsupportedTiedTopology { .. }
        | RegisterHomeError::UnsupportedEdgeTransfer { .. }
        | RegisterHomeError::TiedRegistersInterfere { .. }
        | RegisterHomeError::NoCommonTiedComponent { .. } => None,
    }
}

// Limit the search roots only. Never discard the backlog used by recovery.
fn seeds_for_search(
    first: &RegisterHomeError,
    pending: &[RegisterHomeError],
) -> Option<Vec<Register>> {
    std::iter::once(first)
        .chain(pending.iter().rev())
        .take(MAX_STEPS)
        .map(failed)
        .collect()
}

/// A shared slot can introduce fresh reload conflicts as fast as we
/// retire victims. Bound that search in whole spill rounds. A long run
/// of splits or rematerializations alone does not spend this budget.
#[derive(Default)]
pub(super) struct SharedSpillProgress {
    previous: Vec<RegisterHomeError>,
    recorded_steps: usize,
    stalled_rounds: usize,
}

impl SharedSpillProgress {
    // Allow a small neighborhood to drain before trying the next scope.
    // This limits speculation only. The caller retries without pruning
    // if the other scopes cannot produce a fully checked allocation.
    const MAX_STALLED_ROUNDS: usize = 8;

    pub(super) fn should_retry(
        &mut self,
        failure: &RegisterHomeError,
        pending: &[RegisterHomeError],
        recorded: &[PostAllocationSelectedTransformation],
        exhausted: impl FnOnce() -> bool,
    ) -> bool {
        let previous = self.previous.split_last();
        let same_front = previous
            .is_some_and(|(first, backlog)| first == failure && pending.len() >= backlog.len());
        if !same_front {
            self.stalled_rounds = 0;
        } else if recorded[self.recorded_steps..]
            .contains(&PostAllocationSelectedTransformation::RuntimeSpill)
        {
            self.stalled_rounds += 1;
        }
        // Rewrites never revisit a retired value, so a clique of them that
        // outnumbers its registers is final the first time it appears.
        if self.stalled_rounds >= Self::MAX_STALLED_ROUNDS || exhausted() {
            return true;
        }
        self.recorded_steps = recorded.len();
        self.previous.clear();
        self.previous.extend_from_slice(pending);
        self.previous.push(failure.clone());
        false
    }
}

/// A failed home can have thousands of spillable neighbors while a smaller
/// clique has already exhausted its spill candidates. Look only at
/// singleton domains in the adjacency rows. Missing rows, wide
/// masks and tied values simply leave the ordinary search running.
pub(super) fn exhausted_pressure(
    first: &RegisterHomeError,
    pending: &[RegisterHomeError],
    roster: &FunctionRoster,
    index: &BatchFunctionIndex,
    ranges: &FunctionLiveRanges,
    legality: &FunctionAllocationLegality,
) -> bool {
    use crate::allocation::home_assignment::compute::{conflicts, domain};

    // Limit work on high-degree nodes. Any clique found in this prefix
    // also exists in the full graph.
    const MAX_NEIGHBORS: usize = 512;
    let retired_views = |register: Register| {
        if roster.active_position(register).is_some()
            || index.components.has_multiple_members(register)
        {
            return None;
        }
        let rows = &legality.virtual_registers;
        let row = rows
            .get(register.0 as usize)
            .filter(|row| row.virtual_register == register)
            .or_else(|| {
                let position = rows
                    .binary_search_by_key(&register, |row| row.virtual_register)
                    .ok()?;
                rows.get(position)
            })?;
        domain::inline_common_views(legality, row)
    };
    for seed in std::iter::once(first)
        .chain(pending.iter().rev())
        .take(MAX_PEERS)
        .filter_map(failed)
    {
        let Some(palette) = retired_views(seed) else {
            continue;
        };
        let capacity = palette.count_ones() as usize;
        if capacity >= MAX_PEERS {
            continue;
        }
        let mut members = vec![seed];
        for &neighbor in index.register_neighbors(seed).iter().take(MAX_NEIGHBORS) {
            if let Some(views) = retired_views(neighbor)
                && views & palette == views
                && members.iter().all(|&member| {
                    conflicts::registers_interfere(member, neighbor, &ranges.interference)
                })
            {
                members.push(neighbor);
                if members.len() > capacity {
                    return true;
                }
            }
        }
    }
    false
}

/// Start with the failed values. A greedy extension can miss a witness but
/// every returned set has an ordinary interference edge for every pair.
fn clique(adjacency: &[u64], seeds: &[usize], capacity: usize) -> Option<Vec<usize>> {
    if capacity == 0 || adjacency.len() > MAX_PEERS || seeds.is_empty() {
        return None;
    }
    let mut chosen = 0u64;
    let mut members = Vec::new();
    for &seed in seeds {
        if adjacency.get(seed)? & chosen != chosen || chosen & (1 << seed) != 0 {
            return None;
        }
        chosen |= 1 << seed;
        members.push(seed);
    }
    let mut order: Vec<_> = (0..adjacency.len()).collect();
    order.sort_unstable_by_key(|&index| (Reverse(adjacency[index].count_ones()), index));
    for index in order {
        if chosen & (1 << index) == 0 && adjacency[index] & chosen == chosen {
            chosen |= 1 << index;
            members.push(index);
        }
    }
    (members.len() > capacity).then_some(members)
}

/// Pending failures can come from different cliques. A conflicting seed
/// must not hide a valid witness rooted at another failure.
fn witness(adjacency: &[u64], seeds: &[usize], capacity: usize) -> Option<Vec<usize>> {
    if let Some(members) = clique(adjacency, seeds, capacity) {
        return Some(members);
    }
    let mut best = seeds
        .iter()
        .filter_map(|&seed| clique(adjacency, &[seed], capacity))
        .max_by_key(|members| {
            (
                members.len(),
                members.iter().filter(|index| seeds.contains(index)).count(),
            )
        })?;
    best.sort_by_key(|member| {
        seeds
            .iter()
            .position(|seed| seed == member)
            .unwrap_or(seeds.len())
    });
    Some(best)
}

/// Each witness is a clique over the same palette. Satisfy every deficit
/// together, preferring a register that covers more still-short cliques.
/// This ranks candidates only. Allocation must still establish legal homes.
fn cover_shortages(
    adjacency: &[u64],
    seeds: &[usize],
    capacity: usize,
    eligible: u64,
) -> Option<Vec<usize>> {
    if seeds.len() > MAX_STEPS || adjacency.len() > MAX_PEERS {
        return None;
    }
    let mut shortages = Vec::new();
    for &seed in seeds {
        let Some(mut members) = clique(adjacency, &[seed], capacity) else {
            continue;
        };
        // Two overlapping subcliques may admit a short joint plan even
        // when a complete clique exceeds the trial budget.
        if members.len().saturating_sub(capacity) > MAX_STEPS {
            members.truncate(capacity.saturating_add(MAX_STEPS / 2));
        }
        let mask = members
            .iter()
            .fold(0u64, |mask, &member| mask | (1 << member));
        let deficit = members.len().checked_sub(capacity)?;
        if ((mask & eligible).count_ones() as usize) < deficit {
            return None;
        }
        if !shortages.contains(&(mask, deficit)) {
            shortages.push((mask, deficit));
        }
    }
    if shortages.len() < 2 {
        return None;
    }
    let mut selected = 0u64;
    let mut plan = Vec::new();
    while shortages.iter().any(|&(_, deficit)| deficit > 0) {
        if plan.len() >= MAX_STEPS {
            return None;
        }
        let (coverage, Reverse(member)) = (0..adjacency.len())
            .filter(|&index| eligible & !selected & (1 << index) != 0)
            .map(|index| {
                let coverage = shortages
                    .iter()
                    .filter(|&&(mask, deficit)| deficit > 0 && mask & (1 << index) != 0)
                    .count();
                (coverage, Reverse(index))
            })
            .max()?;
        if coverage == 0 {
            return None;
        }
        selected |= 1 << member;
        plan.push(member);
        for (mask, deficit) in &mut shortages {
            if *mask & (1 << member) != 0 {
                *deficit = deficit.saturating_sub(1);
            }
        }
    }
    Some(plan)
}

fn certify(
    mode: Mode,
    function: &SelectedFunction,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    failures: &[Register],
    architecture: target::Architecture,
) -> Option<Certificate> {
    if !ranges.consecutive_tuples.is_empty()
        || legality.virtual_registers.len() > MAX_REGISTERS
        || ranges.interference.len() > MAX_EDGES
        || failures.len() > MAX_STEPS
    {
        return None;
    }
    let mut domains = Vec::new();
    for row in &legality.virtual_registers {
        let row_spans = legality.spans(row);
        let Some(first) = row_spans.first() else {
            continue;
        };
        let first_cands = legality.span_candidates(first);
        if first_cands.len() > MAX_PEERS || !row.entry_transitions.is_empty() {
            worker_budget::record_event(
                function.machine.get(),
                format_args!("recovery complex_domain"),
            );
            return None;
        }
        let mut views: Vec<_> = first_cands
            .iter()
            .filter(|view| {
                row_spans.iter().all(|span| {
                    span.candidates_id == first.candidates_id
                        || legality.span_candidates(span).contains(view)
                }) && row
                    .early_clobber_points
                    .iter()
                    .all(|point| point.candidates.contains(view))
            })
            .map(|view| view.0)
            .collect();
        views.sort_unstable();
        views.dedup();
        domains.push((row.virtual_register, views));
    }
    let seed = failures.first()?;
    let report = |event| {
        worker_budget::record_event(function.machine.get(), format_args!("recovery {event}"))
    };
    let palette = &domains.iter().find(|(register, _)| register == seed)?.1;
    // Distinct view IDs give an upper bound even if physical units alias.
    let peers: Vec<_> = domains
        .iter()
        .filter(|(_, views)| !views.is_empty() && views.iter().all(|view| palette.contains(view)))
        .map(|(register, _)| *register)
        .collect();
    // A clique in an induced subgraph is still a certificate in the full
    // graph. Retain the failing register and its neighbours before applying
    // the mask width limit. Full allocation still sees every failure.
    let peers = if peers.len() > MAX_PEERS {
        let mut adjacent = vec![false; function.virtual_registers.len()];
        for edge in &ranges.interference {
            let other = if edge.lower == *seed {
                edge.higher
            } else if edge.higher == *seed {
                edge.lower
            } else {
                continue;
            };
            *adjacent.get_mut(other.0 as usize)? = true;
        }
        let mut local: Vec<_> = peers
            .into_iter()
            .filter(|register| register == seed || adjacent.get(register.0 as usize) == Some(&true))
            .collect();
        local.sort_by_key(|register| {
            failures
                .iter()
                .position(|failure| failure == register)
                .unwrap_or(MAX_STEPS)
        });
        local.truncate(MAX_PEERS);
        local
    } else {
        peers
    };
    if peers.len() <= palette.len() {
        worker_budget::record_event(
            function.machine.get(),
            format_args!("recovery insufficient_peers"),
        );
        return None;
    }
    let mut index = vec![None; function.virtual_registers.len()];
    for (position, register) in peers.iter().enumerate() {
        *index.get_mut(register.0 as usize)? = Some(position);
    }
    let position = |register: Register| index.get(register.0 as usize).copied().flatten();
    let mut adjacency = vec![0u64; peers.len()];
    for edge in &ranges.interference {
        if let (Some(left), Some(right)) = (position(edge.lower), position(edge.higher)) {
            adjacency[left] |= 1 << right;
            adjacency[right] |= 1 << left;
        }
    }
    if position(*seed).is_none() {
        report("seed_outside_palette");
        return None;
    }
    let seeds: Vec<_> = failures.iter().copied().filter_map(position).collect();
    let Some(clique) = witness(&adjacency, &seeds, palette.len()) else {
        report("no_clique");
        return None;
    };
    let members: Vec<_> = clique
        .into_iter()
        .take(palette.len() + MAX_STEPS)
        .map(|member| peers[member])
        .collect();
    let deficit = members.len() - palette.len();
    let eligible = |register: &Register| {
        function
            .virtual_register(*register)
            .is_some_and(|value| is_recovery_candidate(function, value))
    };
    let obstruction: Vec<_> = members
        .iter()
        .copied()
        .filter(eligible)
        .take(deficit)
        .collect();
    if obstruction.len() != deficit {
        worker_budget::record_event(
            function.machine.get(),
            format_args!("recovery ineligible_members"),
        );
        return None;
    }
    let mut rematerialize: Vec<_> = members
        .iter()
        .copied()
        .filter(eligible)
        .filter(|&register| selection::cheap_frame(function, architecture, register))
        .take(deficit)
        .collect();
    for &register in &obstruction {
        if rematerialize.len() < deficit && !rematerialize.contains(&register) {
            rematerialize.push(register);
        }
    }
    let mut simultaneous = Vec::new();
    if matches!(mode, Mode::Compare(search) if search.simultaneous) {
        let eligible_mask = peers
            .iter()
            .enumerate()
            .filter(|(_, peer)| eligible(peer))
            .fold(0u64, |mask, (index, _)| mask | (1 << index));
        if let Some(plan) = cover_shortages(&adjacency, &seeds, palette.len(), eligible_mask) {
            simultaneous.extend(plan.into_iter().map(|index| peers[index]));
        }
    }
    Some(Certificate {
        simultaneous,
        obstruction,
        rematerialize,
    })
}

fn score(
    recovered: &SingleFunctionRecovered,
) -> Option<((usize, usize), optimization_core::emission::Cost)> {
    Some((
        (
            crate::spill_cost::candidate_bytes(&recovered.function)?,
            recovered.function.instructions_and_terminators().count(),
        ),
        crate::spill_cost::estimate_cost(&recovered.function),
    ))
}

/// Ties stay with ordinary recovery; a finalist must strictly beat the baseline
/// static throughput score to replace it.
fn prefer_ordinary_cost(
    ordinary: optimization_core::emission::Cost,
    candidate: optimization_core::emission::Cost,
) -> bool {
    ordinary.score() <= candidate.score()
}

pub(super) fn compare(
    mode: Mode,
    scope: RewriteScope,
    allow_shared: bool,
    program: &selected_instructions::SelectedProgram,
    facts: &UnsealedRecoveryFacts,
    failure: &RegisterHomeError,
    pending: &[RegisterHomeError],
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    callees: Callees<'_>,
    mut recover: impl FnMut(&[Register], Option<usize>) -> Trial,
) -> Trial {
    let report = |event: std::fmt::Arguments<'_>| {
        if let Some(function) = program.plan.functions.iter().next() {
            let scope = match scope {
                RewriteScope::FailedDomain => "local",
                RewriteScope::InterferingDomains => "interfering",
            };
            worker_budget::record_event(
                function.machine.get(),
                format_args!("{event} scope={scope} shared={allow_shared}"),
            );
        }
    };
    report(format_args!("recovery pending={}", pending.len()));
    let proof = (|| {
        let function = program.plan.functions.iter().next()?;
        let ranges = facts.range_functions().first()?;
        let legality = facts.legality_functions().first()?;
        if function.virtual_registers.len() > MAX_REGISTERS || ranges.interference.len() > MAX_EDGES
        {
            return None;
        }
        let failures = seeds_for_search(failure, pending)?;
        let refined = callees.map(|(context, summary)| {
            ipra::refine_caller_legality(
                function,
                legality,
                ranges,
                environment.physical(),
                context,
                summary,
            )
        });
        certify(
            mode,
            function,
            refined.as_deref().unwrap_or(legality),
            ranges,
            &failures,
            environment.target().architecture,
        )
    })();
    let Some(proof) = proof else {
        report(format_args!("recovery no_certificate"));
        return recover(&[], None);
    };
    let id = program.plan.functions[0].machine.get();
    let mut ordinary_steps = None;
    let run = |route_name: &str, plan: &[Register]| {
        let step_limit = if route_name == "ordinary" {
            None
        } else {
            ordinary_steps.map(|steps: usize| steps.saturating_add(MAX_STEPS))
        };
        let trial = recover(plan, step_limit);
        let measured = trial.0.as_ref().ok().and_then(score);
        if route_name == "ordinary" {
            ordinary_steps = trial
                .0
                .as_ref()
                .ok()
                .map(|recovered| recovered.recorded.len());
        }
        report(format_args!(
            "recovery {route_name} completed={} score={}",
            trial.0.is_ok(),
            std::fmt::from_fn(|output| match measured {
                Some(((bytes, instructions), _)) =>
                    write!(output, "bytes:{bytes},instructions:{instructions}"),
                None => output.write_str("unavailable"),
            })
        ));
        (trial, measured)
    };
    report(format_args!(
        "recovery plans obstruction={} rematerialize={} simultaneous={}",
        proof.obstruction.len(),
        proof.rematerialize.len(),
        proof.simultaneous.len()
    ));
    let chosen = choose(mode, &proof, run);
    if let Some((candidate_cost, ordinary_cost, prefer_ordinary)) = chosen.emitted_comparison {
        worker_budget::record_event(
            id,
            format_args!(
                "emitted candidate=instructions:{},loads:{},stores:{},critical:{} ordinary=instructions:{},loads:{},stores:{},critical:{} prefer_ordinary={prefer_ordinary}",
                candidate_cost.instructions,
                candidate_cost.loads,
                candidate_cost.stores,
                candidate_cost.critical,
                ordinary_cost.instructions,
                ordinary_cost.loads,
                ordinary_cost.stores,
                ordinary_cost.critical,
            ),
        );
    }
    match chosen.selected {
        Some(selected) => report(format_args!("recovery selected={selected}")),
        None => report(format_args!("recovery unscored")),
    }
    chosen.outcome
}

struct ChosenRecovery<Outcome> {
    outcome: Outcome,
    selected: Option<&'static str>,
    emitted_comparison: Option<(
        optimization_core::emission::Cost,
        optimization_core::emission::Cost,
        bool,
    )>,
}

fn choose<Outcome>(
    mode: Mode,
    proof: &Certificate,
    mut run: impl FnMut(
        &str,
        &[Register],
    ) -> (
        Outcome,
        Option<((usize, usize), optimization_core::emission::Cost)>,
    ),
) -> ChosenRecovery<Outcome> {
    #[cfg(test)]
    if let Mode::Predict = mode {
        let (name, plan) = if proof.rematerialize == proof.obstruction {
            ("obstruction", &proof.obstruction)
        } else {
            ("rematerialize", &proof.rematerialize)
        };
        let (trial, measured) = run(name, plan);
        if measured.is_some() {
            return ChosenRecovery {
                outcome: trial,
                selected: Some(name),
                emitted_comparison: None,
            };
        }
        let (ordinary, ordinary_measured) = run("ordinary", &[]);
        return ChosenRecovery {
            outcome: ordinary,
            selected: ordinary_measured.map(|_| "ordinary"),
            emitted_comparison: None,
        };
    }
    #[cfg(test)]
    let Mode::Compare(search) = mode else {
        unreachable!()
    };
    #[cfg(not(test))]
    let Mode::Compare(search) = mode;
    let (ordinary, baseline) = run("ordinary", &[]);
    let Some((mut best_bytes, ordinary_cost)) = baseline else {
        return ChosenRecovery {
            outcome: ordinary,
            selected: None,
            emitted_comparison: None,
        };
    };
    let routes = [
        (search.obstruction, "obstruction", &proof.obstruction),
        (search.rematerialize, "rematerialize", &proof.rematerialize),
        (search.simultaneous, "simultaneous", &proof.simultaneous),
    ];
    let mut finalist: Option<(&'static str, Outcome, optimization_core::emission::Cost)> = None;
    for (index, (enabled, name, plan)) in routes.iter().copied().enumerate() {
        if !enabled
            || plan.is_empty()
            || routes[..index]
                .iter()
                .any(|&(prior, _, other)| prior && other == plan)
        {
            continue;
        }
        let (candidate, measured) = run(name, plan);
        if let Some((bytes_score, candidate_cost)) = measured
            && bytes_score < best_bytes
        {
            best_bytes = bytes_score;
            finalist = Some((name, candidate, candidate_cost));
        }
    }
    if let Some((winner_name, candidate, candidate_cost)) = finalist {
        let prefer_ordinary = prefer_ordinary_cost(ordinary_cost, candidate_cost);
        let (outcome, selected) = if prefer_ordinary {
            (ordinary, Some("ordinary"))
        } else {
            (candidate, Some(winner_name))
        };
        return ChosenRecovery {
            outcome,
            selected,
            emitted_comparison: Some((candidate_cost, ordinary_cost, prefer_ordinary)),
        };
    }
    ChosenRecovery {
        outcome: ordinary,
        selected: Some("ordinary"),
        emitted_comparison: None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_spills_count_stagnant_probes_even_when_reloads_grow_the_backlog() {
        let failure = |register| RegisterHomeError::NoCompatibleHome {
            function: 0,
            register,
        };
        let spill = PostAllocationSelectedTransformation::RuntimeSpill;
        let split = PostAllocationSelectedTransformation::RuntimeSplit;
        for growth in [0, 2] {
            let mut progress = SharedSpillProgress::default();
            let mut pending = Vec::new();
            let mut steps = Vec::new();
            let limit = SharedSpillProgress::MAX_STALLED_ROUNDS;
            for _ in 0..=limit {
                steps.push(split);
                assert!(!progress.should_retry(&failure(0), &pending, &steps, || false));
            }
            for round in 1..=limit {
                // A batch of spills costs one probe, regardless of its size.
                steps.extend([spill; 3]);
                pending.extend((1..=growth).map(failure));
                assert_eq!(
                    progress.should_retry(&failure(0), &pending, &steps, || false),
                    round == limit
                );
            }
        }
    }

    #[test]
    fn changing_the_failed_home_or_reducing_pressure_restarts_the_search_budget() {
        let failure = |register| RegisterHomeError::NoCompatibleHome {
            function: 0,
            register,
        };
        let mut progress = SharedSpillProgress::default();
        let mut steps = Vec::new();
        let limit = SharedSpillProgress::MAX_STALLED_ROUNDS;
        for (first, pending) in [(0, vec![failure(2)]), (1, vec![failure(2)]), (1, vec![])] {
            for _ in 0..limit {
                steps.push(PostAllocationSelectedTransformation::RuntimeSpill);
                assert!(!progress.should_retry(&failure(first), &pending, &steps, || false));
            }
        }
        assert!(progress.should_retry(&failure(1), &[], &steps, || true));
    }

    #[test]
    fn exhausted_call_survivors_need_more_views_than_their_common_palette() {
        use register_model::{RegisterClassId, RegisterViewId};
        use selected_instructions::{LiveRangePoint, SelectedBlockId, VirtualInterference};
        use semantic_vocabulary::MachineId;

        // The self-host build had nine mutually interfering values across a
        // call with six preserved views. Renumber just that induced subgraph.
        let machine = MachineId::new(1).unwrap();
        let check = |count: u32, active: u32, omit_edge: bool, extra_view: bool| {
            let mut ranges = FunctionLiveRanges {
                machine,
                block_domains: Default::default(),
                virtual_occurrences: Box::new([]),
                virtual_fixed_constraints: Box::new([]),
                virtual_fragments: Box::new([]),
                virtual_edge_connectors: Box::new([]),
                arch_actions: Box::new([]),
                arch_fragments: Box::new([]),
                arch_edge_connectors: Box::new([]),
                virtual_registers: Vec::new(),
                architectural_units: Vec::new(),
                interference: Default::default(),
                tied_pairs: Vec::new(),
                edge_transfers: Vec::new(),
                copy_affinities: Vec::new(),
                early_clobbers: Vec::new(),
                consecutive_tuples: Vec::new(),
            };
            for lower in 0..count {
                for higher in lower + 1..count {
                    if !omit_edge || (lower, higher) != (0, 1) {
                        ranges.interference.push(VirtualInterference {
                            lower: VirtualRegisterId(lower),
                            higher: VirtualRegisterId(higher),
                        });
                    }
                }
            }
            let legality = FunctionAllocationLegality::from_register_spans(
                machine,
                (0..count).map(|register| {
                    (
                        VirtualRegisterId(register),
                        RegisterClassId(0),
                        [8, if extra_view && register == 0 { 7 } else { 6 }]
                            .into_iter()
                            .enumerate()
                            .map(|(block, views)| {
                                (
                                    SelectedBlockId(block as u32),
                                    LiveRangePoint(2 * block as u32),
                                    LiveRangePoint(2 * block as u32 + 2),
                                    (0..views).map(RegisterViewId).collect::<Vec<_>>().into(),
                                )
                            })
                            .collect(),
                        Vec::new(),
                        Vec::new(),
                    )
                }),
            );
            let roster = FunctionRoster::new(
                0,
                (0..active)
                    .map(|register| (0, VirtualRegisterId(register)))
                    .collect(),
            );
            exhausted_pressure(
                &RegisterHomeError::NoCompatibleHome {
                    function: 0,
                    register: count - 1,
                },
                &[],
                &roster,
                &BatchFunctionIndex::new(&ranges),
                &ranges,
                &legality,
            )
        };
        assert!(check(9, 0, false, false));
        assert!(check(7, 0, false, false));
        assert!(!check(6, 0, false, false));
        assert!(!check(7, 1, false, false));
        assert!(!check(7, 0, true, false));
        assert!(!check(7, 0, false, true));
    }

    #[test]
    fn large_backlog_preserves_first_failure_and_bounds_search_in_retry_order() {
        let failure = |register| RegisterHomeError::NoCompatibleHome {
            function: 0,
            register,
        };
        let pending: Vec<_> = (1..=368).map(failure).collect();
        let seeds = seeds_for_search(&failure(0), &pending).unwrap();
        assert_eq!(seeds.len(), MAX_STEPS);
        assert_eq!(seeds[0], VirtualRegisterId(0));
        assert_eq!(seeds[1], VirtualRegisterId(368));
        assert_eq!(seeds[MAX_STEPS - 1], VirtualRegisterId(362));
    }

    #[test]
    fn obstruction_requires_distinct_pairwise_edges_and_a_shortage() {
        let graph = [0b110, 0b101, 0b011];
        assert_eq!(clique(&graph, &[0, 1], 2), Some(vec![0, 1, 2]));
        assert_eq!(clique(&graph, &[0, 1], 3), None);
        assert_eq!(clique(&graph, &[0, 0], 1), None);
        assert_eq!(clique(&graph, &[3], 1), None);
        assert_eq!(clique(&[0; MAX_PEERS + 1], &[0], 1), None);
        assert_eq!(clique(&[2, 5, 2], &[0, 2], 1), None);
    }

    #[test]
    fn unrelated_pending_failure_does_not_poison_a_real_witness() {
        let graph = [0b110, 0b101, 0b011, 0];
        assert_eq!(clique(&graph, &[0, 3], 2), None);
        assert_eq!(witness(&graph, &[0, 3], 2), Some(vec![0, 1, 2]));
        assert_eq!(witness(&graph, &[3], 2), None);
    }

    #[test]
    fn overlapping_shortages_share_a_victim_only_if_it_is_eligible() {
        // Triangles 012 and 234 each need one more home than the palette.
        let graph = [0b00110, 0b00101, 0b11011, 0b10100, 0b01100];
        assert_eq!(cover_shortages(&graph, &[0, 4], 2, 0b11111), Some(vec![2]));
        assert_eq!(
            cover_shortages(&graph, &[0, 4], 2, 0b11011),
            Some(vec![0, 3])
        );
        assert_eq!(cover_shortages(&graph, &[0, 4], 2, 0b00011), None);
        assert_eq!(cover_shortages(&graph, &[0, 1], 2, 0b11111), None);
        assert_eq!(cover_shortages(&graph, &[0, 4], 3, 0b11111), None);
    }

    #[test]
    fn simultaneous_route_must_improve_the_completed_ordinary_result() {
        let mut proof = example();
        proof.simultaneous = vec![VirtualRegisterId(2)];
        let cost_of = |pair: (usize, usize)| optimization_core::emission::Cost {
            instructions: pair.1 as u64,
            loads: pair.0 as u64,
            stores: 0,
            critical: pair.1 as u64,
        };
        for (cost, expected) in [
            (None, "ordinary"),
            (Some((8, 2)), "ordinary"),
            (Some((4, 3)), "simultaneous"),
        ] {
            let winner = choose(
                Mode::Compare(RecoverySearch {
                    obstruction: false,
                    rematerialize: false,
                    simultaneous: true,
                    ..Default::default()
                }),
                &proof,
                |route, plan| match route {
                    "ordinary" => ("ordinary", Some(((8, 2), cost_of((8, 2))))),
                    "simultaneous" => {
                        assert_eq!(plan, &[VirtualRegisterId(2)]);
                        ("simultaneous", cost.map(|pair| (pair, cost_of(pair))))
                    }
                    _ => panic!("disabled route"),
                },
            );
            assert_eq!(winner.outcome, expected);
        }
    }

    fn example() -> Certificate {
        Certificate {
            simultaneous: Vec::new(),
            obstruction: vec![VirtualRegisterId(0)],
            rematerialize: vec![VirtualRegisterId(1)],
        }
    }

    #[test]
    fn compare_only_completed_scored_candidates_and_keep_stable_ties() {
        let cost_of = |pair: (usize, usize)| optimization_core::emission::Cost {
            instructions: pair.1 as u64,
            loads: pair.0 as u64,
            stores: 0,
            critical: pair.1 as u64,
        };
        for (scores, expected) in [
            ([Some((8, 2)), Some((8, 2)), None], 0),
            ([Some((8, 2)), Some((8, 1)), None], 1),
            ([Some((8, 2)), None, Some((0, 3))], 2),
            ([None, Some((0, 1)), None], 0),
        ] {
            let mut attempts = 0;
            let winner = choose(
                Mode::Compare(RecoverySearch {
                    obstruction: true,
                    rematerialize: true,
                    simultaneous: false,
                    ..Default::default()
                }),
                &example(),
                |_, _| {
                    let index = attempts;
                    attempts += 1;
                    (index, scores[index].map(|pair| (pair, cost_of(pair))))
                },
            );
            assert_eq!(winner.outcome, expected);
            assert_eq!(attempts, if scores[0].is_some() { 3 } else { 1 });
        }
    }

    #[test]
    fn duplicate_plans_are_skipped_and_failed_predictions_retry_ordinary() {
        let mut proof = example();
        proof.rematerialize.clone_from(&proof.obstruction);
        let mut attempts = Vec::new();
        choose(
            Mode::Compare(RecoverySearch {
                obstruction: true,
                rematerialize: true,
                simultaneous: false,
                ..Default::default()
            }),
            &proof,
            |route, _| {
                attempts.push(route.to_owned());
                (
                    (),
                    Some(((1, 1), optimization_core::emission::Cost::default())),
                )
            },
        );
        assert_eq!(attempts, ["ordinary", "obstruction"]);
        attempts.clear();
        let winner = choose(Mode::Predict, &proof, |route, _| {
            attempts.push(route.to_owned());
            (route.to_owned(), None)
        });
        assert_eq!(attempts, ["obstruction", "ordinary"]);
        assert_eq!(winner.outcome, "ordinary");
    }

    #[test]
    fn per_function_choose_keeps_strictly_cheaper_finalist_and_reverts_on_cost_regression_or_tie() {
        use optimization_core::emission::Cost;

        let search = RecoverySearch {
            obstruction: true,
            rematerialize: false,
            simultaneous: false,
            ..Default::default()
        };
        let proof = Certificate {
            simultaneous: Vec::new(),
            obstruction: vec![VirtualRegisterId(0)],
            rematerialize: Vec::new(),
        };
        let ordinary_cost = Cost {
            instructions: 20,
            loads: 4,
            stores: 4,
            critical: 16,
        };
        let cheaper_cost = Cost {
            instructions: 18,
            loads: 2,
            stores: 2,
            critical: 14,
        };
        let regressed_cost = Cost {
            instructions: 20,
            loads: 4,
            stores: 5,
            critical: 16,
        };

        // Positive twin: finalist improves spill bytes AND strictly beats ordinary throughput score.
        let kept = choose(Mode::Compare(search), &proof, |route, _| match route {
            "ordinary" => ("ordinary_outcome", Some(((64, 20), ordinary_cost))),
            "obstruction" => ("obstruction_outcome", Some(((32, 18), cheaper_cost))),
            _ => unreachable!(),
        });
        assert_eq!(kept.outcome, "obstruction_outcome");
        assert_eq!(kept.selected, Some("obstruction"));
        assert_eq!(
            kept.emitted_comparison,
            Some((cheaper_cost, ordinary_cost, false))
        );

        // Fail-closed / regression twin: finalist reduces spill bytes but regresses throughput score -> reverts to ordinary.
        let reverted = choose(Mode::Compare(search), &proof, |route, _| match route {
            "ordinary" => ("ordinary_outcome", Some(((64, 20), ordinary_cost))),
            "obstruction" => ("obstruction_outcome", Some(((32, 20), regressed_cost))),
            _ => unreachable!(),
        });
        assert_eq!(reverted.outcome, "ordinary_outcome");
        assert_eq!(reverted.selected, Some("ordinary"));
        assert_eq!(
            reverted.emitted_comparison,
            Some((regressed_cost, ordinary_cost, true))
        );

        // Tie twin: identical throughput score stays with ordinary recovery.
        let tied = choose(Mode::Compare(search), &proof, |route, _| match route {
            "ordinary" => ("ordinary_outcome", Some(((64, 20), ordinary_cost))),
            "obstruction" => ("obstruction_outcome", Some(((32, 20), ordinary_cost))),
            _ => unreachable!(),
        });
        assert_eq!(tied.outcome, "ordinary_outcome");
        assert_eq!(tied.selected, Some("ordinary"));
        assert_eq!(
            tied.emitted_comparison,
            Some((ordinary_cost, ordinary_cost, true))
        );
    }
}
