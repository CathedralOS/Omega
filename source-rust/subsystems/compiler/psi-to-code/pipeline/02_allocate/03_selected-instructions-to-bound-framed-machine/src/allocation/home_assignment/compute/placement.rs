// Minimum-remaining-values (MRV) graph-coloring register placement with
// copy-affinity lookahead, two-address and consecutive-tuple scoring,
// bitmask/slice dual paths, and post-coloring recoloring/coalescing.

mod recolor;
#[cfg(all(test, feature = "allocation-research"))]
pub(super) use recolor::exchange::{improve, refine};

use crate::register_mask::RegisterMask;
use std::cmp::Reverse;

use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{ConsecutiveRegisterTuple, LiveRangePoint, VirtualRegisterId};

use super::domain::{AllocationDomain, DomainScratch, build_domains_reusing};
use super::prepared_affinities::PreparedAffinities;
use super::prepared_conflicts::{PreparedConflicts, PreparedConflictsScratch};
use super::preservation_preference::{PreservationPreference, ViewChoice};
use super::two_address::PreparedTwoAddressPreferences;
use crate::allocation::assignment::runtime_spill::recovery::{
    LoopTopologyScratch, compute_loop_depths_into,
};
use crate::allocation::{FunctionRegisterHomes, RegisterHomeError, VirtualRegisterHome};
use register_homes::FunctionAllocationLegality;
use selected_instructions::{FunctionLiveRanges, SelectedFunction};

/// Borrowed per-function inputs for register-home placement.
#[derive(Clone, Copy)]
pub(crate) struct PlacementInputs<'a> {
    pub(crate) function: usize,
    pub(crate) legality: &'a FunctionAllocationLegality,
    pub(crate) ranges: &'a FunctionLiveRanges,
    pub(crate) selected: Option<&'a SelectedFunction>,
    pub(crate) physical: &'a ValidatedPhysicalRegisterModel,
    pub(crate) avoid_mask: RegisterMask,
    pub(crate) avoid_views: &'a [bool],
}

/// Flat range-pool storing per-domain viable candidate views in a single
/// contiguous `Vec<RegisterViewId>` instead of a nested `Vec<Vec<RegisterViewId>>`.
/// Candidate lists only shrink in place during fallback coloring, so each
/// domain's `(start, length)` slice updates in O(1) without reallocation.
#[derive(Default)]
pub(crate) struct ViableViewPool {
    ranges: Vec<(u32, u32)>,
    views: Vec<RegisterViewId>,
}

impl ViableViewPool {
    #[cfg(test)]
    pub(super) fn from_domains(domains: &[AllocationDomain<'_>]) -> Self {
        let mut pool = Self::default();
        pool.reset(domains);
        pool
    }

    pub(super) fn reset(&mut self, domains: &[AllocationDomain<'_>]) {
        self.ranges.clear();
        self.views.clear();
        self.ranges.reserve(domains.len());
        let estimated_views: usize = domains
            .iter()
            .map(|domain| {
                if !domain.candidates.is_empty() {
                    domain.candidates.len()
                } else {
                    domain.candidates_mask.count_ones() as usize
                }
            })
            .sum();
        self.views.reserve(estimated_views);
        for domain in domains {
            let start = self.views.len() as u32;
            domain.push_candidates_into(&mut self.views);
            let length = self.views.len() as u32 - start;
            self.ranges.push((start, length));
        }
    }

    #[inline]
    pub(super) fn views(&self, domain_index: usize) -> &[RegisterViewId] {
        let (start, length) = self.ranges[domain_index];
        let start = start as usize;
        &self.views[start..start + length as usize]
    }

    #[inline]
    pub(super) fn len(&self, domain_index: usize) -> usize {
        self.ranges[domain_index].1 as usize
    }

    #[inline]
    fn retain_domain_views(
        &mut self,
        domain_index: usize,
        mut keep: impl FnMut(RegisterViewId) -> bool,
    ) {
        let (start, length) = self.ranges[domain_index];
        let start = start as usize;
        let end = start + length as usize;
        let mut retained = start;
        for position in start..end {
            let candidate = self.views[position];
            if keep(candidate) {
                self.views[retained] = candidate;
                retained += 1;
            }
        }
        self.ranges[domain_index].1 = (retained - start) as u32;
    }
}

struct PlacementContext<'a> {
    function: usize,
    legality: &'a FunctionAllocationLegality,
    domains: &'a [AllocationDomain<'a>],
    max_reg_id: usize,
    physical: &'a ValidatedPhysicalRegisterModel,
    preference: &'a PreservationPreference,
}

struct PreparedPlacementTables<'a> {
    affinities: &'a PreparedAffinities,
    two_address: &'a PreparedTwoAddressPreferences,
    consecutive: &'a PreparedConsecutiveTuples,
    conflicts: &'a PreparedConflicts,
}

struct BitmaskPlacementState<'a> {
    viable_masks: &'a mut [RegisterMask],
    degrees: &'a mut [usize],
    active: &'a mut Vec<bool>,
    homes: &'a mut Vec<Option<RegisterViewId>>,
    assigned_partner_mask: &'a mut Vec<RegisterMask>,
    viable_counts: &'a mut Vec<u32>,
}

struct PlacementReadState<'a> {
    domains: &'a [AllocationDomain<'a>],
    active: &'a [bool],
    homes: &'a [Option<RegisterViewId>],
    physical: &'a ValidatedPhysicalRegisterModel,
}

/// Growable per-session register-placement scratch buffers reset and reused
/// across functions (zero hard caps; every `Vec` grows to the compilation
/// unit's high-water mark and is cleared without reallocating).
#[derive(Default)]
pub(crate) struct PlacementScratch {
    domain_scratch: DomainScratch,
    domain_of: Vec<u32>, // Maps VirtualRegisterId -> domain index, or `u32::MAX` for inactive/unmapped registers.
    loop_topology: LoopTopologyScratch,
    affinities: PreparedAffinities,
    consecutive: PreparedConsecutiveTuples,
    conflicts: PreparedConflicts,
    conflicts_scratch: PreparedConflictsScratch,
    two_address: PreparedTwoAddressPreferences,
    viable_pool: ViableViewPool,
    viable_masks: Vec<RegisterMask>,
    degrees: Vec<usize>,
    static_keys_u64: RegAllocPlan<u64>,
    static_keys_u128: RegAllocPlan<u128>,
    selection_tree_slice: PackedSelectionTree<SelectionKey>,
    active: Vec<bool>,
    homes: Vec<Option<RegisterViewId>>,
    assigned_partner_mask: Vec<RegisterMask>,
    viable_counts: Vec<u32>,
    selection_tree_u64: PackedSelectionTree<u64>,
    selection_tree_u128: PackedSelectionTree<u128>,
    used_preserved: Vec<bool>,
    exchange_scratch: recolor::exchange::ExchangeScratch,
    pub(crate) post_coloring_coalescing: bool,
    pub(crate) reuse_single_function_depths: bool,
    loop_depths_machine: Option<(semantic_vocabulary::MachineId, usize)>,
}

impl PlacementScratch {
    pub(crate) fn reset_for_single_function(&mut self, post_coloring_coalescing: bool) {
        self.post_coloring_coalescing = post_coloring_coalescing;
        self.reuse_single_function_depths = true;
        self.loop_depths_machine = None;
    }
}

pub(crate) fn compute_function(
    function: usize,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    selected: Option<&SelectedFunction>,
    physical: &ValidatedPhysicalRegisterModel,
    pressure: Option<&mut Vec<RegisterHomeError>>,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    super::compute_function_with_avoided_views(
        PlacementInputs {
            function,
            legality,
            ranges,
            selected,
            physical,
            avoid_mask: RegisterMask::EMPTY,
            avoid_views: &[],
        },
        pressure,
    )
}

#[cfg_attr(feature = "allocation-research", allow(dead_code))]
pub(crate) fn compute_function_with_avoided_views(
    inputs: PlacementInputs<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let mut scratch = PlacementScratch::default();
    compute_function_with_avoided_views_and_scratch(inputs, pressure, &mut scratch)
}

pub(crate) fn compute_function_with_avoided_views_and_scratch(
    inputs: PlacementInputs<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
    scratch: &mut PlacementScratch,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    #[cfg(feature = "home-probes")]
    return crate::home_probe::place(
        inputs.function,
        inputs.legality,
        inputs.ranges,
        inputs.selected,
        inputs.physical,
        inputs.avoid_mask,
        inputs.avoid_views,
        pressure,
        |requested_pressure| assign_with_scratch(inputs, requested_pressure, scratch),
    );
    #[cfg(not(feature = "home-probes"))]
    assign_with_scratch(inputs, pressure, scratch)
}

fn assign_with_scratch(
    inputs: PlacementInputs<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
    scratch: &mut PlacementScratch,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let PlacementInputs {
        function,
        legality,
        ranges,
        selected,
        physical,
        avoid_mask,
        avoid_views,
    } = inputs;
    if legality.virtual_registers.len() != ranges.virtual_registers.len() {
        return Err(RegisterHomeError::FunctionMismatch { function });
    }
    let domains = build_domains_reusing(function, legality, ranges, &mut scratch.domain_scratch)?;
    if domains.is_empty() {
        return Ok(FunctionRegisterHomes {
            machine: legality.machine,
            assignments: Vec::new(),
        });
    }
    fill_domain_indices(legality, &domains, &mut scratch.domain_of);
    let max_reg_id = scratch.domain_of.len() - 1;
    let architecture = physical.model().architecture;
    let needs_two_address_depths = selected.is_some_and(|body| body.blocks.len() > 1)
        && !matches!(
            architecture,
            target::Architecture::Alpha
                | target::Architecture::Riscv64
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64
        );
    if !ranges.copy_affinities.is_empty() || needs_two_address_depths {
        let block_count = selected.map_or(ranges.block_domains.len(), |body| body.blocks.len());
        let depths_ready = scratch.reuse_single_function_depths
            && scratch.loop_depths_machine == Some((legality.machine, block_count));
        if !depths_ready {
            compute_loop_depths_into(ranges, selected, &mut scratch.loop_topology);
            if scratch.reuse_single_function_depths {
                scratch.loop_depths_machine = Some((legality.machine, block_count));
            }
        }
    } else if !scratch.reuse_single_function_depths {
        scratch.loop_topology.depths.clear();
    }
    scratch.affinities.reset_weighted(
        domains.len(),
        &scratch.domain_of,
        &ranges.copy_affinities,
        &scratch.loop_topology.depths,
    );
    scratch.consecutive.reset(
        domains.len(),
        &scratch.domain_of,
        &ranges.consecutive_tuples,
    );
    scratch.conflicts.reset(
        function,
        &domains,
        &scratch.domain_of,
        ranges,
        physical,
        &scratch.affinities,
        &mut scratch.conflicts_scratch,
    )?;
    if architecture == target::Architecture::Aarch64
        && let Some(function) = selected
    {
        scratch.affinities.prefer_aarch64_arguments(
            function,
            physical,
            &domains,
            &scratch.domain_of,
            &scratch.conflicts,
        );
    }
    scratch.two_address.reset_weighted(
        architecture,
        domains.len(),
        &scratch.domain_of,
        selected,
        &scratch.conflicts,
        &scratch.loop_topology.depths,
    );
    let preference = PreservationPreference::with_avoided_views(physical, avoid_mask, avoid_views);
    if scratch.conflicts.uses_bitmasks() {
        let context = PlacementContext {
            function,
            legality,
            domains: &domains,
            max_reg_id,
            physical,
            preference: &preference,
        };
        return compute_function_bitmask_with_scratch(&context, pressure, scratch);
    }
    let mut unplaced = recolor::Unplaced::new(pressure);
    scratch.active.clear();
    scratch.active.resize(domains.len(), true);
    scratch.homes.clear();
    scratch.homes.resize(max_reg_id + 1, None);
    scratch.used_preserved.clear();
    scratch
        .used_preserved
        .resize(physical.model().views.len(), false);
    scratch.viable_pool.reset(&domains);
    scratch.degrees.clear();
    scratch
        .degrees
        .extend((0..domains.len()).map(|domain_index| scratch.conflicts.degree(domain_index)));
    let unassigned = &mut scratch.selection_tree_slice;
    unassigned.reset_from_fn(domains.len(), |domain_index| {
        selection_key(
            domain_index,
            &scratch.viable_pool,
            &scratch.degrees,
            &domains,
        )
    });
    while let Some(domain_index) = unassigned.pop_first() {
        scratch.active[domain_index] = false;
        let read_state = PlacementReadState {
            domains: &domains,
            active: &scratch.active,
            homes: &scratch.homes,
            physical,
        };
        let prepared = PreparedPlacementTables {
            affinities: &scratch.affinities,
            two_address: &scratch.two_address,
            consecutive: &scratch.consecutive,
            conflicts: &scratch.conflicts,
        };
        let view = preferred_view(
            domain_index,
            &scratch.viable_pool,
            &read_state,
            &prepared,
            ViewChoice {
                preference: &preference,
                used_mask: RegisterMask::EMPTY,
                used: &scratch.used_preserved,
            },
        );
        let Some(view) = view else {
            unplaced.record(function, &domains, domain_index)?;
            for remaining in scratch.conflicts.get_constrained_neighbors(domain_index) {
                if scratch.active[remaining] {
                    scratch.degrees[remaining] -= 1;
                    unassigned.set_key(
                        remaining,
                        selection_key(remaining, &scratch.viable_pool, &scratch.degrees, &domains),
                    );
                }
            }
            continue;
        };
        preference.mark_used(view, &mut scratch.used_preserved);
        scratch.homes[domains[domain_index].leader_member.virtual_register.0 as usize] = Some(view);
        for &member in &domains[domain_index].extra_members {
            scratch.homes[member.virtual_register.0 as usize] = Some(view);
        }
        for (remaining, pair) in scratch
            .conflicts
            .get_constrained_neighbors_with_pair(domain_index)
        {
            if !scratch.active[remaining] {
                continue;
            }
            scratch.degrees[remaining] -= 1;
            let rev_pair = pair.reversed();
            scratch
                .viable_pool
                .retain_domain_views(remaining, |candidate| {
                    !scratch
                        .conflicts
                        .conflicts_with_pair(rev_pair, candidate, view)
                });
            unassigned.set_key(
                remaining,
                selection_key(remaining, &scratch.viable_pool, &scratch.degrees, &domains),
            );
        }
    }
    unplaced.resolve(function, &domains, &scratch.conflicts, &mut scratch.homes)?;
    if scratch.post_coloring_coalescing {
        recolor::coalesce(
            &domains,
            &scratch.conflicts,
            &mut scratch.homes,
            &scratch.affinities,
            &preference,
            &mut scratch.exchange_scratch,
        );
    }
    Ok(assemble_homes(legality, &scratch.homes))
}

fn fill_domain_indices(
    legality: &FunctionAllocationLegality,
    domains: &[AllocationDomain<'_>],
    domain_of: &mut Vec<u32>,
) {
    let max_reg_id = legality
        .virtual_registers
        .iter()
        .map(|register| register.virtual_register.0 as usize)
        .max()
        .unwrap_or(0);
    domain_of.clear();
    domain_of.resize(max_reg_id + 1, u32::MAX);
    for (domain_index, domain) in domains.iter().enumerate() {
        domain_of[domain.leader_member.virtual_register.0 as usize] = domain_index as u32;
        for &member in &domain.extra_members {
            domain_of[member.virtual_register.0 as usize] = domain_index as u32;
        }
    }
}

fn domain_indices(
    legality: &FunctionAllocationLegality,
    domains: &[AllocationDomain<'_>],
) -> Vec<u32> {
    let mut domain_of = Vec::new();
    fill_domain_indices(legality, domains, &mut domain_of);
    domain_of
}

#[inline]
pub(crate) fn exchanges_enabled() -> bool {
    #[cfg(feature = "allocation-research")]
    {
        std::env::var_os("OMEGA_RESEARCH_NO_EXCHANGES").is_none()
            && std::env::var_os("OMEGA_RESEARCH_BASELINE").is_none()
    }
    #[cfg(not(feature = "allocation-research"))]
    true
}

/// A single-function recovery used conservative call clobbers. Revisit only
/// singly occupied preserved views after finalized callees widen the lists.
pub(crate) fn reuse_caller_scratch(
    function: usize,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    homes: &mut FunctionRegisterHomes,
) -> Result<(), RegisterHomeError> {
    let mut domain_scratch = DomainScratch::default();
    let domains = build_domains_reusing(function, legality, ranges, &mut domain_scratch)?;
    if domains.is_empty() || domains.len() > recolor::exchange::MAX_DOMAINS {
        return Ok(());
    }
    let domain_of = domain_indices(legality, &domains);
    let mut assigned = vec![None; domain_of.len()];
    for home in &homes.assignments {
        assigned[home.virtual_register.0 as usize] = Some(home.view);
    }
    let copies = PreparedAffinities::new(domains.len(), &domain_of, &[]);
    let conflicts =
        PreparedConflicts::new(function, &domains, &domain_of, ranges, physical, &copies)?;
    // A singly occupied view cannot be part of an inter-domain match.
    // Leave every other domain alone, including every existing matched pair.
    let preference = PreservationPreference::with_avoided_views(physical, RegisterMask::EMPTY, &[]);
    recolor::exchange::improve(&domains, &conflicts, &mut assigned, &copies, &preference);
    for home in &mut homes.assignments {
        home.view = assigned[home.virtual_register.0 as usize].unwrap();
    }
    Ok(())
}

fn assemble_homes(
    legality: &FunctionAllocationLegality,
    homes: &[Option<RegisterViewId>],
) -> FunctionRegisterHomes {
    FunctionRegisterHomes {
        machine: legality.machine,
        assignments: legality
            .virtual_registers
            .iter()
            .filter(|register| !register.spans.is_empty())
            .map(|register| VirtualRegisterHome {
                virtual_register: register.virtual_register,
                class: register.class,
                view: homes[register.virtual_register.0 as usize]
                    .expect("active register has assigned home"),
            })
            .collect(),
    }
}

fn preferred_view(
    domain_index: usize,
    viable: &ViableViewPool,
    state: &PlacementReadState<'_>,
    prepared: &PreparedPlacementTables<'_>,
    choice: ViewChoice<'_>,
) -> Option<RegisterViewId> {
    let candidates = viable.views(domain_index);
    if candidates.is_empty() {
        return None;
    }
    if candidates.len() == 1 {
        return Some(candidates[0]);
    }
    let mut keeping = Vec::new();
    let mut any_stranded = false;
    for (idx, &view) in candidates.iter().enumerate() {
        if strands_neighbor(domain_index, view, viable, state.active, prepared.conflicts) {
            if !any_stranded {
                any_stranded = true;
                keeping.reserve(candidates.len() - 1);
                keeping.extend_from_slice(&candidates[..idx]);
            }
        } else if any_stranded {
            keeping.push(view);
        }
    }
    let pool: &[RegisterViewId] = if !any_stranded || keeping.is_empty() {
        candidates
    } else {
        &keeping
    };
    if pool.len() == 1 {
        return Some(pool[0]);
    }
    let domain_affinities = prepared.affinities.get_domain_affinities(domain_index);
    let outlooks = if domain_affinities.is_empty() {
        PartnerOutlooks::default()
    } else {
        partner_outlooks(domain_index, viable, state, prepared)
    };
    let mut stolen_by_pool = Vec::new();
    if prepared.conflicts.has_affinity_neighbor(domain_index) {
        for (neighbor, pair) in prepared
            .conflicts
            .get_affinity_neighbors_with_pair(domain_index)
        {
            if !state.active[neighbor] {
                continue;
            }
            let neighbor_affinities = prepared.affinities.get_domain_affinities(neighbor);
            let rev_pair = pair.reversed();
            let neighbor_views = viable.views(neighbor);
            let mut incoming = prepared.affinities.entry_view(neighbor);
            for affinity in neighbor_affinities {
                if let Some(partner_view) = state
                    .homes
                    .get(affinity.partner.0 as usize)
                    .copied()
                    .flatten()
                {
                    if incoming == Some(partner_view) {
                        incoming = None;
                    }
                    let target_view = if neighbor_views.binary_search(&partner_view).is_ok() {
                        Some(partner_view)
                    } else {
                        matching_cross_class_view(state.physical, partner_view, neighbor_views)
                    };
                    if let Some(neighbor_view) = target_view {
                        for (pool_idx, &candidate_view) in pool.iter().enumerate() {
                            if prepared.conflicts.conflicts_with_pair(
                                rev_pair,
                                neighbor_view,
                                candidate_view,
                            ) {
                                if stolen_by_pool.is_empty() {
                                    stolen_by_pool.resize(pool.len(), 0usize);
                                }
                                stolen_by_pool[pool_idx] += usize::from(affinity.weight);
                            }
                        }
                    }
                }
            }
            // An unrelated temporary can be placed before the loop parameter.
            // Count a lost incoming view once, unless its direct copy already voted.
            if let Some(view) = incoming
                && neighbor_views.binary_search(&view).is_ok()
                && let Ok(position) = pool.binary_search(&view)
                && prepared.conflicts.conflicts_with_pair(rev_pair, view, view)
            {
                if stolen_by_pool.is_empty() {
                    stolen_by_pool.resize(pool.len(), 0usize);
                }
                stolen_by_pool[position] += 1;
            }
        }
    }
    let mut leading = None::<(
        (usize, bool),
        usize,
        Reverse<usize>,
        i32,
        u32,
        usize,
        usize,
        Reverse<u8>,
        RegisterViewId,
    )>;
    let incoming = prepared.affinities.entry_view(domain_index);
    for (pool_idx, &view) in pool.iter().enumerate() {
        let mut guaranteed = 0usize;
        for affinity in domain_affinities {
            if let Some(partner_view) = state
                .homes
                .get(affinity.partner.0 as usize)
                .copied()
                .flatten()
                && affinity_views_match(state.physical, view, partner_view)
            {
                guaranteed += usize::from(affinity.weight);
            }
        }
        let guaranteed = (guaranteed, incoming == Some(view));
        let mut votes = 0usize;
        for entry in &outlooks.entries {
            let partner_views = viable.views(entry.partner_domain);
            let matched_partner_view = if partner_views.binary_search(&view).is_ok() {
                Some(view)
            } else {
                matching_cross_class_view(state.physical, view, partner_views)
            };
            if let Some(partner_view) = matched_partner_view {
                votes += (outlooks.assigned_count(entry, partner_view) + entry.pending)
                    .saturating_sub(entry.peak);
            }
        }
        let stolen = stolen_by_pool.get(pool_idx).copied().unwrap_or(0);
        let (two_addr_score, two_addr_compat) = prepared.two_address.score_view_slice(
            domain_index,
            view,
            viable,
            state.active,
            state.homes,
            prepared.affinities,
        );
        let (consec_matched, consec_feasible) = prepared.consecutive.score_view_slice(
            domain_index,
            view,
            viable,
            state.homes,
            state.domains,
            state.physical,
        );
        let preservation = Reverse(choice.slice_cost(view));
        let rank = (
            guaranteed,
            votes,
            Reverse(stolen),
            two_addr_score,
            two_addr_compat,
            consec_matched,
            consec_feasible,
            preservation,
        );
        if leading.is_none_or(
            |(
                best_guaranteed,
                best_votes,
                best_stolen,
                best_ta_score,
                best_ta_compat,
                best_cm,
                best_cf,
                best_preservation,
                _,
            )| {
                rank > (
                    best_guaranteed,
                    best_votes,
                    best_stolen,
                    best_ta_score,
                    best_ta_compat,
                    best_cm,
                    best_cf,
                    best_preservation,
                )
            },
        ) {
            leading = Some((
                guaranteed,
                votes,
                Reverse(stolen),
                two_addr_score,
                two_addr_compat,
                consec_matched,
                consec_feasible,
                preservation,
                view,
            ));
        }
    }
    leading
        .map(|(_, _, _, _, _, _, _, _, view)| view)
        .or_else(|| pool.first().copied())
}

struct PartnerOutlookEntry {
    partner_domain: usize,
    pending: usize,
    peak: usize,
    assigned_start: u32,
    assigned_len: u32,
}

/// Flat range-pool of per-partner assigned-view weight counts, replacing nested
/// `Vec<(usize, PartnerOutlook { assigned: Vec<...> })>` allocations.
#[derive(Default)]
struct PartnerOutlooks {
    entries: Vec<PartnerOutlookEntry>,
    assigned: Vec<(RegisterViewId, usize)>,
}

impl PartnerOutlooks {
    fn assigned_count(&self, entry: &PartnerOutlookEntry, view: RegisterViewId) -> usize {
        let start = entry.assigned_start as usize;
        let end = start + entry.assigned_len as usize;
        self.assigned[start..end]
            .iter()
            .find_map(|&(candidate_view, count)| (candidate_view == view).then_some(count))
            .unwrap_or(0)
    }

    fn increment_assigned(&mut self, assigned_start: usize, view: RegisterViewId, weight: usize) {
        if let Some((_, count)) = self.assigned[assigned_start..]
            .iter_mut()
            .find(|(candidate_view, _)| *candidate_view == view)
        {
            *count += weight;
        } else {
            self.assigned.push((view, weight));
        }
    }
}

/// Two register views match for zero-byte copy/bridge coalescing when they are
/// identical or when they are cross-class subregister/superregister aliases
/// sharing their base register unit (for example AArch64 `dN` and `qN`, where
/// `Float64ToVector128` / `Vector128ToFloat64` elide to 0 bytes at the same
/// physical register index).
#[inline]
fn affinity_views_match(
    physical: &ValidatedPhysicalRegisterModel,
    candidate: RegisterViewId,
    partner: RegisterViewId,
) -> bool {
    if candidate == partner {
        return true;
    }
    let views = &physical.model().views;
    let (Some(candidate_view), Some(partner_view)) = (
        views.get(usize::from(candidate.0)),
        views.get(usize::from(partner.0)),
    ) else {
        return false;
    };
    candidate_view.class != partner_view.class
        && !candidate_view.units.is_empty()
        && candidate_view.units.first() == partner_view.units.first()
}

#[inline]
fn matching_cross_class_view(
    physical: &ValidatedPhysicalRegisterModel,
    source: RegisterViewId,
    candidates: &[RegisterViewId],
) -> Option<RegisterViewId> {
    candidates
        .iter()
        .copied()
        .find(|&candidate| affinity_views_match(physical, candidate, source))
}

fn partner_outlooks(
    domain_index: usize,
    viable: &ViableViewPool,
    state: &PlacementReadState<'_>,
    prepared: &PreparedPlacementTables<'_>,
) -> PartnerOutlooks {
    let mut outlooks = PartnerOutlooks::default();
    for affinity in prepared.affinities.get_domain_affinities(domain_index) {
        let Some(partner_domain) = affinity.partner_domain_index() else {
            continue;
        };
        if partner_domain != domain_index
            && state.active[partner_domain]
            && !prepared.conflicts.constrained(partner_domain, domain_index)
        {
            if let Some(entry) = outlooks
                .entries
                .iter_mut()
                .find(|entry| entry.partner_domain == partner_domain)
            {
                entry.pending += usize::from(affinity.weight);
            } else {
                outlooks.entries.push(PartnerOutlookEntry {
                    partner_domain,
                    pending: usize::from(affinity.weight),
                    peak: 0,
                    assigned_start: 0,
                    assigned_len: 0,
                });
            }
        }
    }
    for entry_index in 0..outlooks.entries.len() {
        let partner_domain = outlooks.entries[entry_index].partner_domain;
        let partner_views = viable.views(partner_domain);
        let assigned_start = outlooks.assigned.len();
        for affinity in prepared.affinities.get_domain_affinities(partner_domain) {
            if let Some(home) = state
                .homes
                .get(affinity.partner.0 as usize)
                .copied()
                .flatten()
            {
                if partner_views.binary_search(&home).is_ok() {
                    outlooks.increment_assigned(assigned_start, home, usize::from(affinity.weight));
                } else if let Some(matched) =
                    matching_cross_class_view(state.physical, home, partner_views)
                {
                    outlooks.increment_assigned(
                        assigned_start,
                        matched,
                        usize::from(affinity.weight),
                    );
                }
            }
        }
        let assigned_len = outlooks.assigned.len() - assigned_start;
        outlooks.entries[entry_index].assigned_start = assigned_start as u32;
        outlooks.entries[entry_index].assigned_len = assigned_len as u32;
        let mut peak = 0usize;
        for &view in partner_views {
            let count = outlooks.assigned_count(&outlooks.entries[entry_index], view);
            if count > peak {
                peak = count;
            }
        }
        outlooks.entries[entry_index].peak = peak;
    }
    outlooks
}

fn strands_neighbor(
    domain_index: usize,
    view: RegisterViewId,
    viable: &ViableViewPool,
    active: &[bool],
    conflicts: &PreparedConflicts,
) -> bool {
    let max_conflicts = conflicts.max_physical_conflicts(view);
    if max_conflicts == 0 {
        return false;
    }
    for (neighbor, pair) in conflicts.get_constrained_neighbors_with_pair(domain_index) {
        let neighbor_viable = viable.views(neighbor);
        if !active[neighbor] || neighbor_viable.is_empty() || neighbor_viable.len() > max_conflicts
        {
            continue;
        }
        let rev_pair = pair.reversed();
        let mut retains = false;
        for &candidate in neighbor_viable {
            if !conflicts.conflicts_with_pair(rev_pair, candidate, view) {
                retains = true;
                break;
            }
        }
        if !retains {
            return true;
        }
    }
    false
}

trait SelectionOrder: Copy + Ord {
    const EMPTY: Self;

    fn domain_index(self) -> usize;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct SelectionKey {
    viable: usize,
    degree: Reverse<usize>,
    first_point: LiveRangePoint,
    leader: VirtualRegisterId,
    domain_index: usize,
}

impl SelectionOrder for SelectionKey {
    const EMPTY: Self = SelectionKey {
        viable: usize::MAX,
        degree: Reverse(0),
        first_point: LiveRangePoint(0),
        leader: VirtualRegisterId(0),
        domain_index: usize::MAX,
    };

    #[inline]
    fn domain_index(self) -> usize {
        self.domain_index
    }
}

fn selection_key(
    domain_index: usize,
    viable: &ViableViewPool,
    degrees: &[usize],
    domains: &[AllocationDomain<'_>],
) -> SelectionKey {
    let domain = &domains[domain_index];
    SelectionKey {
        viable: viable.len(domain_index),
        degree: Reverse(degrees[domain_index]),
        first_point: domain.first_point,
        leader: domain.leader(),
        domain_index,
    }
}

trait PackedSelectionKey: SelectionOrder {
    fn pack(viable: u32, degree: usize, static_key: Self) -> Self;
}

impl SelectionOrder for u64 {
    const EMPTY: Self = u64::MAX;

    #[inline]
    fn domain_index(self) -> usize {
        (self as u16) as usize
    }
}

// Bit-packed MRV key layout: `viable` count in the high nine bits (fewest viable
// views wins), bitwise-inverted `degree` next (highest degree wins in the
// min-tree), and deterministic `static_key` (`first_point`, `leader`,
// `domain_index`) in the low bits.
impl PackedSelectionKey for u64 {
    #[inline]
    fn pack(viable: u32, degree: usize, static_key: Self) -> Self {
        let inv_degree = !(degree as u16);
        ((viable as u64) << 55) | ((inv_degree as u64) << 39) | static_key
    }
}

impl SelectionOrder for u128 {
    const EMPTY: Self = u128::MAX;

    #[inline]
    fn domain_index(self) -> usize {
        (self as u32 & 0xFF_FFFF) as usize
    }
}

impl PackedSelectionKey for u128 {
    #[inline]
    fn pack(viable: u32, degree: usize, static_key: Self) -> Self {
        // Domain indices are bounded to 29 bits by PreparedNeighbor.
        let inv_degree = !(degree as u32) & 0x7fff_ffff;
        ((viable as u128) << 119) | ((inv_degree as u128) << 88) | static_key
    }
}

/// Static priorities for one coloring pass. Small functions never allocate
/// a key buffer. Larger functions reuse the worker's high-water allocation.
#[derive(Default)]
struct RegAllocPlan<Key> {
    overflow: Vec<Key>,
}

impl<Key: Copy + Default> RegAllocPlan<Key> {
    fn prepare<'plan>(
        &'plan mut self,
        inline: &'plan mut [Key],
        count: usize,
        mut key: impl FnMut(usize) -> Key,
    ) -> &'plan [Key] {
        if let Some(keys) = inline.get_mut(..count) {
            for (index, slot) in keys.iter_mut().enumerate() {
                *slot = key(index);
            }
            keys
        } else {
            self.overflow.clear();
            self.overflow.extend((0..count).map(key));
            &self.overflow
        }
    }
}

#[test]
fn allocation_plan_switches_sizes_without_stale_keys() {
    let mut plan = RegAllocPlan::<u64>::default();
    let mut inline = [0; 2];
    assert_eq!(plan.prepare(&mut inline, 2, |_| 3), &[3, 3]);
    assert_eq!(plan.overflow.capacity(), 0);
    assert_eq!(
        plan.prepare(&mut inline, 4, |index| index as u64),
        &[0, 1, 2, 3]
    );
    let capacity = plan.overflow.capacity();
    assert_eq!(plan.prepare(&mut inline, 1, |_| 7), &[7]);
    assert_eq!(plan.prepare(&mut inline, 3, |_| 8), &[8, 8, 8]);
    assert_eq!(plan.overflow.capacity(), capacity);
}

struct PackedSelectionTree<K: SelectionOrder> {
    base: usize, // Power-of-two leaf offset (`>= domain_count`); leaves live at `base..base + domain_count`.
    tree: Vec<K>, // 1-indexed min-segment tree of length `2 * base`; `K::EMPTY` marks removed/unused slots.
}

impl<K: SelectionOrder> Default for PackedSelectionTree<K> {
    fn default() -> Self {
        Self {
            base: 1,
            tree: Vec::new(),
        }
    }
}

impl<K: SelectionOrder> PackedSelectionTree<K> {
    fn reset_from_fn(&mut self, domain_count: usize, mut key_for: impl FnMut(usize) -> K) {
        let base = domain_count.next_power_of_two().max(1);
        self.base = base;
        self.tree.clear();
        self.tree.resize(2 * base, K::EMPTY);
        for domain_index in 0..domain_count {
            self.tree[base + domain_index] = key_for(domain_index);
        }
        for node_index in (1..base).rev() {
            self.tree[node_index] = self.tree[2 * node_index].min(self.tree[2 * node_index + 1]);
        }
    }

    #[inline]
    fn set_key(&mut self, domain_index: usize, key: K) {
        let mut node_index = self.base + domain_index;
        self.tree[node_index] = key;
        node_index >>= 1;
        while node_index > 0 {
            let winner = self.tree[2 * node_index].min(self.tree[2 * node_index + 1]);
            if self.tree[node_index] == winner {
                break;
            }
            self.tree[node_index] = winner;
            node_index >>= 1;
        }
    }

    #[inline]
    fn set_key_increased(&mut self, domain_index: usize, key: K) {
        let mut node_index = self.base + domain_index;
        let old_key = self.tree[node_index];
        self.tree[node_index] = key;
        node_index >>= 1;
        while node_index > 0 {
            if self.tree[node_index] != old_key {
                break;
            }
            let winner = self.tree[2 * node_index].min(self.tree[2 * node_index + 1]);
            if self.tree[node_index] == winner {
                break;
            }
            self.tree[node_index] = winner;
            node_index >>= 1;
        }
    }

    #[inline]
    fn pop_first(&mut self) -> Option<usize> {
        let best = self.tree[1];
        if best == K::EMPTY {
            return None;
        }
        let domain_index = best.domain_index();
        self.set_key(domain_index, K::EMPTY);
        Some(domain_index)
    }
}

fn compute_function_bitmask_with_scratch(
    context: &PlacementContext<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
    scratch: &mut PlacementScratch,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let domains = context.domains;
    scratch.viable_masks.clear();
    scratch
        .viable_masks
        .extend(domains.iter().map(|domain| domain.candidates_mask));
    scratch.degrees.clear();
    scratch
        .degrees
        .extend((0..domains.len()).map(|domain_index| scratch.conflicts.degree(domain_index)));
    let prepared = PreparedPlacementTables {
        affinities: &scratch.affinities,
        two_address: &scratch.two_address,
        consecutive: &scratch.consecutive,
        conflicts: &scratch.conflicts,
    };
    let mut state = BitmaskPlacementState {
        viable_masks: &mut scratch.viable_masks,
        degrees: &mut scratch.degrees,
        active: &mut scratch.active,
        homes: &mut scratch.homes,
        assigned_partner_mask: &mut scratch.assigned_partner_mask,
        viable_counts: &mut scratch.viable_counts,
    };
    if domains.len() <= u16::MAX as usize
        && domains
            .windows(2)
            .all(|pair| pair[0].leader() < pair[1].leader())
        && domains
            .iter()
            .all(|domain| domain.first_point.0 < (1 << 23))
        && state
            .degrees
            .iter()
            .all(|&degree| degree <= u16::MAX as usize)
    {
        let mut inline = [0u64; 32];
        let keys = scratch
            .static_keys_u64
            .prepare(&mut inline, domains.len(), |domain_index| {
                let domain = &domains[domain_index];
                ((domain.first_point.0 as u64) << 16) | (domain_index as u64)
            });
        place_packed_with_scratch(
            context,
            &prepared,
            &mut state,
            keys,
            &mut scratch.selection_tree_u64,
            &mut scratch.exchange_scratch,
            pressure,
        )
    } else {
        let mut inline = [0u128; 32];
        let keys = scratch
            .static_keys_u128
            .prepare(&mut inline, domains.len(), |domain_index| {
                let domain = &domains[domain_index];
                ((domain.first_point.0 as u128) << 56)
                    | ((domain.leader().0 as u128) << 24)
                    | (domain_index as u128)
            });
        place_packed_with_scratch(
            context,
            &prepared,
            &mut state,
            keys,
            &mut scratch.selection_tree_u128,
            &mut scratch.exchange_scratch,
            pressure,
        )
    }
}

fn place_packed_with_scratch<K: PackedSelectionKey>(
    context: &PlacementContext<'_>,
    prepared: &PreparedPlacementTables<'_>,
    state: &mut BitmaskPlacementState<'_>,
    static_keys: &[K],
    unassigned: &mut PackedSelectionTree<K>,
    exchange_scratch: &mut recolor::exchange::ExchangeScratch,
    pressure: Option<&mut Vec<RegisterHomeError>>,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let domains = context.domains;
    let mut unplaced = recolor::Unplaced::new(pressure);
    state.active.clear();
    state.active.resize(domains.len(), true);
    state.homes.clear();
    state.homes.resize(context.max_reg_id + 1, None);
    state.assigned_partner_mask.clear();
    if !prepared.affinities.is_empty() {
        state
            .assigned_partner_mask
            .resize(domains.len(), RegisterMask::EMPTY);
    }
    state.viable_counts.clear();
    state
        .viable_counts
        .extend(state.viable_masks.iter().map(|mask| mask.count_ones()));
    let mut colorable_remaining = state
        .viable_counts
        .iter()
        .filter(|&&count| count > 0)
        .count();
    unassigned.reset_from_fn(domains.len(), |domain_index| {
        K::pack(
            state.viable_counts[domain_index],
            state.degrees[domain_index],
            static_keys[domain_index],
        )
    });
    let mut used_preserved_mask = RegisterMask::EMPTY;
    while let Some(domain_index) = unassigned.pop_first() {
        state.active[domain_index] = false;
        let read_state = PlacementReadState {
            domains,
            active: state.active,
            homes: state.homes,
            physical: context.physical,
        };
        let view = preferred_view_mask(
            domain_index,
            state.viable_masks,
            state.assigned_partner_mask,
            &read_state,
            prepared,
            ViewChoice {
                preference: context.preference,
                used_mask: used_preserved_mask,
                used: &[],
            },
        );
        let Some(view) = view else {
            unplaced.record(context.function, domains, domain_index)?;
            if colorable_remaining > 0 {
                for remaining in prepared.conflicts.get_constrained_neighbors(domain_index) {
                    if state.active[remaining] {
                        let new_degree = state.degrees[remaining] - 1;
                        state.degrees[remaining] = new_degree;
                        if state.viable_counts[remaining] > 0 {
                            unassigned.set_key_increased(
                                remaining,
                                K::pack(
                                    state.viable_counts[remaining],
                                    new_degree,
                                    static_keys[remaining],
                                ),
                            );
                        }
                    }
                }
            }
            continue;
        };
        colorable_remaining -= 1;
        used_preserved_mask |= context.preference.aliases_of(view);
        state.homes[domains[domain_index].leader_member.virtual_register.0 as usize] = Some(view);
        for &member in &domains[domain_index].extra_members {
            state.homes[member.virtual_register.0 as usize] = Some(view);
        }
        if !state.assigned_partner_mask.is_empty() {
            let bit = RegisterMask::bit(usize::from(view.0));
            for affinity in prepared.affinities.get_domain_affinities(domain_index) {
                if let Some(partner_domain) = affinity.partner_domain_index() {
                    state.assigned_partner_mask[partner_domain] |= bit;
                }
            }
        }
        let view_conflict_masks = prepared.conflicts.conflict_masks_for_view(view);
        for (remaining, rev_mask) in prepared
            .conflicts
            .get_constrained_neighbors_with_rev_mask(domain_index)
        {
            if !state.active[remaining] {
                continue;
            }
            let new_degree = state.degrees[remaining] - 1;
            state.degrees[remaining] = new_degree;
            let old_mask = state.viable_masks[remaining];
            let conflict_mask = view_conflict_masks[rev_mask as usize];
            if old_mask.intersects(conflict_mask) {
                let new_mask = old_mask & !conflict_mask;
                state.viable_masks[remaining] = new_mask;
                let viable_count = new_mask.count_ones();
                if viable_count == 0 {
                    colorable_remaining -= 1;
                }
                state.viable_counts[remaining] = viable_count;
                unassigned.set_key(
                    remaining,
                    K::pack(viable_count, new_degree, static_keys[remaining]),
                );
            } else if state.viable_counts[remaining] > 0 {
                unassigned.set_key_increased(
                    remaining,
                    K::pack(
                        state.viable_counts[remaining],
                        new_degree,
                        static_keys[remaining],
                    ),
                );
            }
        }
    }
    unplaced.resolve(context.function, domains, prepared.conflicts, state.homes)?;
    recolor::coalesce(
        domains,
        prepared.conflicts,
        state.homes,
        prepared.affinities,
        context.preference,
        exchange_scratch,
    );
    Ok(assemble_homes(context.legality, state.homes))
}

fn preferred_view_mask(
    domain_index: usize,
    viable_masks: &[RegisterMask],
    assigned_partner_mask: &[RegisterMask],
    state: &PlacementReadState<'_>,
    prepared: &PreparedPlacementTables<'_>,
    choice: ViewChoice<'_>,
) -> Option<RegisterViewId> {
    let candidates_mask = viable_masks[domain_index];
    if candidates_mask == RegisterMask::EMPTY {
        return None;
    }
    if candidates_mask.is_power_of_two() {
        return Some(RegisterViewId(candidates_mask.trailing_zeros() as u16));
    }
    let conflicts = prepared.conflicts;
    let max_conflicts =
        if conflicts.uniform_physical_conflicts() || conflicts.max_any_physical_conflicts() <= 1 {
            conflicts.max_any_physical_conflicts()
        } else {
            candidates_mask
                .iter_ones()
                .map(|index| conflicts.max_physical_conflicts(RegisterViewId(index)))
                .max()
                .unwrap_or(0)
        };
    let mut stranded_mask = RegisterMask::EMPTY;
    if max_conflicts > 0 && (candidates_mask.count_ones() as usize) <= max_conflicts {
        for (neighbor, pair) in conflicts.get_constrained_neighbors_with_pair(domain_index) {
            if !state.active[neighbor] {
                continue;
            }
            let neighbor_mask = viable_masks[neighbor];
            let neighbor_count = neighbor_mask.count_ones() as usize;
            if neighbor_count == 0 || neighbor_count > max_conflicts {
                continue;
            }
            let mut all_conflict = candidates_mask & !stranded_mask;
            for neighbor_view in neighbor_mask.iter_ones() {
                if all_conflict == RegisterMask::EMPTY {
                    break;
                }
                all_conflict &= conflicts.conflict_mask(pair, RegisterViewId(neighbor_view));
            }
            stranded_mask |= all_conflict;
            if (candidates_mask & !stranded_mask) == RegisterMask::EMPTY {
                break;
            }
        }
    }
    let keeping_mask = candidates_mask & !stranded_mask;
    let pool_mask = if keeping_mask == RegisterMask::EMPTY {
        candidates_mask
    } else {
        keeping_mask
    };
    if (prepared.affinities.is_empty()
        && prepared.two_address.is_empty()
        && prepared.consecutive.is_empty())
        || pool_mask.is_power_of_two()
    {
        return Some(choice.pick(pool_mask));
    }
    let domain_affinities = prepared.affinities.get_domain_affinities(domain_index);
    let mut search_mask = pool_mask;
    if !domain_affinities.is_empty() {
        let mut best_guaranteed_mask = RegisterMask::EMPTY;
        let mut max_guaranteed = 0usize;
        let mut small_counts = [(0u16, 0u32); 8];
        let mut small_len = 0usize;
        let mut overflow_counts: Option<[u32; RegisterMask::CAPACITY]> = None;
        let mut has_active_partner = false;
        for affinity in domain_affinities {
            if let Some(view) = state
                .homes
                .get(affinity.partner.0 as usize)
                .copied()
                .flatten()
            {
                let view_index = usize::from(view.0);
                if pool_mask.contains(view_index) {
                    let weight = u32::from(affinity.weight);
                    let count = if let Some(counts) = overflow_counts.as_mut() {
                        let next = counts[view_index].saturating_add(weight);
                        counts[view_index] = next;
                        next
                    } else if let Some((_, existing)) = small_counts[..small_len]
                        .iter_mut()
                        .find(|(idx, _)| usize::from(*idx) == view_index)
                    {
                        *existing = existing.saturating_add(weight);
                        *existing
                    } else if small_len < small_counts.len() {
                        small_counts[small_len] = (view_index as u16, weight);
                        small_len += 1;
                        weight
                    } else {
                        let mut counts = [0u32; RegisterMask::CAPACITY];
                        for &(idx, existing) in &small_counts {
                            counts[usize::from(idx)] = existing;
                        }
                        let next = counts[view_index].saturating_add(weight);
                        counts[view_index] = next;
                        overflow_counts = Some(counts);
                        next
                    };
                    let count_usize = count as usize;
                    if count_usize > max_guaranteed {
                        max_guaranteed = count_usize;
                        best_guaranteed_mask = RegisterMask::bit(view_index);
                    } else if count_usize == max_guaranteed {
                        best_guaranteed_mask.set(view_index);
                    }
                }
            } else if let Some(partner_domain) = affinity.partner_domain_index()
                && partner_domain != domain_index
                && state.active[partner_domain]
            {
                has_active_partner = true;
            }
        }
        if max_guaranteed > 0 {
            if best_guaranteed_mask.is_power_of_two() {
                return Some(RegisterViewId(best_guaranteed_mask.trailing_zeros() as u16));
            }
            search_mask = best_guaranteed_mask;
        }
        if let Some(view) = prepared.affinities.entry_view(domain_index)
            && search_mask.contains(usize::from(view.0))
        {
            return Some(view);
        }
        if has_active_partner {
            search_mask = narrow_by_partner_votes_mask(
                domain_index,
                search_mask,
                viable_masks,
                assigned_partner_mask,
                state,
                prepared,
            );
            if search_mask.is_power_of_two() {
                return Some(RegisterViewId(search_mask.trailing_zeros() as u16));
            }
        }
    }
    if !conflicts.has_affinity_neighbor(domain_index) {
        let narrowed = prepared.two_address.narrow_mask(
            domain_index,
            search_mask,
            viable_masks,
            state.active,
            state.homes,
            assigned_partner_mask,
        );
        return Some(prepared.consecutive.pick_best_from_mask(
            domain_index,
            narrowed,
            viable_masks,
            state.homes,
            state.domains,
            state.physical,
            choice,
        ));
    }
    let mut stolen_mask = RegisterMask::EMPTY;
    for (neighbor, pair) in conflicts.get_affinity_neighbors_with_pair(domain_index) {
        if !state.active[neighbor] {
            continue;
        }
        let neighbor_mask = viable_masks[neighbor];
        let common_mask = assigned_partner_mask[neighbor] & search_mask & neighbor_mask;
        if let Some(view) = prepared.affinities.entry_view(neighbor) {
            let view_index = usize::from(view.0);
            if !common_mask.contains(view_index)
                && (search_mask & neighbor_mask).contains(view_index)
                && conflicts
                    .conflict_mask(pair.reversed(), view)
                    .contains(view_index)
            {
                stolen_mask.set(view_index);
            }
        }
        if common_mask == RegisterMask::EMPTY {
            continue;
        }
        let neighbor_affinities = prepared.affinities.get_domain_affinities(neighbor);
        let rev_pair = pair.reversed();
        for affinity in neighbor_affinities {
            if let Some(view) = state
                .homes
                .get(affinity.partner.0 as usize)
                .copied()
                .flatten()
            {
                let view_index = usize::from(view.0);
                if common_mask.contains(view_index)
                    && conflicts.conflict_mask(rev_pair, view).contains(view_index)
                {
                    stolen_mask.set(view_index);
                }
            }
        }
    }
    let unstolen = search_mask & !stolen_mask;
    if unstolen != RegisterMask::EMPTY {
        let narrowed = prepared.two_address.narrow_mask(
            domain_index,
            unstolen,
            viable_masks,
            state.active,
            state.homes,
            assigned_partner_mask,
        );
        return Some(prepared.consecutive.pick_best_from_mask(
            domain_index,
            narrowed,
            viable_masks,
            state.homes,
            state.domains,
            state.physical,
            choice,
        ));
    }
    let mut stolen_by_view = [0u32; RegisterMask::CAPACITY];
    for (neighbor, pair) in conflicts.get_affinity_neighbors_with_pair(domain_index) {
        if !state.active[neighbor] {
            continue;
        }
        let neighbor_mask = viable_masks[neighbor];
        let common_mask = assigned_partner_mask[neighbor] & search_mask & neighbor_mask;
        if let Some(view) = prepared.affinities.entry_view(neighbor) {
            let view_index = usize::from(view.0);
            if !common_mask.contains(view_index)
                && (search_mask & neighbor_mask).contains(view_index)
                && conflicts
                    .conflict_mask(pair.reversed(), view)
                    .contains(view_index)
            {
                stolen_by_view[view_index] = stolen_by_view[view_index].saturating_add(1);
            }
        }
        if common_mask == RegisterMask::EMPTY {
            continue;
        }
        let neighbor_affinities = prepared.affinities.get_domain_affinities(neighbor);
        let rev_pair = pair.reversed();
        for affinity in neighbor_affinities {
            if let Some(view) = state
                .homes
                .get(affinity.partner.0 as usize)
                .copied()
                .flatten()
            {
                let view_index = usize::from(view.0);
                if common_mask.contains(view_index)
                    && conflicts.conflict_mask(rev_pair, view).contains(view_index)
                {
                    stolen_by_view[view_index] =
                        stolen_by_view[view_index].saturating_add(u32::from(affinity.weight));
                }
            }
        }
    }
    let mut best_stolen = u32::MAX;
    let mut best_stolen_mask = RegisterMask::EMPTY;
    for bit in search_mask.iter_ones() {
        let stolen = stolen_by_view[usize::from(bit)];
        if stolen < best_stolen {
            best_stolen = stolen;
            best_stolen_mask = RegisterMask::bit(usize::from(bit));
        } else if stolen == best_stolen {
            best_stolen_mask.set(usize::from(bit));
        }
    }
    let narrowed = prepared.two_address.narrow_mask(
        domain_index,
        best_stolen_mask,
        viable_masks,
        state.active,
        state.homes,
        assigned_partner_mask,
    );
    Some(prepared.consecutive.pick_best_from_mask(
        domain_index,
        narrowed,
        viable_masks,
        state.homes,
        state.domains,
        state.physical,
        choice,
    ))
}

struct ConsecutiveTupleDomains {
    count: u8,
    domains: [Option<usize>; 4],
    registers: [VirtualRegisterId; 4],
}

#[derive(Clone, Copy)]
struct DomainConsecutiveRef {
    tuple_index: u32,
    slot: u8,
}

#[derive(Default)]
struct PreparedConsecutiveTuples {
    tuples: Vec<ConsecutiveTupleDomains>,
    offsets: Vec<u32>,
    entries: Vec<DomainConsecutiveRef>,
    cursors: Vec<u32>,
}

impl PreparedConsecutiveTuples {
    #[cfg_attr(not(test), allow(dead_code))]
    fn new(
        domain_count: usize,
        domain_of: &[u32],
        raw_tuples: &[ConsecutiveRegisterTuple],
    ) -> Self {
        let mut prepared = Self::default();
        prepared.reset(domain_count, domain_of, raw_tuples);
        prepared
    }

    fn reset(
        &mut self,
        domain_count: usize,
        domain_of: &[u32],
        raw_tuples: &[ConsecutiveRegisterTuple],
    ) {
        self.tuples.clear();
        self.offsets.clear();
        self.entries.clear();
        self.cursors.clear();
        if raw_tuples.is_empty() {
            return;
        }
        let lookup = |id: VirtualRegisterId| -> Option<usize> {
            domain_of
                .get(id.0 as usize)
                .copied()
                .filter(|&d| d != u32::MAX)
                .map(|d| d as usize)
        };
        self.tuples.reserve(raw_tuples.len());
        self.offsets.resize(domain_count + 1, 0);
        for t in raw_tuples {
            let count = usize::from(t.count).min(4);
            let mut doms = [None; 4];
            let mut any_valid = false;
            for i in 0..count {
                doms[i] = lookup(t.registers[i]);
                if doms[i].is_some() {
                    any_valid = true;
                }
            }
            if !any_valid {
                continue;
            }
            for &d in &doms[..count] {
                if let Some(d) = d {
                    self.offsets[d + 1] += 1;
                }
            }
            self.tuples.push(ConsecutiveTupleDomains {
                count: count as u8,
                domains: doms,
                registers: t.registers,
            });
        }
        if self.tuples.is_empty() {
            self.offsets.clear();
            return;
        }
        for i in 0..domain_count {
            self.offsets[i + 1] += self.offsets[i];
        }
        self.cursors
            .extend_from_slice(&self.offsets[..domain_count]);
        self.entries.resize(
            self.offsets[domain_count] as usize,
            DomainConsecutiveRef {
                tuple_index: 0,
                slot: 0,
            },
        );
        for (ti, t) in self.tuples.iter().enumerate() {
            for (slot, &dom) in t.domains.iter().enumerate().take(usize::from(t.count)) {
                if let Some(d) = dom {
                    let c = &mut self.cursors[d];
                    self.entries[*c as usize] = DomainConsecutiveRef {
                        tuple_index: ti as u32,
                        slot: slot as u8,
                    };
                    *c += 1;
                }
            }
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    fn get(&self, domain: usize) -> &[DomainConsecutiveRef] {
        if self.entries.is_empty() {
            return &[];
        }
        let start = self.offsets[domain] as usize;
        let end = self.offsets[domain + 1] as usize;
        &self.entries[start..end]
    }

    fn pick_best_from_mask(
        &self,
        domain_index: usize,
        mask: RegisterMask,
        viable_masks: &[RegisterMask],
        homes: &[Option<RegisterViewId>],
        domains: &[AllocationDomain<'_>],
        physical: &ValidatedPhysicalRegisterModel,
        choice: ViewChoice<'_>,
    ) -> RegisterViewId {
        let default_view = choice.pick(mask);
        let refs = self.get(domain_index);
        if refs.is_empty() || mask.is_power_of_two() {
            return default_view;
        }
        let Some(class_views) = physical
            .model()
            .class(domains[domain_index].leader_member.class)
            .map(|c| c.views.as_slice())
        else {
            return default_view;
        };
        let mut best_view = default_view;
        let mut best_score = (0usize, 0usize);
        for (pos, &view) in class_views.iter().enumerate() {
            if !mask.contains(usize::from(view.0)) {
                continue;
            }
            let mut matched = 0usize;
            let mut feasible = 0usize;
            for r in refs {
                let tuple = &self.tuples[r.tuple_index as usize];
                let my_slot = usize::from(r.slot);
                let mut all_ok = true;
                let mut tuple_matched = 0usize;
                for other_slot in 0..usize::from(tuple.count) {
                    if other_slot == my_slot {
                        continue;
                    }
                    let target_pos = pos as isize + (other_slot as isize - my_slot as isize);
                    let Some(&target_view) = usize::try_from(target_pos)
                        .ok()
                        .and_then(|tp| class_views.get(tp))
                    else {
                        all_ok = false;
                        continue;
                    };
                    let other_reg = tuple.registers[other_slot];
                    if let Some(other_home) = homes.get(other_reg.0 as usize).copied().flatten() {
                        if other_home == target_view {
                            tuple_matched += 1;
                        } else {
                            all_ok = false;
                        }
                    } else if let Some(other_dom) = tuple.domains[other_slot]
                        && !viable_masks[other_dom].contains(usize::from(target_view.0))
                    {
                        all_ok = false;
                    }
                }
                matched += tuple_matched;
                if all_ok {
                    feasible += 1;
                }
            }
            let score = (matched, feasible);
            if score > best_score || (score > (0, 0) && score == best_score && view < best_view) {
                best_score = score;
                best_view = view;
            }
        }
        best_view
    }

    fn score_view_slice(
        &self,
        domain_index: usize,
        view: RegisterViewId,
        viable: &ViableViewPool,
        homes: &[Option<RegisterViewId>],
        domains: &[AllocationDomain<'_>],
        physical: &ValidatedPhysicalRegisterModel,
    ) -> (usize, usize) {
        let refs = self.get(domain_index);
        if refs.is_empty() {
            return (0, 0);
        }
        let Some(class_views) = physical
            .model()
            .class(domains[domain_index].leader_member.class)
            .map(|c| c.views.as_slice())
        else {
            return (0, 0);
        };
        let Some(pos) = class_views.iter().position(|&v| v == view) else {
            return (0, 0);
        };
        let mut matched = 0usize;
        let mut feasible = 0usize;
        for r in refs {
            let tuple = &self.tuples[r.tuple_index as usize];
            let my_slot = usize::from(r.slot);
            let mut all_ok = true;
            let mut tuple_matched = 0usize;
            for other_slot in 0..usize::from(tuple.count) {
                if other_slot == my_slot {
                    continue;
                }
                let target_pos = pos as isize + (other_slot as isize - my_slot as isize);
                let Some(&target_view) = usize::try_from(target_pos)
                    .ok()
                    .and_then(|tp| class_views.get(tp))
                else {
                    all_ok = false;
                    continue;
                };
                let other_reg = tuple.registers[other_slot];
                if let Some(other_home) = homes.get(other_reg.0 as usize).copied().flatten() {
                    if other_home == target_view {
                        tuple_matched += 1;
                    } else {
                        all_ok = false;
                    }
                } else if let Some(other_dom) = tuple.domains[other_slot]
                    && viable.views(other_dom).binary_search(&target_view).is_err()
                {
                    all_ok = false;
                }
            }
            matched += tuple_matched;
            if all_ok {
                feasible += 1;
            }
        }
        (matched, feasible)
    }
}

fn narrow_by_partner_votes_mask(
    domain_index: usize,
    search_mask: RegisterMask,
    viable_masks: &[RegisterMask],
    assigned_partner_mask: &[RegisterMask],
    state: &PlacementReadState<'_>,
    prepared: &PreparedPlacementTables<'_>,
) -> RegisterMask {
    let domain_affinities = prepared.affinities.get_domain_affinities(domain_index);
    const INLINE_PARTNERS: usize = 16;
    let mut inline_partners = [(0usize, 0usize); INLINE_PARTNERS];
    let mut inline_len = 0usize;
    let mut spill_partners = Vec::<(usize, usize)>::new();
    for affinity in domain_affinities {
        let Some(partner_domain) = affinity.partner_domain_index() else {
            continue;
        };
        if partner_domain != domain_index
            && state.active[partner_domain]
            && !prepared.conflicts.constrained(partner_domain, domain_index)
        {
            let w = usize::from(affinity.weight);
            if spill_partners.is_empty() {
                if let Some((_, pending)) = inline_partners[..inline_len]
                    .iter_mut()
                    .find(|(d, _)| *d == partner_domain)
                {
                    *pending += w;
                } else if inline_len < INLINE_PARTNERS {
                    inline_partners[inline_len] = (partner_domain, w);
                    inline_len += 1;
                } else {
                    spill_partners.reserve(INLINE_PARTNERS + 4);
                    spill_partners.extend_from_slice(&inline_partners);
                    spill_partners.push((partner_domain, w));
                }
            } else if let Some((_, pending)) = spill_partners
                .iter_mut()
                .find(|(d, _)| *d == partner_domain)
            {
                *pending += w;
            } else {
                spill_partners.push((partner_domain, w));
            }
        }
    }
    let partners: &[(usize, usize)] = if spill_partners.is_empty() {
        &inline_partners[..inline_len]
    } else {
        &spill_partners
    };
    if partners.is_empty() {
        return search_mask;
    }
    let single_partner = partners.len() == 1;
    let mut best_votes_mask = search_mask;
    let mut max_votes = 0usize;
    let mut vote_counts: Option<[u32; RegisterMask::CAPACITY]> = None;
    for &(partner_domain, pending) in partners {
        let v_mask = viable_masks[partner_domain];
        let candidate_v_mask = v_mask & search_mask;
        if candidate_v_mask == RegisterMask::EMPTY {
            continue;
        }
        let assigned_in_v = assigned_partner_mask[partner_domain] & v_mask;
        let mut assigned_mask = RegisterMask::EMPTY;
        let mut peak = 0usize;
        let mut small_assigned = [(0u16, 0u32); 8];
        let mut small_len = 0usize;
        let mut overflow_assigned: Option<[u32; RegisterMask::CAPACITY]> = None;
        if assigned_in_v != RegisterMask::EMPTY {
            for affinity in prepared.affinities.get_domain_affinities(partner_domain) {
                if let Some(home) = state
                    .homes
                    .get(affinity.partner.0 as usize)
                    .copied()
                    .flatten()
                {
                    let view_index = usize::from(home.0);
                    if assigned_in_v.contains(view_index) {
                        let weight = u32::from(affinity.weight);
                        let count = if let Some(counts) = overflow_assigned.as_mut() {
                            let next = if assigned_mask.contains(view_index) {
                                counts[view_index].saturating_add(weight)
                            } else {
                                assigned_mask.set(view_index);
                                weight
                            };
                            counts[view_index] = next;
                            next
                        } else if assigned_mask.contains(view_index) {
                            let (_, existing) = small_assigned[..small_len]
                                .iter_mut()
                                .find(|(idx, _)| usize::from(*idx) == view_index)
                                .expect("assigned_mask bit recorded in small_assigned");
                            *existing = existing.saturating_add(weight);
                            *existing
                        } else if small_len < small_assigned.len() {
                            assigned_mask.set(view_index);
                            small_assigned[small_len] = (view_index as u16, weight);
                            small_len += 1;
                            weight
                        } else {
                            let mut counts = [0u32; RegisterMask::CAPACITY];
                            for &(idx, existing) in &small_assigned {
                                counts[usize::from(idx)] = existing;
                            }
                            assigned_mask.set(view_index);
                            counts[view_index] = weight;
                            overflow_assigned = Some(counts);
                            weight
                        };
                        let count_usize = count as usize;
                        if count_usize > peak {
                            peak = count_usize;
                        }
                    }
                }
            }
        }
        let assigned_count_of = |view_index: usize| -> usize {
            if let Some(counts) = overflow_assigned.as_ref() {
                counts[view_index] as usize
            } else {
                small_assigned[..small_len]
                    .iter()
                    .find_map(|&(idx, count)| (usize::from(idx) == view_index).then_some(count))
                    .unwrap_or(0) as usize
            }
        };
        if single_partner {
            if peak == 0 {
                return candidate_v_mask;
            }
            let mut best_gain = 0usize;
            let mut best_mask = RegisterMask::EMPTY;
            for bit in (assigned_mask & candidate_v_mask).iter_ones() {
                let bit_mask = RegisterMask::bit(usize::from(bit));
                let count = assigned_count_of(usize::from(bit));
                let gain = (count + pending).saturating_sub(peak);
                if gain > best_gain {
                    best_gain = gain;
                    best_mask = bit_mask;
                } else if gain == best_gain && gain > 0 {
                    best_mask |= bit_mask;
                }
            }
            if best_gain > 0 {
                return best_mask;
            }
            return if pending > peak {
                candidate_v_mask
            } else {
                search_mask
            };
        }
        let votes = vote_counts.get_or_insert([0u32; RegisterMask::CAPACITY]);
        let base_gain = pending.saturating_sub(peak);
        let assigned_in_candidates = assigned_mask & candidate_v_mask;
        for bit in assigned_in_candidates.iter_ones() {
            let bit_mask = RegisterMask::bit(usize::from(bit));
            let count = assigned_count_of(usize::from(bit));
            let gain = (count + pending).saturating_sub(peak);
            if gain == 0 {
                continue;
            }
            let idx = usize::from(bit);
            let total = votes[idx] as usize + gain;
            votes[idx] = total.min(u32::MAX as usize) as u32;
            if total > max_votes {
                max_votes = total;
                best_votes_mask = bit_mask;
            } else if total == max_votes {
                best_votes_mask |= bit_mask;
            }
        }
        if base_gain > 0 {
            for bit in (candidate_v_mask & !assigned_in_candidates).iter_ones() {
                let bit_mask = RegisterMask::bit(usize::from(bit));
                let idx = usize::from(bit);
                let total = votes[idx] as usize + base_gain;
                votes[idx] = total.min(u32::MAX as usize) as u32;
                if total > max_votes {
                    max_votes = total;
                    best_votes_mask = bit_mask;
                } else if total == max_votes {
                    best_votes_mask |= bit_mask;
                }
            }
        }
    }
    best_votes_mask
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use register_homes::VirtualRegisterAllocationLegality;
    use selected_instructions::{
        CopyAffinity, FunctionLiveRanges, SelectedBlockId, SelectedInstructionId,
        VirtualInterference, VirtualRegisterId,
    };
    use semantic_vocabulary::MachineId;
    use target::NativeTarget;

    fn copy(id: u32, source: u32, destination: u32) -> CopyAffinity {
        CopyAffinity {
            block: SelectedBlockId(0),
            instruction: SelectedInstructionId(id),
            source: VirtualRegisterId(source),
            destination: VirtualRegisterId(destination),
        }
    }

    fn setup_domains<'a>(
        leg: &'a [VirtualRegisterAllocationLegality],
        masks: &[RegisterMask],
    ) -> Vec<AllocationDomain<'a>> {
        leg.iter()
            .zip(masks)
            .map(|(register, &candidates_mask)| AllocationDomain {
                leader_member: register,
                extra_members: Vec::new(),
                first_point: LiveRangePoint(0),
                candidates_mask,
                candidates: Vec::new(),
            })
            .collect()
    }

    #[test]
    fn full_view_count_sorts_after_smaller_domains() {
        for count in [0, 1, 127, 128, 255] {
            assert!(u64::pack(count, 0, 0) < u64::pack(256, 1, 0));
            assert!(u128::pack(count, 0, 0) < u128::pack(256, 1, 0));
        }
    }

    #[test]
    fn x86_high_evex_copy_group_coalesces_into_the_only_shared_view() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let physical = environment.physical();
        let find_view = |name: &str| {
            physical
                .model()
                .views
                .iter()
                .find(|view| view.name == name)
                .unwrap()
        };
        let first = find_view("xmm31");
        let second = find_view("xmm30");
        assert!(first.id.0 >= 128 && second.id.0 >= 128);
        let legality = [0, 1].map(|register| VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(register),
            class: first.class,
            spans: register_homes::LegalitySpanSlice::EMPTY,
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        });
        let shared = RegisterMask::bit(usize::from(first.id.0));
        let domains = setup_domains(
            &legality,
            &[shared, shared | RegisterMask::bit(usize::from(second.id.0))],
        );
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: vec![copy(0, 0, 1)],
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let domain_of = [0, 1];
        let copies = PreparedAffinities::new(2, &domain_of, &ranges.copy_affinities);
        let conflicts =
            PreparedConflicts::new(0, &domains, &domain_of, &ranges, physical, &copies).unwrap();
        assert!(conflicts.uses_bitmasks());
        let preference =
            PreservationPreference::with_avoided_views(physical, RegisterMask::EMPTY, &[]);
        let mut colors = [first.id, second.id];
        recolor::exchange::refine(&domains, &conflicts, &copies, &preference, &mut colors, 128);
        assert_eq!(colors, [first.id, first.id]);
    }

    #[test]
    fn two_hop_copy_chain_coalesces_into_higher_assigned_target() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .views
            .iter()
            .filter(|v| v.class == env.physical().model().views[0].class)
            .take(8)
            .map(|v| v.id)
            .collect();
        let low = gpr_views[0];
        let high = gpr_views[5];
        let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        });
        let class = env.physical().model().views[0].class;

        // v0 = assigned target (high), v1 = producer (being placed), v2 = active bridge
        // Chain: v1 -> v2 -> v0.
        let leg: Vec<_> = (0..3)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [RegisterMask::bit(usize::from(high.0)), all_mask, all_mask];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: vec![copy(0, 1, 2), copy(1, 2, 0)],
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();

        let active = [false, false, true];
        let homes = [Some(high), None, None];
        let assigned_partner_mask = [
            RegisterMask::EMPTY,
            RegisterMask::EMPTY,
            RegisterMask::bit(usize::from(high.0)),
        ];
        let viable = ViableViewPool::from_domains(&domains);

        let empty_two_addr = PreparedTwoAddressPreferences::empty();
        let read_state = PlacementReadState {
            domains: &domains,
            active: &active,
            homes: &homes,
            physical: env.physical(),
        };
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &empty_two_addr,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };
        assert_ne!(low, high);
        let mask_choice = preferred_view_mask(
            1,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        );
        let fallback_choice =
            preferred_view(1, &viable, &read_state, &prepared, ViewChoice::neutral());
        assert_eq!(mask_choice, Some(high));
        assert_eq!(fallback_choice, Some(high));
    }

    #[test]
    fn multi_partner_votes_prefer_net_gain_view_over_zero_gain_lower_view() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let class = env.physical().model().views[0].class;
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .views
            .iter()
            .filter(|v| v.class == class)
            .take(8)
            .map(|v| v.id)
            .collect();
        let high = gpr_views[5];
        let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        });

        // v0 = assigned (high), v1 = being placed, v2 = active partner linked to v0,
        // v3 = active partner with no assigned partners (peak == 0).
        let leg: Vec<_> = (0..4)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [
            RegisterMask::bit(usize::from(high.0)),
            all_mask,
            all_mask,
            all_mask,
        ];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2, 3];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: vec![copy(0, 1, 2), copy(1, 2, 0), copy(2, 1, 3)],
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();

        let active = [false, false, true, true];
        let homes = [Some(high), None, None, None];
        let assigned_partner_mask = [
            RegisterMask::EMPTY,
            RegisterMask::EMPTY,
            RegisterMask::bit(usize::from(high.0)),
            RegisterMask::EMPTY,
        ];
        let viable = ViableViewPool::from_domains(&domains);

        let empty_two_addr = PreparedTwoAddressPreferences::empty();
        let read_state = PlacementReadState {
            domains: &domains,
            active: &active,
            homes: &homes,
            physical: env.physical(),
        };
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &empty_two_addr,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };
        let mask_choice = preferred_view_mask(
            1,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        );
        let fallback_choice =
            preferred_view(1, &viable, &read_state, &prepared, ViewChoice::neutral());
        assert_eq!(mask_choice, Some(high));
        assert_eq!(fallback_choice, Some(high));
    }

    #[test]
    fn unreachable_partner_peak_preserves_neighbor_affinity_avoidance() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let class = env.physical().model().views[0].class;
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .views
            .iter()
            .filter(|v| v.class == class)
            .take(8)
            .map(|v| v.id)
            .collect();
        let low = gpr_views[0];
        let next = gpr_views[1];
        let high = gpr_views[5];
        let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        });
        let without_high = all_mask & !RegisterMask::bit(usize::from(high.0));

        // v0 = assigned (high), v1 = being placed (cannot use high), v2 = active partner linked
        // to v0, v3 = active neighbor interfering with v1 and linked to v4 = assigned (low).
        // Because v1 cannot join high, zero-net-gain views (< high) must not narrow away next,
        // so stolen-affinity avoidance steers v1 away from low to next.
        let leg: Vec<_> = (0..5)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [
            RegisterMask::bit(usize::from(high.0)),
            without_high,
            all_mask,
            all_mask,
            RegisterMask::bit(usize::from(low.0)),
        ];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2, 3, 4];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: vec![VirtualInterference {
                lower: VirtualRegisterId(1),
                higher: VirtualRegisterId(3),
            }]
            .into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: vec![copy(0, 1, 2), copy(1, 2, 0), copy(2, 3, 4)],
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();

        let active = [false, false, true, true, false];
        let homes = [Some(high), None, None, None, Some(low)];
        let assigned_partner_mask = [
            RegisterMask::EMPTY,
            RegisterMask::EMPTY,
            RegisterMask::bit(usize::from(high.0)),
            RegisterMask::bit(usize::from(low.0)),
            RegisterMask::EMPTY,
        ];
        let empty_two_addr = PreparedTwoAddressPreferences::empty();
        let read_state = PlacementReadState {
            domains: &domains,
            active: &active,
            homes: &homes,
            physical: env.physical(),
        };
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &empty_two_addr,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };
        assert!(conflicts.uses_bitmasks());
        let mask_choice = preferred_view_mask(
            1,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        );
        assert_eq!(mask_choice, Some(next));
    }

    #[test]
    fn consecutive_tuple_steers_slot3_to_v3_and_partners_to_v0_v1_v2() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let vec_class = env
            .constraint(env.selected_keys().packed_add_i16x8_reg.unwrap())
            .unwrap()
            .operands[2]
            .class;
        let vec_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .class(vec_class)
            .unwrap()
            .views
            .iter()
            .take(8)
            .copied()
            .collect();
        let all_mask = vec_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        });
        let leg: Vec<_> = (0..4)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class: vec_class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [all_mask; 4];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2, 3];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: vec![ConsecutiveRegisterTuple {
                count: 4,
                registers: [
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                ],
            }],
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();
        let active = [true, true, true, false];
        let mut homes = [None, None, None, None];
        let assigned_partner_mask = [RegisterMask::EMPTY; 4];

        let empty_two_addr = PreparedTwoAddressPreferences::empty();
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &empty_two_addr,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };
        // Placing slot 3 (e.g. loop-invariant alpha) first must prefer vec_views[3]
        // so slots 0..2 can take vec_views[0..3] with zero st4 register moves.
        let slot3 = preferred_view_mask(
            3,
            &masks,
            &assigned_partner_mask,
            &PlacementReadState {
                domains: &domains,
                active: &active,
                homes: &homes,
                physical: env.physical(),
            },
            &prepared,
            ViewChoice::neutral(),
        );
        assert_eq!(slot3, Some(vec_views[3]));
        homes[3] = slot3;

        // Placing slot 0 next must match vec_views[0] (slot3 - 3).
        let slot0 = preferred_view_mask(
            0,
            &masks,
            &assigned_partner_mask,
            &PlacementReadState {
                domains: &domains,
                active: &[false, true, true, false],
                homes: &homes,
                physical: env.physical(),
            },
            &prepared,
            ViewChoice::neutral(),
        );
        assert_eq!(slot0, Some(vec_views[0]));
    }

    fn synthetic_selected_function(
        instructions: Vec<selected_instructions::SelectedInstruction>,
    ) -> SelectedFunction {
        use selected_instructions::{
            SelectedBlock, SelectedBlockOrigin, SelectedFunctionContracts, SelectedInstruction,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
        };
        let block = SelectedBlockId(0);
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: vec![],
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                virtual_registers: vec![],
                boundary_settlements: vec![],
            }),
            entry_block: block,
            blocks: vec![SelectedBlock {
                id: block,
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(999),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: register_model::RegisterConstraintKey::instruction(0),
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                },
            }]
            .into(),
        }
    }

    fn synthetic_inst(
        id: u32,
        kind: selected_instructions::SelectedInstructionKind,
        class: register_model::RegisterClassId,
        uses: &[u32],
        def: u32,
    ) -> selected_instructions::SelectedInstruction {
        use register_model::RegisterOperandAccess;
        use selected_instructions::{
            SelectedInstruction, SelectedInstructionProvenance, SelectedOperand,
        };
        let mut operands = Vec::with_capacity(uses.len() + 1);
        for (idx, &v) in uses.iter().enumerate() {
            operands.push(SelectedOperand {
                operand: idx as u16,
                virtual_register: VirtualRegisterId(v),
                access: RegisterOperandAccess::Use,
                class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            });
        }
        operands.push(SelectedOperand {
            operand: uses.len() as u16,
            virtual_register: VirtualRegisterId(def),
            access: RegisterOperandAccess::Def,
            class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        });
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: register_model::RegisterConstraintKey::instruction(0),
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn x86_two_address_scalar_float_prefers_lhs_and_avoids_rhs_through_copy_affinity() {
        use selected_instructions::{
            IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, SelectedInstructionKind,
        };
        use semantic_vocabulary::IeeeFloatFormat;

        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let fp_class = env
            .constraint(env.selected_keys().scalar_float_binary_reg.unwrap())
            .unwrap()
            .operands[0]
            .class;
        let fp_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .class(fp_class)
            .unwrap()
            .views
            .iter()
            .take(4)
            .copied()
            .collect();
        let (xmm0, xmm1) = (fp_views[0], fp_views[1]);
        let all_mask = fp_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        });

        // v0 = c (lhs of mul), v1 = v (rhs of mul), v2 = t1 = c * v,
        // v3 = x_old (lhs of add), v4 = t2 = x_old + t1, v5 = call_arg (fixed xmm0).
        // CopyFloat64(v4 -> v5) binds v4's copy-affinity target to xmm0.
        let leg: Vec<_> = (0..6)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class: fp_class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [
            all_mask,
            all_mask,
            all_mask,
            all_mask,
            all_mask,
            RegisterMask::bit(usize::from(xmm0.0)),
        ];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2, 3, 4, 5];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: vec![
                VirtualInterference {
                    lower: VirtualRegisterId(0),
                    higher: VirtualRegisterId(1),
                },
                VirtualInterference {
                    lower: VirtualRegisterId(2),
                    higher: VirtualRegisterId(3),
                },
            ]
            .into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: vec![copy(2, 4, 5)],
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let mul_form = IeeeFloatArithmeticForm {
            format: IeeeFloatFormat::Binary64,
            operation: IeeeFloatArithmeticOperation::Multiply,
        };
        let add_form = IeeeFloatArithmeticForm {
            format: IeeeFloatFormat::Binary64,
            operation: IeeeFloatArithmeticOperation::Add,
        };
        let selected = synthetic_selected_function(vec![
            synthetic_inst(
                0,
                SelectedInstructionKind::ScalarFloatBinaryReg { form: mul_form },
                fp_class,
                &[0, 1],
                2,
            ),
            synthetic_inst(
                1,
                SelectedInstructionKind::ScalarFloatBinaryReg { form: add_form },
                fp_class,
                &[3, 2],
                4,
            ),
        ]);
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();
        let two_address = PreparedTwoAddressPreferences::new(
            env.physical().model().architecture,
            domains.len(),
            &domain_of,
            Some(&selected),
            &conflicts,
        );
        let viable = ViableViewPool::from_domains(&domains);
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &two_address,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };

        // v5 (call_arg) is already assigned xmm0; v4 has CopyAffinity to v5.
        let mut homes = [None, None, None, None, None, Some(xmm0)];
        let assigned_partner_mask = [
            RegisterMask::EMPTY,
            RegisterMask::EMPTY,
            RegisterMask::EMPTY,
            RegisterMask::EMPTY,
            RegisterMask::bit(usize::from(xmm0.0)),
            RegisterMask::EMPTY,
        ];

        // Placing v0 (c) first: v2 avoids v4's target xmm0, so v0 steers to xmm1.
        let active_v0 = [false, true, true, true, true, false];
        let state_v0 = PlacementReadState {
            domains: &domains,
            active: &active_v0,
            homes: &homes,
            physical: env.physical(),
        };
        let v0_mask = preferred_view_mask(
            0,
            &masks,
            &assigned_partner_mask,
            &state_v0,
            &prepared,
            ViewChoice::neutral(),
        );
        let v0_slice = preferred_view(0, &viable, &state_v0, &prepared, ViewChoice::neutral());
        assert_eq!(v0_mask, Some(xmm1));
        assert_eq!(v0_slice, Some(xmm1));
        homes[0] = v0_mask;

        // Placing v2 (t1): prefers v0 (xmm1) and avoids v4's copy target (xmm0) -> xmm1.
        let active_v2 = [false, true, false, true, true, false];
        let state_v2 = PlacementReadState {
            domains: &domains,
            active: &active_v2,
            homes: &homes,
            physical: env.physical(),
        };
        let v2_mask = preferred_view_mask(
            2,
            &masks,
            &assigned_partner_mask,
            &state_v2,
            &prepared,
            ViewChoice::neutral(),
        );
        let v2_slice = preferred_view(2, &viable, &state_v2, &prepared, ViewChoice::neutral());
        assert_eq!(v2_mask, Some(xmm1));
        assert_eq!(v2_slice, Some(xmm1));
        homes[2] = v2_mask;

        // Placing v3 (x_old): prefers v4's copy target (xmm0) -> xmm0 (0 movapds on addsd).
        let active_v3 = [false, true, false, false, true, false];
        let state_v3 = PlacementReadState {
            domains: &domains,
            active: &active_v3,
            homes: &homes,
            physical: env.physical(),
        };
        let v3_mask = preferred_view_mask(
            3,
            &masks,
            &assigned_partner_mask,
            &state_v3,
            &prepared,
            ViewChoice::neutral(),
        );
        let v3_slice = preferred_view(3, &viable, &state_v3, &prepared, ViewChoice::neutral());
        assert_eq!(v3_mask, Some(xmm0));
        assert_eq!(v3_slice, Some(xmm0));
    }

    #[test]
    fn x86_select_i64_coalesces_dst_with_when_false_or_when_true() {
        use selected_instructions::{SelectI64Condition, SelectedInstructionKind};

        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let gpr_class = env.physical().model().views[0].class;
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .class(gpr_class)
            .unwrap()
            .views
            .iter()
            .take(4)
            .copied()
            .collect();
        let (r1, r2) = (gpr_views[1], gpr_views[2]);
        let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        });

        // v0 (when_true), v1 (when_false) -> SelectI64 -> v2 (dst): v1 = r2 -> v2 picks r2.
        // v3 (when_true), v4 (when_false) -> SelectI64 -> v5 (dst): v3 = r1 (v4 unassigned) -> v5 picks r1.
        let leg: Vec<_> = (0..6)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class: gpr_class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [all_mask; 6];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2, 3, 4, 5];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let selected = synthetic_selected_function(vec![
            synthetic_inst(
                0,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::NotEqual,
                },
                gpr_class,
                &[0, 1],
                2,
            ),
            synthetic_inst(
                1,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64LessThan,
                },
                gpr_class,
                &[3, 4],
                5,
            ),
        ]);
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();
        let two_address = PreparedTwoAddressPreferences::new(
            env.physical().model().architecture,
            domains.len(),
            &domain_of,
            Some(&selected),
            &conflicts,
        );
        let assigned_partner_mask = [RegisterMask::EMPTY; 6];
        let homes = [None, Some(r2), None, Some(r1), None, None];
        let active = [true, false, false, false, true, false];
        let read_state = PlacementReadState {
            domains: &domains,
            active: &active,
            homes: &homes,
            physical: env.physical(),
        };
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &two_address,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };
        assert_eq!(
            preferred_view_mask(
                2,
                &masks,
                &assigned_partner_mask,
                &read_state,
                &prepared,
                ViewChoice::neutral(),
            ),
            Some(r2)
        );
        assert_eq!(
            preferred_view_mask(
                5,
                &masks,
                &assigned_partner_mask,
                &read_state,
                &prepared,
                ViewChoice::neutral(),
            ),
            Some(r1)
        );
    }

    #[test]
    fn x86_two_address_integer_ops_match_commutative_avoid_sub_rhs_and_skip_interfering() {
        use selected_instructions::SelectedInstructionKind;

        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let gpr_class = env.physical().model().views[0].class;
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .class(gpr_class)
            .unwrap()
            .views
            .iter()
            .take(4)
            .copied()
            .collect();
        let (r0, r1, r2) = (gpr_views[0], gpr_views[1], gpr_views[2]);
        let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        });

        // v0, v1 -> BitwiseOrI64 -> v2 (commutative: v1 assigned r2 => v2 picks r2)
        // v3, v4 -> WrappingSubtractI64 -> v5 (non-commutative: v4 assigned r0 => v5 avoids r0, picks r1)
        // v6, v7 -> WrappingSubtractI64 -> v8 (v6 interferes with v8 => prefer(v6, v8) dropped)
        let leg: Vec<_> = (0..9)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class: gpr_class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [all_mask; 9];
        let domains = setup_domains(&leg, &masks);
        let domain_of = [0u32, 1, 2, 3, 4, 5, 6, 7, 8];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: vec![VirtualInterference {
                lower: VirtualRegisterId(6),
                higher: VirtualRegisterId(8),
            }]
            .into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let selected = synthetic_selected_function(vec![
            synthetic_inst(
                0,
                SelectedInstructionKind::BitwiseOrI64,
                gpr_class,
                &[0, 1],
                2,
            ),
            synthetic_inst(
                1,
                SelectedInstructionKind::WrappingSubtractI64,
                gpr_class,
                &[3, 4],
                5,
            ),
            synthetic_inst(
                2,
                SelectedInstructionKind::WrappingSubtractI64,
                gpr_class,
                &[6, 7],
                8,
            ),
        ]);
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();
        let two_address = PreparedTwoAddressPreferences::new(
            env.physical().model().architecture,
            domains.len(),
            &domain_of,
            Some(&selected),
            &conflicts,
        );
        let viable = ViableViewPool::from_domains(&domains);
        let assigned_partner_mask = [RegisterMask::EMPTY; 9];

        // Commutative BitwiseOrI64: v1 = r2 -> v2 picks r2.
        let homes = [
            None,
            Some(r2),
            None,
            None,
            Some(r0),
            None,
            Some(r2),
            None,
            None,
        ];
        let active = [true, false, false, true, false, false, false, true, false];
        let read_state = PlacementReadState {
            domains: &domains,
            active: &active,
            homes: &homes,
            physical: env.physical(),
        };
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &two_address,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };
        let or_mask = preferred_view_mask(
            2,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        );
        let or_slice = preferred_view(2, &viable, &read_state, &prepared, ViewChoice::neutral());
        assert_eq!(or_mask, Some(r2));
        assert_eq!(or_slice, Some(r2));

        // Non-commutative WrappingSubtractI64: v4 (rhs) = r0 -> v5 avoids r0, picks r1.
        let sub_mask = preferred_view_mask(
            5,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        );
        let sub_slice = preferred_view(5, &viable, &read_state, &prepared, ViewChoice::neutral());
        assert_eq!(sub_mask, Some(r1));
        assert_eq!(sub_slice, Some(r1));

        // Interfering lhs (v6 = r2, interferes with v8): prefer edge is filtered out,
        // so v8 defaults to r0 rather than scoring r2.
        let mut masks_no_r2 = masks;
        masks_no_r2[8] = all_mask;
        let intf_mask = preferred_view_mask(
            8,
            &masks_no_r2,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        );
        assert_eq!(intf_mask, Some(r0));
    }

    #[test]
    fn aarch64_mla_and_umlal_coalesce_accumulator_and_avoid_source_aliasing() {
        use selected_instructions::SelectedInstructionKind;

        let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
        let vec_class = env
            .physical()
            .model()
            .views
            .iter()
            .find(|v| v.name == "q0")
            .unwrap()
            .class;
        let views = &env.physical().model().class(vec_class).unwrap().views;
        let (v0, v1, v2) = (views[0], views[1], views[2]);
        let all_mask = RegisterMask::bit(usize::from(v0.0))
            | RegisterMask::bit(usize::from(v1.0))
            | RegisterMask::bit(usize::from(v2.0));
        // Case 1 (v0..v3): PackedWidenMulAddU8x8ToU16x8Reg(a=r0, b=r1, acc=r2, dst=r3).
        // `r2` (acc) is already assigned `v2`, `r0` (a) is assigned `v0`, `r1` (b) is assigned `v1`.
        // `r3` (dst) must coalesce with `acc` (`v2`).
        // Case 2 (v4..v7): PackedMulAddI16x8Reg(a=r4, b=r5, acc=r6, dst=r7) where `acc` interferes
        // with `dst` (`r6` live after mla), `r4` (a) is at `v0`, `r5` (b) is at `v1`.
        // `r7` (dst) must avoid `v0` and `v1` (which would force 2 `mov.16b` via `v31`) and pick `v2`.
        let leg: Vec<_> = (0..8)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class: vec_class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [all_mask; 8];
        let domains = setup_domains(&leg, &masks);
        let domain_of: Vec<u32> = (0..8).collect();
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
            architectural_units: Vec::new(),
            interference: vec![VirtualInterference {
                lower: VirtualRegisterId(6),
                higher: VirtualRegisterId(7),
            }]
            .into(),
        };
        let selected = synthetic_selected_function(vec![
            synthetic_inst(
                0,
                SelectedInstructionKind::PackedWidenMulAddU8x8ToU16x8Reg,
                vec_class,
                &[0, 1, 2],
                3,
            ),
            synthetic_inst(
                1,
                SelectedInstructionKind::PackedMulAddI16x8Reg,
                vec_class,
                &[4, 5, 6],
                7,
            ),
        ]);
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();
        let two_address = PreparedTwoAddressPreferences::new(
            env.physical().model().architecture,
            domains.len(),
            &domain_of,
            Some(&selected),
            &conflicts,
        );
        let viable = ViableViewPool::from_domains(&domains);
        let assigned_partner_mask = [RegisterMask::EMPTY; 8];
        let homes = [
            Some(v0),
            Some(v1),
            Some(v2),
            None,
            Some(v0),
            Some(v1),
            None,
            None,
        ];
        let active = [false, false, false, false, false, false, true, false];
        let read_state = PlacementReadState {
            domains: &domains,
            active: &active,
            homes: &homes,
            physical: env.physical(),
        };
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &two_address,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };

        // Case 1: `dst` (3) prefers `acc` (`v2`) over `a` (`v0`) and `b` (`v1`).
        assert_eq!(
            preferred_view_mask(
                3,
                &masks,
                &assigned_partner_mask,
                &read_state,
                &prepared,
                ViewChoice::neutral(),
            ),
            Some(v2)
        );
        assert_eq!(
            preferred_view(3, &viable, &read_state, &prepared, ViewChoice::neutral(),),
            Some(v2)
        );

        // Case 2: `acc` (6) interferes with `dst` (7); `dst` avoids `a` (`v0`) and `b` (`v1`), picking `v2`.
        assert_eq!(
            preferred_view_mask(
                7,
                &masks,
                &assigned_partner_mask,
                &read_state,
                &prepared,
                ViewChoice::neutral(),
            ),
            Some(v2)
        );
        assert_eq!(
            preferred_view(7, &viable, &read_state, &prepared, ViewChoice::neutral(),),
            Some(v2)
        );
    }

    #[test]
    fn aarch64_udot_and_sdot_add_coalesce_accumulator_and_avoid_source_aliasing() {
        let env = baseline_target_register_environment(NativeTarget::macos_arm64()).unwrap();
        let vec_class = env.physical().model().view_named("q0").unwrap().class;
        let views = &env.physical().model().class(vec_class).unwrap().views;
        let (v0, v1, v2) = (views[0], views[1], views[2]);
        let all_mask = RegisterMask::bit(usize::from(v0.0))
            | RegisterMask::bit(usize::from(v1.0))
            | RegisterMask::bit(usize::from(v2.0));
        let leg: Vec<_> = (0..8)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class: vec_class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [all_mask; 8];
        let domains = setup_domains(&leg, &masks);
        let domain_of: Vec<u32> = (0..8).collect();
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
            architectural_units: Vec::new(),
            interference: vec![VirtualInterference {
                lower: VirtualRegisterId(6),
                higher: VirtualRegisterId(7),
            }]
            .into(),
        };
        let selected = synthetic_selected_function(vec![
            synthetic_inst(
                0,
                selected_instructions::SelectedInstructionKind::PackedUdotAddU8x16ToU32x4Reg,
                vec_class,
                &[0, 1, 2],
                3,
            ),
            synthetic_inst(
                1,
                selected_instructions::SelectedInstructionKind::PackedSdotAddI8x16ToI32x4Reg,
                vec_class,
                &[4, 5, 6],
                7,
            ),
        ]);
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &ranges.consecutive_tuples);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();
        let two_address = PreparedTwoAddressPreferences::new(
            env.physical().model().architecture,
            domains.len(),
            &domain_of,
            Some(&selected),
            &conflicts,
        );
        let viable = ViableViewPool::from_domains(&domains);
        let assigned_partner_mask = [RegisterMask::EMPTY; 8];
        let homes = [
            Some(v0),
            Some(v1),
            Some(v2),
            None,
            Some(v0),
            Some(v1),
            None,
            None,
        ];
        let active = [false, false, false, false, false, false, true, false];
        let read_state = PlacementReadState {
            domains: &domains,
            active: &active,
            homes: &homes,
            physical: env.physical(),
        };
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &two_address,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };

        // udot_add: `dst` (3) coalesces with `acc` (`v2`).
        assert_eq!(
            preferred_view_mask(
                3,
                &masks,
                &assigned_partner_mask,
                &read_state,
                &prepared,
                ViewChoice::neutral(),
            ),
            Some(v2)
        );
        // sdot_add: `acc` (6) interferes with `dst` (7); `dst` avoids `a`/`b` (`v0`/`v1`) and picks `v2`.
        assert_eq!(
            preferred_view(7, &viable, &read_state, &prepared, ViewChoice::neutral(),),
            Some(v2)
        );
    }

    #[test]
    fn partner_votes_inline_spill_and_consecutive_unmapped_agree_with_fallback() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let class = env.physical().model().views[0].class;
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .views
            .iter()
            .filter(|v| v.class == class)
            .take(8)
            .map(|v| v.id)
            .collect();
        let target_a = gpr_views[4];
        let target_b = gpr_views[6];
        let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        });

        // 20 domains:
        // - d0: assigned target_a
        // - d1: assigned target_b
        // - d2: domain being placed
        // - d3..d20 (18 active partners > INLINE_PARTNERS=16):
        //     - d3..d10 (8 partners) have no assigned partners (peak == 0)
        //     - d11..d14 (4 partners) have affinity to d0 (target_a)
        //     - d15..d20 (6 partners) have affinity to d1 (target_b) -> target_b wins!
        let count = 21usize;
        let leg: Vec<_> = (0..count as u32)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let mut masks = vec![all_mask; count];
        masks[0] = RegisterMask::bit(usize::from(target_a.0));
        masks[1] = RegisterMask::bit(usize::from(target_b.0));
        let domains = setup_domains(&leg, &masks);
        let domain_of: Vec<u32> = (0..count as u32).collect();
        let mut copy_affinities = Vec::new();
        let mut cid = 0u32;
        for p in 3..count as u32 {
            copy_affinities.push(copy(cid, 2, p));
            cid += 1;
            if (11..15).contains(&p) {
                copy_affinities.push(copy(cid, p, 0));
                cid += 1;
            } else if p >= 15 {
                copy_affinities.push(copy(cid, p, 1));
                cid += 1;
            }
        }
        // Also verify unmapped consecutive tuples yield empty PreparedConsecutiveTuples.
        let unmapped_tuple = ConsecutiveRegisterTuple {
            count: 2,
            registers: [
                VirtualRegisterId(999),
                VirtualRegisterId(1000),
                VirtualRegisterId(0),
                VirtualRegisterId(0),
            ],
        };
        let consecutive =
            PreparedConsecutiveTuples::new(domains.len(), &domain_of, &[unmapped_tuple]);
        assert!(consecutive.is_empty());

        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities,
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();
        let empty_two_addr = PreparedTwoAddressPreferences::empty();

        let mut active = vec![true; count];
        active[0] = false;
        active[1] = false;
        active[2] = false;
        let mut homes = vec![None; count];
        homes[0] = Some(target_a);
        homes[1] = Some(target_b);
        let mut assigned_partner_mask = vec![RegisterMask::EMPTY; count];
        assigned_partner_mask[11..15].fill(RegisterMask::bit(usize::from(target_a.0)));
        assigned_partner_mask[15..].fill(RegisterMask::bit(usize::from(target_b.0)));
        let viable = ViableViewPool::from_domains(&domains);
        let read_state = PlacementReadState {
            domains: &domains,
            active: &active,
            homes: &homes,
            physical: env.physical(),
        };
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &empty_two_addr,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };

        let mask_choice = preferred_view_mask(
            2,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        );
        let fallback_choice =
            preferred_view(2, &viable, &read_state, &prepared, ViewChoice::neutral());
        assert_eq!(mask_choice, Some(target_b));
        assert_eq!(fallback_choice, Some(target_b));

        // Verify empty-domain fast return in compute_function.
        let empty_leg = FunctionAllocationLegality {
            machine: MachineId::new(1).unwrap(),
            virtual_registers: Vec::new(),
            spans: Box::new([]),
            candidate_sets: Vec::new(),
        };
        let empty_ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let empty_homes =
            compute_function(0, &empty_leg, &empty_ranges, None, env.physical(), None).unwrap();
        assert!(empty_homes.assignments.is_empty());
    }

    #[test]
    fn loop_depth_weighted_affinities_prefer_inner_loop_partner_over_outer_loop() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64())
            .expect("x86_64 baseline environment");
        let class = env.physical().model().views[0].class;
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .views
            .iter()
            .filter(|v| v.allocatable && v.class == class)
            .map(|v| v.id)
            .take(4)
            .collect();
        let view_outer = gpr_views[0];
        let view_inner = gpr_views[1];
        let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        });
        let count = 3usize;
        let leg: Vec<_> = (0..count as u32)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let mut masks = vec![all_mask; count];
        masks[0] = RegisterMask::bit(usize::from(view_outer.0));
        masks[1] = RegisterMask::bit(usize::from(view_inner.0));
        let domains = setup_domains(&leg, &masks);
        let domain_of: Vec<u32> = (0..count as u32).collect();

        // Domain 2 has TWO outer-loop (block 0, depth 0 -> weight 1 each = 2) copies to domain 0,
        // and ONE inner-loop (block 1, depth 2 -> weight 4) copy to domain 1.
        // Without loop weighting, outer-loop (2) beats inner-loop (1); with loop weighting,
        // inner-loop (4) beats outer-loop (2).
        let copy_affinities = vec![
            selected_instructions::CopyAffinity {
                instruction: selected_instructions::SelectedInstructionId(0),
                block: selected_instructions::SelectedBlockId(0),
                source: VirtualRegisterId(0),
                destination: VirtualRegisterId(2),
            },
            selected_instructions::CopyAffinity {
                instruction: selected_instructions::SelectedInstructionId(1),
                block: selected_instructions::SelectedBlockId(0),
                source: VirtualRegisterId(0),
                destination: VirtualRegisterId(2),
            },
            selected_instructions::CopyAffinity {
                instruction: selected_instructions::SelectedInstructionId(2),
                block: selected_instructions::SelectedBlockId(1),
                source: VirtualRegisterId(1),
                destination: VirtualRegisterId(2),
            },
        ];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities,
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let block_depths = [0u32, 2u32];
        let affinities = PreparedAffinities::new_weighted(
            domains.len(),
            &domain_of,
            &ranges.copy_affinities,
            &block_depths,
        );
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();
        let empty_two_addr = PreparedTwoAddressPreferences::empty();
        let consecutive = PreparedConsecutiveTuples::new(domains.len(), &domain_of, &[]);
        let active = vec![false; count];
        let homes = vec![Some(view_outer), Some(view_inner), None];
        let assigned_partner_mask = vec![RegisterMask::EMPTY; count];
        let viable = ViableViewPool::from_domains(&domains);
        let read_state = PlacementReadState {
            domains: &domains,
            active: &active,
            homes: &homes,
            physical: env.physical(),
        };
        let prepared = PreparedPlacementTables {
            affinities: &affinities,
            two_address: &empty_two_addr,
            consecutive: &consecutive,
            conflicts: &conflicts,
        };

        let mask_choice = preferred_view_mask(
            2,
            &masks,
            &assigned_partner_mask,
            &read_state,
            &prepared,
            ViewChoice::neutral(),
        );
        let fallback_choice =
            preferred_view(2, &viable, &read_state, &prepared, ViewChoice::neutral());
        assert_eq!(mask_choice, Some(view_inner));
        assert_eq!(fallback_choice, Some(view_inner));

        // Start from a completed cold-biased coloring. A single hot match
        // must win even at the expense of two more static misses.
        let mut colored = [Some(view_outer), Some(view_inner), Some(view_outer)];
        let preference =
            PreservationPreference::with_avoided_views(env.physical(), RegisterMask::EMPTY, &[]);
        recolor::exchange::improve(&domains, &conflicts, &mut colored, &affinities, &preference);
        assert_eq!(
            colored,
            [Some(view_outer), Some(view_inner), Some(view_inner)]
        );
    }

    fn build_synthetic_function(
        env: &register_environment::ValidatedTargetRegisterEnvironment,
        machine_id: u64,
        reg_count: u32,
        max_candidates: usize,
        clique_width: u32,
    ) -> (FunctionAllocationLegality, FunctionLiveRanges) {
        use selected_instructions::{LiveRangeFragment, SelectedInstructionId, VirtualLiveRange};
        use std::sync::Arc;
        let model = env.physical().model();
        let gpr_class = model.views[0].class;
        let views: Arc<[RegisterViewId]> = model
            .views
            .iter()
            .filter(|v| v.class == gpr_class)
            .take(max_candidates)
            .map(|v| v.id)
            .collect::<Vec<_>>()
            .into();
        let machine = MachineId::new(machine_id).unwrap();
        let mut legality_regs = Vec::with_capacity(reg_count as usize);
        let mut range_regs = Vec::with_capacity(reg_count as usize);
        let mut frag_slab = Vec::with_capacity(reg_count as usize);
        let mut interference = Vec::new();
        let mut copy_affinities = Vec::new();
        for id in 0..reg_count {
            let start = LiveRangePoint(id * 2);
            let end = LiveRangePoint((id + clique_width) * 2);
            legality_regs.push((
                VirtualRegisterId(id),
                gpr_class,
                vec![(SelectedBlockId(0), start, end, Arc::clone(&views))],
                Vec::new(),
                Vec::new(),
            ));
            let frag_start = frag_slab.len();
            frag_slab.push(LiveRangeFragment {
                block: SelectedBlockId(0),
                start,
                end,
            });
            range_regs.push(VirtualLiveRange {
                virtual_register: VirtualRegisterId(id),
                class: gpr_class,
                occurrences: selected_instructions::LiveRangeSlice::EMPTY,
                fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
                fragments: selected_instructions::LiveRangeSlice::from_parts(frag_start, 1),
                edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
            });
            let upper = (id + clique_width).min(reg_count);
            for other in (id + 1)..upper {
                interference.push(selected_instructions::VirtualInterference {
                    lower: VirtualRegisterId(id),
                    higher: VirtualRegisterId(other),
                });
            }
            if id >= clique_width {
                copy_affinities.push(CopyAffinity {
                    block: SelectedBlockId(0),
                    instruction: SelectedInstructionId(id),
                    source: VirtualRegisterId(id - clique_width),
                    destination: VirtualRegisterId(id),
                });
            }
        }
        (
            FunctionAllocationLegality::from_register_spans(machine, legality_regs),
            FunctionLiveRanges {
                machine,
                block_domains: Vec::new(),
                virtual_occurrences: Box::new([]),
                virtual_fixed_constraints: Box::new([]),
                virtual_fragments: frag_slab.into_boxed_slice(),
                virtual_edge_connectors: Box::new([]),
                arch_actions: Box::new([]),
                arch_fragments: Box::new([]),
                arch_edge_connectors: Box::new([]),
                virtual_registers: range_regs,
                architectural_units: Vec::new(),
                interference: interference.into(),
                tied_pairs: Vec::new(),
                edge_transfers: Vec::new(),
                copy_affinities,
                consecutive_tuples: Vec::new(),
                early_clobbers: Vec::new(),
            },
        )
    }

    #[test]
    fn aarch64_entry_copy_chain_keeps_the_argument_view_unless_it_interferes() {
        use selected_instructions::{VirtualRegister, VirtualRegisterOrigin};
        use semantic_vocabulary::{IntegerSign, IntegerType, PlaceId, ScalarType};

        let environment =
            baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let physical = environment.physical();
        let view = |name| physical.model().view_named(name).unwrap().id;
        let mut scratch = PlacementScratch::default();
        for with_vectors in [false, true] {
            // The index (4) has the most conflicts and gets placed first.
            // The loop argument (3) follows, before its two transport copies.
            let (mut legality, mut ranges) = build_synthetic_function(&environment, 1, 8, 8, 1);
            ranges.interference = [(3, 4), (3, 5), (4, 5), (4, 6)]
                .map(|(lower, higher)| VirtualInterference {
                    lower: VirtualRegisterId(lower),
                    higher: VirtualRegisterId(higher),
                })
                .to_vec()
                .into();
            ranges.copy_affinities = vec![copy(0, 0, 1), copy(1, 1, 2), copy(2, 2, 3)];
            if with_vectors {
                // A high Q view exercises the slice allocator used by NEON kernels.
                let vector = view("q29");
                let class = physical.model().view(vector).unwrap().class;
                legality.virtual_registers[7].class = class;
                let span_idx = legality.virtual_registers[7].spans.start as usize;
                let vec_cands: std::sync::Arc<[RegisterViewId]> = [vector].into();
                legality.spans[span_idx].candidates_id =
                    FunctionAllocationLegality::intern_candidate_set(
                        &mut legality.candidate_sets,
                        &vec_cands,
                    );
                ranges.virtual_registers[7].class = class;
            }
            for (name, blocked) in [("x5", false), ("x0", false), ("x0", true)] {
                let incoming = view(name);
                let in_cands: std::sync::Arc<[RegisterViewId]> = [incoming].into();
                let in_id = FunctionAllocationLegality::intern_candidate_set(
                    &mut legality.candidate_sets,
                    &in_cands,
                );
                let s0 = legality.virtual_registers[0].spans.start as usize;
                legality.spans[s0].candidates_id = in_id;
                if blocked {
                    let s4 = legality.virtual_registers[4].spans.start as usize;
                    legality.spans[s4].candidates_id = in_id;
                }
                let mut function = synthetic_selected_function(Vec::new());
                function.virtual_registers.push(VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: legality.virtual_registers[0].class,
                    scalar_type: ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                    ),
                    origin: VirtualRegisterOrigin::StructuralParameter {
                        place: PlaceId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(incoming),
                });
                let result = compute_function_with_avoided_views_and_scratch(
                    PlacementInputs {
                        function: 0,
                        legality: &legality,
                        ranges: &ranges,
                        selected: Some(&function),
                        physical,
                        avoid_mask: RegisterMask::EMPTY,
                        avoid_views: &[],
                    },
                    None,
                    &mut scratch,
                )
                .unwrap();
                let homes = &result.assignments;
                assert_ne!(homes[3].view, homes[4].view);
                if blocked {
                    assert_eq!(homes[4].view, incoming);
                } else {
                    assert!(homes[..4].iter().all(|home| home.view == incoming));
                }
            }
        }
    }

    #[test]
    fn placement_scratch_reuse_matches_fresh_across_heterogeneous_functions() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let cases = [
            build_synthetic_function(&env, 1, 6, 8, 3),
            build_synthetic_function(&env, 2, 48, 12, 6),
            build_synthetic_function(&env, 3, 0, 8, 1),
            // High pressure failure (clique 5 into 3 candidates) followed by valid functions.
            build_synthetic_function(&env, 4, 8, 3, 5),
            build_synthetic_function(&env, 5, 12, 8, 4),
            // Exceeds any small fixed cap (160 registers) to verify zero hard caps.
            build_synthetic_function(&env, 6, 160, 12, 5),
            build_synthetic_function(&env, 7, 10, 8, 3),
        ];
        let mut scratch = PlacementScratch::default();
        for (index, (legality, ranges)) in cases.iter().enumerate() {
            let fresh = compute_function(index, legality, ranges, None, env.physical(), None);
            let reused = compute_function_with_avoided_views_and_scratch(
                PlacementInputs {
                    function: index,
                    legality,
                    ranges,
                    selected: None,
                    physical: env.physical(),
                    avoid_mask: RegisterMask::EMPTY,
                    avoid_views: &[],
                },
                None,
                &mut scratch,
            );
            assert_eq!(reused, fresh, "mismatch on synthetic function {index}");
        }
        assert!(scratch.domain_of.capacity() >= 160);
        assert!(scratch.homes.capacity() >= 160);
    }

    fn run_base_copy_allocation_case(redefine_base_while_copy_live: bool) -> (bool, bool) {
        use register_homes::AllocatorAvailabilityPolicy;
        use register_model::RegisterOperandAccess;
        use selected_instruction_analyses::{
            analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
            materialize_allocator_availability,
        };
        use selected_instructions::{
            SelectedBlock, SelectedBlockOrigin, SelectedFunctionContracts, SelectedInstruction,
            SelectedInstructionKind, SelectedInstructionPlan, SelectedInstructionProvenance,
            SelectedOperand, SelectedTerminator, VirtualRegister, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, PlaceId, ScalarType, ValueId,
            WorkScheduleIdentity,
        };
        use std::sync::Arc;
        use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

        struct TestSelectedView {
            plan: Arc<SelectedInstructionPlan>,
        }

        impl selected_instruction_analyses::SelectedProgramView for TestSelectedView {
            fn selected_plan(&self) -> &SelectedInstructionPlan {
                &self.plan
            }

            fn shared_selected_plan(&self) -> Arc<SelectedInstructionPlan> {
                Arc::clone(&self.plan)
            }

            fn optimization_unit_identity(&self) -> optimization_core::OptimizationUnitIdentity {
                optimization_core::OptimizationUnitIdentity::from_bytes([3; 32])
            }

            fn work_schedule_identity(&self) -> WorkScheduleIdentity {
                WorkScheduleIdentity::new(1).unwrap()
            }
        }

        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let physical = environment.physical();
        let keys = environment.selected_keys();
        let rdi = physical.model().view_named("rdi").unwrap().id;
        let rsi = physical.model().view_named("rsi").unwrap().id;
        let gpr_class = physical.model().view(rdi).unwrap().class;
        let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let machine = MachineId::new(1).unwrap();
        let block_id = SelectedBlockId(0);

        let make_op = |operand: u16, reg_id: u32, access: RegisterOperandAccess| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg_id),
            access,
            class: gpr_class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let make_inst = |id: u32,
                         kind: SelectedInstructionKind,
                         constraint: register_model::RegisterConstraintKey,
                         operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint,
                operands: operands.into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let load64_key = keys.load64.unwrap();
        let mut instructions = vec![
            // v2 = CopyI64(v0)  (base pointer copy while v0 remains live)
            make_inst(
                0,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                vec![
                    make_op(0, 0, RegisterOperandAccess::Use),
                    make_op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            // v3 = Load64 [v2 + 0]
            make_inst(
                1,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                vec![
                    make_op(0, 2, RegisterOperandAccess::Use),
                    make_op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
        ];
        if redefine_base_while_copy_live {
            // Redefine v0 while v2 is still live for the subsequent memory ops!
            instructions.push(make_inst(
                2,
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                vec![
                    make_op(0, 0, RegisterOperandAccess::Use),
                    make_op(1, 1, RegisterOperandAccess::Use),
                    make_op(2, 0, RegisterOperandAccess::Def),
                ],
            ));
        }
        // v4 = Load64 [v2 + 8]
        instructions.push(make_inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            load64_key,
            vec![
                make_op(0, 2, RegisterOperandAccess::Use),
                make_op(1, 4, RegisterOperandAccess::Def),
            ],
        ));
        // v5 = Load64 [v2 + 16]
        instructions.push(make_inst(
            4,
            SelectedInstructionKind::Load64 { byte_offset: 16 },
            load64_key,
            vec![
                make_op(0, 2, RegisterOperandAccess::Use),
                make_op(1, 5, RegisterOperandAccess::Def),
            ],
        ));
        // v6 = Load64 [v0 + 24]  (keeps original base v0 live across all [v2+off] ops!)
        instructions.push(make_inst(
            5,
            SelectedInstructionKind::Load64 { byte_offset: 24 },
            load64_key,
            vec![
                make_op(0, 0, RegisterOperandAccess::Use),
                make_op(1, 6, RegisterOperandAccess::Def),
            ],
        ));
        // v7 = WrappingAddI64(v3, v4); v8 = WrappingAddI64(v5, v6) so all loads stay live.
        instructions.push(make_inst(
            6,
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            vec![
                make_op(0, 3, RegisterOperandAccess::Use),
                make_op(1, 4, RegisterOperandAccess::Use),
                make_op(2, 7, RegisterOperandAccess::Def),
            ],
        ));
        instructions.push(make_inst(
            7,
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            vec![
                make_op(0, 5, RegisterOperandAccess::Use),
                make_op(1, 6, RegisterOperandAccess::Use),
                make_op(2, 8, RegisterOperandAccess::Def),
            ],
        ));

        let make_result_vreg = |id: u32, inst: u32, value: u64| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_type,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(inst),
                source_value: ValueId::new(value).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };

        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: u64_type,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::StructuralParameter {
                            place: PlaceId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: Some(rdi),
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        scalar_type: u64_type,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::StructuralParameter {
                            place: PlaceId::new(2).unwrap(),
                            parameter_index: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: Some(rsi),
                    },
                    make_result_vreg(2, 0, 1),
                    make_result_vreg(3, 1, 2),
                    make_result_vreg(4, 3, 3),
                    make_result_vreg(5, 4, 4),
                    make_result_vreg(6, 5, 5),
                    make_result_vreg(7, 6, 6),
                    make_result_vreg(8, 7, 7),
                ],
            }),
            entry_block: block_id,
            blocks: vec![SelectedBlock {
                id: block_id,
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    psi_return_edge: EdgeId::new(1).unwrap(),
                    instruction: make_inst(
                        8,
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        Vec::new(),
                    ),
                },
            }]
            .into(),
        };

        let plan = Arc::new(SelectedInstructionPlan {
            contracts: Arc::new(selected_instructions::SelectedProgramContracts::default()),
            psi: TerminalPsiIdentity {
                vocabulary_marker: VocabularyMarker::CURRENT,
                program_fingerprint: SemanticFingerprint::from_bytes([7; 32]),
            },
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            target,
            entry: machine,
            functions: vec![function].into(),
        });
        let view = TestSelectedView {
            plan: Arc::clone(&plan),
        };
        let liveness = analyze_liveness(&view).unwrap();
        let ranges = analyze_live_ranges(&view, &liveness).unwrap();
        let availability = materialize_allocator_availability(
            environment.identity(),
            environment.target(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &environment.allocation_constraint_keys(),
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
        let legality = analyze_allocation_legality(
            &ranges,
            &availability,
            environment.identity(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &environment.allocation_constraint_keys(),
        )
        .unwrap();

        let fn_ranges = &ranges.plan().functions[0];
        let fn_legality = &legality.plan().functions[0];
        let homes = compute_function(
            0,
            fn_legality,
            fn_ranges,
            Some(&plan.functions[0]),
            physical,
            None,
        )
        .unwrap();
        let home_of = |reg_id: u32| {
            homes
                .assignments
                .iter()
                .find(|entry| entry.virtual_register == VirtualRegisterId(reg_id))
                .unwrap()
                .view
        };
        let interferes = fn_ranges
            .interference
            .binary_search(&VirtualInterference {
                lower: VirtualRegisterId(0),
                higher: VirtualRegisterId(2),
            })
            .is_ok();
        let coalesced = home_of(0) == home_of(2);
        (interferes, coalesced)
    }

    #[test]
    fn base_pointer_copy_feeding_memory_stores_coalesces_while_source_remains_live() {
        let (interferes, coalesced) = run_base_copy_allocation_case(false);
        assert!(
            !interferes,
            "pure base-pointer copy must not falsely interfere with unmodified live source"
        );
        assert!(
            coalesced,
            "base-pointer copy feeding multiple stores must coalesce into source register"
        );
    }

    #[test]
    fn base_pointer_copy_never_coalesces_when_source_is_redefined_while_copy_is_live() {
        let (interferes, coalesced) = run_base_copy_allocation_case(true);
        assert!(
            interferes,
            "redefining source while copy is live must remain a true interference edge"
        );
        assert!(
            !coalesced,
            "allocator must never coalesce copy with source modified during copy live range"
        );
    }

    #[test]
    #[ignore]
    fn placement_scratch_reuse_benchmark() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let functions: Vec<_> = (0..500u32)
            .map(|idx| {
                let reg_count = 16 + (idx % 48);
                let clique = 4 + (idx % 4);
                build_synthetic_function(&env, u64::from(idx + 1), reg_count, 12, clique)
            })
            .collect();
        let mut fresh_samples = Vec::with_capacity(5);
        let mut reused_samples = Vec::with_capacity(5);
        let mut checksum = 0usize;
        for _ in 0..5 {
            let start = std::time::Instant::now();
            for _ in 0..4 {
                for (index, (legality, ranges)) in functions.iter().enumerate() {
                    let homes =
                        compute_function(index, legality, ranges, None, env.physical(), None)
                            .unwrap();
                    checksum ^= homes.assignments.len();
                }
            }
            fresh_samples.push(start.elapsed().as_micros());

            let start = std::time::Instant::now();
            let mut scratch = PlacementScratch::default();
            for _ in 0..4 {
                for (index, (legality, ranges)) in functions.iter().enumerate() {
                    let homes = compute_function_with_avoided_views_and_scratch(
                        PlacementInputs {
                            function: index,
                            legality,
                            ranges,
                            selected: None,
                            physical: env.physical(),
                            avoid_mask: RegisterMask::EMPTY,
                            avoid_views: &[],
                        },
                        None,
                        &mut scratch,
                    )
                    .unwrap();
                    checksum ^= homes.assignments.len();
                }
            }
            reused_samples.push(start.elapsed().as_micros());
        }
        fresh_samples.sort_unstable();
        reused_samples.sort_unstable();
        let fresh_med = fresh_samples[2];
        let reused_med = reused_samples[2];
        eprintln!(
            "placement_scratch_reuse_benchmark (2000 fns): fresh_median={}us reused_median={}us speedup={:.2}x checksum={}",
            fresh_med,
            reused_med,
            fresh_med as f64 / reused_med.max(1) as f64,
            checksum
        );
    }

    #[test]
    fn x86_two_address_shift_left_immediate_only_ties_shift_four_or_more() {
        use selected_instructions::SelectedInstructionKind;

        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let gpr_class = env
            .constraint(env.selected_keys().copy_i64)
            .unwrap()
            .operands[0]
            .class;
        let gpr_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .class(gpr_class)
            .unwrap()
            .views
            .iter()
            .take(4)
            .copied()
            .collect();
        let source_view = gpr_views[0];
        let all_mask = gpr_views.iter().fold(RegisterMask::EMPTY, |mask, view| {
            mask | RegisterMask::bit(usize::from(view.0))
        });

        let legality: Vec<_> = (0..2)
            .map(|id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(id),
                class: gpr_class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let masks = [all_mask, all_mask];
        let domains = setup_domains(&legality, &masks);
        let domain_of = [0u32, 1u32];
        let ranges = FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: Vec::new().into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let conflicts = PreparedConflicts::new(
            0,
            &domains,
            &domain_of,
            &ranges,
            env.physical(),
            &affinities,
        )
        .unwrap();
        let viable_masks = [all_mask, all_mask];
        let active = [false, true];
        let homes = [Some(source_view), None];

        for shift in [1u8, 2, 3] {
            let selected = synthetic_selected_function(vec![synthetic_inst(
                0,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                gpr_class,
                &[0],
                1,
            )]);
            let two_address = PreparedTwoAddressPreferences::new(
                env.physical().model().architecture,
                domains.len(),
                &domain_of,
                Some(&selected),
                &conflicts,
            );
            assert_eq!(
                two_address.narrow_mask(1, all_mask, &viable_masks, &active, &homes, &[]),
                all_mask,
                "shift={shift} must not impose a two-address dst==src tie on x86-64"
            );
        }

        for shift in [4u8, 63] {
            let selected = synthetic_selected_function(vec![synthetic_inst(
                0,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift },
                gpr_class,
                &[0],
                1,
            )]);
            let two_address = PreparedTwoAddressPreferences::new(
                env.physical().model().architecture,
                domains.len(),
                &domain_of,
                Some(&selected),
                &conflicts,
            );
            assert_eq!(
                two_address.narrow_mask(1, all_mask, &viable_masks, &active, &homes, &[]),
                RegisterMask::bit(usize::from(source_view.0)),
                "shift={shift} must keep its two-address dst==src tie on x86-64"
            );
        }
    }
}
