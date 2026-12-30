// Minimum-remaining-values (MRV) graph-coloring register placement with
// copy-affinity lookahead, two-address and consecutive-tuple scoring,
// bitmask/slice dual paths, and post-coloring recoloring/coalescing.

mod bitmask;
mod consecutive_tuples;
mod preference;
mod recolor;
#[cfg(test)]
mod tests;
pub(crate) mod tree_scan;

use bitmask::*;
use preference::*;
use selected_instruction_analyses::live_ranges::compute::InterferenceView;

use crate::register_mask::RegisterMask;

use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::VirtualRegisterId;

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
    pub(crate) callee_saved: Option<&'a [register_model::RegisterUnitId]>,
    pub(crate) avoid_mask: RegisterMask,
    pub(crate) avoid_views: &'a [bool],
}

/// Flat range-pool storing per-domain viable candidate views in a single
/// contiguous `Vec<RegisterViewId>` instead of a nested `Vec<Vec<RegisterViewId>>`.
/// Candidate lists only shrink in place during fallback coloring, so each
/// domain's `(start, length)` slice updates in O(1) without reallocation.
#[derive(Default)]
pub(crate) struct ViableViewPool {
    pub(super) ranges: Vec<(u32, u32)>,
    pub(super) views: Vec<RegisterViewId>,
}

impl ViableViewPool {
    #[cfg(test)]
    pub(super) fn from_domains(domains: &[AllocationDomain]) -> Self {
        let mut pool = Self::default();
        pool.reset(domains);
        pool
    }

    pub(super) fn reset(&mut self, domains: &[AllocationDomain]) {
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
    pub(super) fn retain_domain_views(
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

pub(super) struct PlacementContext<'a> {
    pub(super) function: usize,
    pub(super) legality: &'a FunctionAllocationLegality,
    pub(super) domains: &'a [AllocationDomain],
    pub(super) max_reg_id: usize,
    pub(super) physical: &'a ValidatedPhysicalRegisterModel,
    pub(super) preference: &'a PreservationPreference,
}

pub(super) struct PreparedPlacementTables<'a> {
    pub(super) affinities: &'a PreparedAffinities,
    pub(super) two_address: &'a PreparedTwoAddressPreferences,
    pub(super) consecutive: &'a PreparedConsecutiveTuples,
    pub(super) conflicts: &'a PreparedConflicts,
}

#[derive(Clone, Copy, Default)]
pub(super) struct DomainPlacementMetrics {
    pub(super) degree: u32,
    pub(super) viable_count: u32,
}

pub(super) struct BitmaskPlacementState<'a> {
    pub(super) viable_masks: &'a mut [RegisterMask],
    pub(super) metrics: &'a mut [DomainPlacementMetrics],
    pub(super) active: &'a mut [bool],
    pub(super) homes: &'a mut [Option<RegisterViewId>],
    pub(super) assigned_partner_mask: &'a mut [RegisterMask],
}

pub(super) struct PlacementReadState<'a> {
    pub(super) domains: &'a [AllocationDomain],
    pub(super) active: &'a [bool],
    pub(super) homes: &'a [Option<RegisterViewId>],
    pub(super) physical: &'a ValidatedPhysicalRegisterModel,
}

/// Growable per-session register-placement scratch buffers reset and reused
/// across functions (zero hard caps; every `Vec` grows to the compilation
/// unit's high-water mark and is cleared without reallocating).
#[derive(Default)]
pub(crate) struct PlacementScratch {
    tree: tree_scan::TreeScan,
    #[cfg(test)]
    used_tree: bool,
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
    domain_metrics: Vec<DomainPlacementMetrics>,
    static_keys_u64: RegAllocPlan<u64>,
    static_keys_u128: RegAllocPlan<u128>,
    selection_tree_slice: PackedSelectionTree<SelectionKey>,
    active: Vec<bool>,
    homes: Vec<Option<RegisterViewId>>,
    assigned_partner_mask: Vec<RegisterMask>,
    selection_tree_u64: PackedSelectionTree<u64>,
    selection_tree_u128: PackedSelectionTree<u128>,
    used_preserved: Vec<bool>,
    exchange_scratch: recolor::exchange::ExchangeScratch,
    pub(crate) post_coloring_coalescing: bool,
    pub(crate) reuse_single_function_depths: bool,
    loop_depths_machine: Option<(semantic_vocabulary::MachineId, usize)>,
}
impl PlacementScratch {
    pub(crate) fn buffer_bytes(&self) -> usize {
        self.domain_of.capacity() * size_of::<u32>()
            + self.viable_masks.capacity() * size_of::<RegisterMask>()
            + self.domain_metrics.capacity() * size_of::<DomainPlacementMetrics>()
            + self.active.capacity() * size_of::<bool>()
            + self.homes.capacity() * size_of::<Option<RegisterViewId>>()
            + self.assigned_partner_mask.capacity() * size_of::<RegisterMask>()
            + self.used_preserved.capacity() * size_of::<bool>()
            + self.tree_bytes()
            + self.conflicts.buffer_bytes()
            + self.conflicts_scratch.buffer_bytes()
    }
}

impl PlacementScratch {
    pub(crate) fn clear_tree(&mut self) {
        self.tree.clear();
    }
    pub(crate) fn tree_bytes(&self) -> usize {
        self.tree.retained_bytes()
    }
    #[cfg(test)]
    pub(super) fn entry_view(&self, domain: usize) -> Option<RegisterViewId> {
        if self.used_tree {
            self.tree.entry_view(domain)
        } else {
            self.affinities.entry_view(domain)
        }
    }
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
    let mut scratch = PlacementScratch::default();
    super::place_function(
        PlacementInputs {
            function,
            legality,
            ranges,
            selected,
            physical,
            callee_saved: None,
            avoid_mask: RegisterMask::EMPTY,
            avoid_views: &[],
        },
        pressure,
        &mut scratch,
    )
}

pub(crate) fn place_function(
    inputs: PlacementInputs<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
    scratch: &mut PlacementScratch,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let mut tree = std::mem::take(&mut scratch.tree);
    let preference = PreservationPreference::for_convention(
        inputs.physical,
        inputs.callee_saved,
        inputs.avoid_mask,
        inputs.avoid_views,
    );
    let result = assign_with_scratch(
        inputs,
        InterferenceView::published(&inputs.ranges.interference),
        pressure,
        scratch,
        &mut tree,
        &preference,
    );
    scratch.tree = tree;
    result
}

pub(crate) fn assign_with_scratch(
    inputs: PlacementInputs<'_>,
    interference: InterferenceView<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
    scratch: &mut PlacementScratch,
    tree: &mut tree_scan::TreeScan,
    preference: &PreservationPreference,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let PlacementInputs {
        function,
        legality,
        ranges,
        ..
    } = inputs;
    if legality.virtual_registers.len() != ranges.virtual_registers.len() {
        return Err(RegisterHomeError::FunctionMismatch { function });
    }
    // Keep the domain arena independent of the mutable coloring tables.
    // Reclaim it on both successful placement and recoverable pressure.
    let mut storage = std::mem::take(&mut scratch.domain_scratch);
    let result = build_domains_reusing(function, legality, ranges, interference, &mut storage)
        .and_then(|domains| {
            assign_domains(
                inputs,
                interference,
                pressure,
                scratch,
                tree,
                preference,
                domains,
            )
        });
    scratch.domain_scratch = storage;
    result
}

fn assign_domains(
    inputs: PlacementInputs<'_>,
    interference: InterferenceView<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
    scratch: &mut PlacementScratch,
    tree: &mut tree_scan::TreeScan,
    preference: &PreservationPreference,
    domains: &[AllocationDomain],
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let PlacementInputs {
        function,
        legality,
        ranges,
        selected,
        physical,
        ..
    } = inputs;
    if domains.is_empty() {
        return Ok(FunctionRegisterHomes {
            machine: legality.machine,
            assignments: Vec::new(),
        });
    }
    fill_domain_indices(legality, domains, &mut scratch.domain_of);
    if let Some(homes) = tree.allocate(
        inputs,
        interference,
        domains,
        &scratch.domain_of,
        preference,
    ) {
        #[cfg(test)]
        {
            scratch.used_tree = true;
        }
        return Ok(homes);
    }
    #[cfg(test)]
    {
        scratch.used_tree = false;
    }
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
        domains,
        &scratch.domain_of,
        ranges,
        interference,
        physical,
        &scratch.affinities,
        &mut scratch.conflicts_scratch,
    )?;
    mrv_allocator(inputs, pressure, scratch, domains, max_reg_id, preference)
}

fn mrv_allocator(
    inputs: PlacementInputs<'_>,
    pressure: Option<&mut Vec<RegisterHomeError>>,
    scratch: &mut PlacementScratch,
    domains: &[AllocationDomain],
    max_reg_id: usize,
    preference: &PreservationPreference,
) -> Result<FunctionRegisterHomes, RegisterHomeError> {
    let PlacementInputs {
        function,
        legality,
        selected,
        physical,
        avoid_mask,
        ..
    } = inputs;
    let architecture = physical.model().architecture;
    if matches!(
        architecture,
        target::Architecture::Aarch64 | target::Architecture::X86_64
    ) && let Some(function) = selected
    {
        scratch.affinities.prefer_entry_arguments(
            function,
            avoid_mask,
            domains,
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
    if scratch.conflicts.uses_bitmasks() {
        let context = PlacementContext {
            function,
            legality,
            domains,
            max_reg_id,
            physical,
            preference,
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
    scratch.viable_pool.reset(domains);
    scratch.domain_metrics.clear();
    scratch.domain_metrics.extend(
        (0..domains.len()).map(|domain_index| DomainPlacementMetrics {
            degree: scratch.conflicts.degree(domain_index) as u32,
            viable_count: 0,
        }),
    );
    let unassigned = &mut scratch.selection_tree_slice;
    unassigned.reset_from_fn(domains.len(), |domain_index| {
        selection_key(
            domain_index,
            &scratch.viable_pool,
            &scratch.domain_metrics,
            domains,
        )
    });
    while let Some(domain_index) = unassigned.pop_first() {
        scratch.active[domain_index] = false;
        let read_state = PlacementReadState {
            domains,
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
                preference,
                used_mask: RegisterMask::EMPTY,
                used: &scratch.used_preserved,
            },
        );
        let Some(view) = view else {
            unplaced.record(function, domains, domain_index)?;
            for remaining in scratch.conflicts.get_constrained_neighbors(domain_index) {
                if scratch.active[remaining] {
                    scratch.domain_metrics[remaining].degree -= 1;
                    unassigned.set_key(
                        remaining,
                        selection_key(
                            remaining,
                            &scratch.viable_pool,
                            &scratch.domain_metrics,
                            domains,
                        ),
                    );
                }
            }
            continue;
        };
        preference.mark_used(view, &mut scratch.used_preserved);
        scratch.homes[domains[domain_index].leader().0 as usize] = Some(view);
        for &member in &domains[domain_index].extra_members {
            scratch.homes[member.0 as usize] = Some(view);
        }
        for (remaining, pair) in scratch
            .conflicts
            .get_constrained_neighbors_with_pair(domain_index)
        {
            if !scratch.active[remaining] {
                continue;
            }
            scratch.domain_metrics[remaining].degree -= 1;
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
                selection_key(
                    remaining,
                    &scratch.viable_pool,
                    &scratch.domain_metrics,
                    domains,
                ),
            );
        }
    }
    unplaced.resolve(function, domains, &scratch.conflicts, &mut scratch.homes)?;
    if scratch.post_coloring_coalescing {
        recolor::coalesce(
            domains,
            &scratch.conflicts,
            &mut scratch.homes,
            &scratch.affinities,
            preference,
            &mut scratch.exchange_scratch,
        );
    }
    Ok(assemble_homes(legality, &scratch.homes))
}

pub(super) fn fill_domain_indices(
    legality: &FunctionAllocationLegality,
    domains: &[AllocationDomain],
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
        domain_of[domain.leader().0 as usize] = domain_index as u32;
        for &member in &domain.extra_members {
            domain_of[member.0 as usize] = domain_index as u32;
        }
    }
}

pub(super) fn domain_indices(
    legality: &FunctionAllocationLegality,
    domains: &[AllocationDomain],
) -> Vec<u32> {
    let mut domain_of = Vec::new();
    fill_domain_indices(legality, domains, &mut domain_of);
    domain_of
}

/// A single-function recovery used conservative call clobbers. Revisit only
/// singly occupied preserved views after finalized callees widen the lists.
pub(crate) fn reuse_caller_scratch(
    function: usize,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    callee_saved: Option<&[register_model::RegisterUnitId]>,
    homes: &mut FunctionRegisterHomes,
) -> Result<(), RegisterHomeError> {
    let mut domain_scratch = DomainScratch::default();
    let domains = build_domains_reusing(
        function,
        legality,
        ranges,
        InterferenceView::published(&ranges.interference),
        &mut domain_scratch,
    )?;
    if domains.is_empty() || domains.len() > recolor::exchange::MAX_DOMAINS {
        return Ok(());
    }
    let domain_of = domain_indices(legality, domains);
    let mut assigned = vec![None; domain_of.len()];
    for home in &homes.assignments {
        assigned[home.virtual_register.0 as usize] = Some(home.view);
    }
    let copies = PreparedAffinities::new(domains.len(), &domain_of, &[]);
    let conflicts =
        PreparedConflicts::new(function, domains, &domain_of, ranges, physical, &copies)?;
    // A singly occupied view cannot be part of an inter-domain match.
    // Leave every other domain alone, including every existing matched pair.
    let preference =
        PreservationPreference::for_convention(physical, callee_saved, RegisterMask::EMPTY, &[]);
    recolor::exchange::improve(domains, &conflicts, &mut assigned, &copies, &preference);
    for home in &mut homes.assignments {
        home.view = assigned[home.virtual_register.0 as usize].unwrap();
    }
    Ok(())
}

pub(super) fn assemble_homes(
    legality: &FunctionAllocationLegality,
    homes: &[Option<RegisterViewId>],
) -> FunctionRegisterHomes {
    let mut assignments = Vec::with_capacity(legality.virtual_registers.len());
    assignments.extend(
        legality
            .virtual_registers
            .iter()
            .filter(|register| !register.spans.is_empty())
            .map(|register| VirtualRegisterHome {
                virtual_register: register.virtual_register,
                class: register.class,
                view: homes[register.virtual_register.0 as usize]
                    .expect("active register has assigned home"),
            }),
    );
    FunctionRegisterHomes {
        machine: legality.machine,
        assignments,
    }
}

pub(super) struct PartnerOutlookEntry {
    pub(super) partner_domain: usize,
    pub(super) pending: usize,
    pub(super) peak: usize,
    pub(super) assigned_start: u32,
    pub(super) assigned_len: u32,
}

/// Flat range-pool of per-partner assigned-view weight counts, replacing nested
/// `Vec<(usize, PartnerOutlook { assigned: Vec<...> })>` allocations.
#[derive(Default)]
pub(super) struct PartnerOutlooks {
    pub(super) entries: Vec<PartnerOutlookEntry>,
    pub(super) assigned: Vec<(RegisterViewId, usize)>,
}

/// Static priorities for one coloring pass. Small functions never allocate
/// a key buffer. Larger functions reuse the worker's high-water allocation.
#[derive(Default)]
pub(super) struct RegAllocPlan<Key> {
    pub(super) overflow: Vec<Key>,
}

struct PackedSelectionTree<K: SelectionOrder> {
    base: usize, // Power-of-two leaf offset (`>= domain_count`); leaves live at `base..base + domain_count`.
    tree: Vec<K>, // 1-indexed min-segment tree of length `2 * base`; `K::EMPTY` marks removed/unused slots.
}

pub(super) struct ConsecutiveTupleDomains {
    pub(super) count: u8,
    pub(super) domains: [Option<usize>; 4],
    pub(super) registers: [VirtualRegisterId; 4],
}

#[derive(Clone, Copy)]
pub(super) struct DomainConsecutiveRef {
    pub(super) tuple_index: u32,
    pub(super) slot: u8,
}

#[derive(Default)]
pub(super) struct PreparedConsecutiveTuples {
    pub(super) tuples: Vec<ConsecutiveTupleDomains>,
    pub(super) offsets: Vec<u32>,
    pub(super) entries: Vec<DomainConsecutiveRef>,
}
