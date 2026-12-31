// Incrementally reanalyzes liveness, live ranges, and allocation legality for
// only the functions whose selected body or ABI changed across rewrites,
// deferring full `FunctionLiveness` materialization until sealing.

//! Incremental per-function reanalysis across selected rewrites and allocation recovery.

use std::sync::Arc;

use crate::{
    AllocationLegalityAnchorCounts, AllocationLegalityError, LiveRangeAnchorCounts, LiveRangeError,
    LivenessError, SelectedProgramView, ValidatedAllocationLegality,
    ValidatedAllocatorAvailability, ValidatedLiveRanges, ValidatedLiveness, allocation_legality,
    live_ranges, liveness,
};

/// Caller-owned reusable workspace for incremental recovery reanalysis across spill rounds.
#[derive(Default)]
pub struct ReanalysisScratch {
    flow: liveness::compute::FlowScratch,
    from_flow: live_ranges::compute::FromFlowScratch,
    legality: allocation_legality::compute::LegalityScratch,
    evex_eligible: Vec<bool>,
    evex_scratch: Vec<Option<bool>>,
    prev_probes: Vec<Option<bool>>,
    next_probes: Vec<Option<bool>>,
}
impl ReanalysisScratch {
    pub fn buffer_bytes(&self) -> usize {
        self.evex_eligible.capacity() * size_of::<bool>()
            + self.evex_scratch.capacity() * size_of::<Option<bool>>()
            + self.prev_probes.capacity() * size_of::<Option<bool>>()
            + self.next_probes.capacity() * size_of::<Option<bool>>()
            + self.flow.buffer_bytes()
            + self.from_flow.buffer_bytes()
            + self.legality.buffer_bytes()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecoveryReanalysisError {
    Liveness(LivenessError),
    Ranges(LiveRangeError),
    Legality(AllocationLegalityError),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NoCandidateViewsSite {
    pub function: usize,
    pub register: u32,
    pub block: u32,
    pub point: u32,
}

const FLAG_LIVENESS_MATERIALIZED: u8 = 1 << 0;
const FLAG_RANGE_CARRIED: u8 = 1 << 1;
const FLAG_LEGALITY_CARRIED: u8 = 1 << 2;
const FLAG_AVX512VL_PROBE_KNOWN: u8 = 1 << 3;
const FLAG_HAS_AVX512VL_PROBE: u8 = 1 << 4;

#[inline]
const fn pack_function_flags(
    liveness_materialized: bool,
    range_carried: bool,
    legality_carried: bool,
) -> u8 {
    (if liveness_materialized {
        FLAG_LIVENESS_MATERIALIZED
    } else {
        0
    }) | (if range_carried { FLAG_RANGE_CARRIED } else { 0 })
        | (if legality_carried {
            FLAG_LEGALITY_CARRIED
        } else {
            0
        })
}

#[inline]
const fn probe_bits(probe: Option<bool>) -> u8 {
    match probe {
        None => 0,
        Some(false) => FLAG_AVX512VL_PROBE_KNOWN,
        Some(true) => FLAG_AVX512VL_PROBE_KNOWN | FLAG_HAS_AVX512VL_PROBE,
    }
}

#[inline]
const fn decode_probe_bits(flags: u8) -> Option<bool> {
    if (flags & FLAG_AVX512VL_PROBE_KNOWN) == 0 {
        None
    } else {
        Some((flags & FLAG_HAS_AVX512VL_PROBE) != 0)
    }
}

#[derive(Clone)]
struct PartialFunctionFacts {
    liveness: Arc<selected_instructions::FunctionLiveness>, // Empty placeholder when `liveness_materialized` is `false`.
    ranges: Arc<selected_instructions::FunctionLiveRanges>,
    legality: Option<Arc<register_homes::FunctionAllocationLegality>>, // `None` for functions that hit `NoCandidateViews`.
    flags: u8, // `FLAG_LIVENESS_MATERIALIZED` | `FLAG_RANGE_CARRIED`.
}

#[derive(Clone)]
pub struct PartialLegalityRecoveryFacts {
    selected: Arc<selected_instructions::SelectedInstructionPlan>,
    availability: register_homes::AllocatorAvailabilityIdentity,
    functions: Vec<PartialFunctionFacts>,
    no_candidate_views: Vec<NoCandidateViewsSite>,
}

/// Borrowed inputs for [`PartialLegalityRecoveryFacts::analyze_from_live_ranges`].
pub struct RecoveryReanalysisInputs<'a, P: SelectedProgramView, S: SelectedProgramView> {
    pub base_liveness: &'a ValidatedLiveness,
    pub base_ranges: &'a ValidatedLiveRanges,
    pub previous: &'a P,
    pub selected: &'a S,
    pub availability: &'a ValidatedAllocatorAvailability,
    pub physical: &'a register_model::ValidatedPhysicalRegisterModel,
    pub reservations: &'a register_model::ValidatedRegisterReservationProfile,
    pub cached_legality: &'a [Option<Arc<register_homes::FunctionAllocationLegality>>],
    pub base_flows: Option<&'a crate::live_ranges::CompactFlows>,
}

impl PartialLegalityRecoveryFacts {
    /// Incrementally reanalyzes live ranges and allocation legality against
    /// `inputs.previous`, optionally reusing `inputs.cached_legality` for
    /// unchanged functions and `inputs.base_flows` for functions that only
    /// received pure intra-block fixed-occurrence copies.
    pub fn analyze_from_live_ranges<P: SelectedProgramView, S: SelectedProgramView>(
        inputs: RecoveryReanalysisInputs<'_, P, S>,
    ) -> Result<Self, RecoveryReanalysisError> {
        let RecoveryReanalysisInputs {
            base_liveness,
            base_ranges,
            previous,
            selected,
            availability,
            physical,
            reservations,
            cached_legality,
            base_flows,
        } = inputs;
        let prev_plan = previous.selected_plan();
        let next_plan = selected.selected_plan();
        let prev_shared = previous.shared_selected_plan();
        if availability.receipt().physical() != physical.identity()
            || availability.receipt().reservations != reservations.identity()
            || next_plan.target != reservations.target()
            || !(Arc::ptr_eq(&base_liveness.plan().selected, &prev_shared)
                || *base_liveness.plan().selected == *prev_plan)
            || !(Arc::ptr_eq(&base_ranges.plan().selected, &prev_shared)
                || *base_ranges.plan().selected == *prev_plan)
        {
            return Err(RecoveryReanalysisError::Legality(
                AllocationLegalityError::RootMismatch,
            ));
        }
        let trusted_flows =
            base_flows.filter(|_| Arc::ptr_eq(&base_ranges.plan().selected, &prev_shared));
        let count = next_plan.functions.len();
        let base_liveness_functions = &base_liveness.plan().functions;
        let base_range_functions = &base_ranges.plan().functions;
        let (previous_evex, evex) = if !cached_legality.is_empty() {
            let (prev_evex, next_evex) =
                allocation_legality::compute::EvexVl::new_pair(prev_plan, next_plan);
            (Some(prev_evex), next_evex)
        } else {
            (None, allocation_legality::compute::EvexVl::new(next_plan))
        };
        let analyze = |index: usize, scratch: &mut ReanalysisScratch| {
            let function = &next_plan.functions[index];
            let abi = next_plan.contracts.function_abi(function.machine);
            let function_unchanged = (prev_plan
                .functions
                .shares_function_storage(&next_plan.functions, index)
                || prev_plan.functions.get(index).is_some_and(|previous| {
                    previous.machine == function.machine
                        && previous.blocks.len() == function.blocks.len()
                        && previous.virtual_registers.len() == function.virtual_registers.len()
                        && previous == function
                }))
                && (Arc::ptr_eq(&prev_plan.contracts, &next_plan.contracts)
                    || prev_plan.contracts.function_abi(function.machine) == abi);
            let (liveness, materialized, ranges) = if function_unchanged {
                let base_live = &base_liveness_functions[index];
                (
                    Arc::clone(base_live),
                    base_live.blocks.len() == function.blocks.len(),
                    Arc::clone(&base_range_functions[index]),
                )
            } else {
                let reused_flow = trusted_flows
                    .and_then(|flows| flows.get(index))
                    .filter(|flow| flow.blocks.len() == function.blocks.len());
                let ranges = if let Some(flow) = reused_flow {
                    scratch
                        .from_flow
                        .compute_function(index, function, flow, abi)
                        .map_err(RecoveryReanalysisError::Ranges)?
                } else {
                    scratch.function_ranges(index, function, abi, None)?
                };
                let placeholder = selected_instructions::FunctionLiveness {
                    machine: function.machine,
                    entry_definitions: Vec::new(),
                    operand_positions: arena::Arena::new(),
                    blocks: Vec::new(),
                };
                (Arc::new(placeholder), false, Arc::new(ranges))
            };
            let evex_unchanged = previous_evex.as_ref().is_some_and(|prev_evex| {
                evex.entry_features(index) == prev_evex.entry_features(index)
            });
            let legality = if function_unchanged
                && evex_unchanged
                && let Some(cached) = cached_legality.get(index).and_then(Option::as_ref)
            {
                allocation_legality::validate::count_function(cached, index)
                    .map_err(RecoveryReanalysisError::Legality)?;
                (Some(Arc::clone(cached)), None)
            } else {
                evex.eligible_into(index, &mut scratch.evex_eligible, &mut scratch.evex_scratch);
                let legality_result = scratch.legality.compute_function(
                    allocation_legality::compute::FunctionLegalityInputs {
                        function_index: index,
                        function: &ranges,
                        blocks: &function.blocks,
                        evex_eligible: &scratch.evex_eligible,
                        availability,
                        physical,
                        reservations,
                        previous: None,
                    },
                );
                match legality_result {
                    Ok(legality) => (Some(Arc::new(legality)), None),
                    Err(AllocationLegalityError::NoCandidateViews {
                        function: func_index,
                        register,
                        block,
                        point,
                    }) => (
                        None,
                        Some(NoCandidateViewsSite {
                            function: func_index,
                            register,
                            block,
                            point,
                        }),
                    ),
                    Err(error) => return Err(RecoveryReanalysisError::Legality(error)),
                }
            };
            Ok::<_, RecoveryReanalysisError>((
                PartialFunctionFacts {
                    liveness,
                    ranges,
                    legality: legality.0,
                    flags: pack_function_flags(materialized, function_unchanged, false),
                },
                legality.1,
            ))
        };
        let mut scratch = ReanalysisScratch::default();
        let mut functions = Vec::with_capacity(count);
        let mut no_candidate_views = Vec::new();
        for index in 0..count {
            let (entry, missing) = analyze(index, &mut scratch)?;
            functions.push(entry);
            if let Some(site) = missing {
                no_candidate_views.push(site);
            }
        }
        Ok(Self {
            selected: selected.shared_selected_plan(),
            availability: availability.receipt().identity(),
            functions,
            no_candidate_views,
        })
    }

    pub fn no_candidate_views(&self) -> &[NoCandidateViewsSite] {
        &self.no_candidate_views
    }

    pub fn into_unsealed(
        mut self,
        selected: Arc<selected_instructions::SelectedInstructionPlan>,
        updates: impl IntoIterator<
            Item = (
                usize,
                Arc<selected_instructions::FunctionLiveness>,
                bool,
                Arc<selected_instructions::FunctionLiveRanges>,
                Arc<register_homes::FunctionAllocationLegality>,
            ),
        >,
    ) -> Result<UnsealedRecoveryFacts, AllocationLegalityError> {
        self.selected = selected;
        for (index, liveness, materialized, ranges, legality) in updates {
            let Some(slot) = self.functions.get_mut(index) else {
                return Err(AllocationLegalityError::RootMismatch);
            };
            slot.liveness = liveness;
            slot.ranges = ranges;
            slot.legality = Some(legality);
            slot.flags = pack_function_flags(materialized, false, false);
        }
        let count = self.functions.len();
        let mut liveness_functions = Vec::with_capacity(count);
        let mut range_functions = Vec::with_capacity(count);
        let mut legality_functions = Vec::with_capacity(count);
        let mut function_flags = Vec::with_capacity(count);
        for slot in self.functions {
            let legality = slot.legality.ok_or(AllocationLegalityError::RootMismatch)?;
            liveness_functions.push(slot.liveness);
            range_functions.push(slot.ranges);
            legality_functions.push(legality);
            function_flags.push(slot.flags & !FLAG_LEGALITY_CARRIED);
        }
        Ok(UnsealedRecoveryFacts {
            selected: self.selected,
            availability: self.availability,
            liveness_functions,
            range_functions,
            legality_functions,
            function_flags,
            arch_unit_filter_active: false,
        })
    }
}

impl ReanalysisScratch {
    fn function_ranges(
        &mut self,
        index: usize,
        function: &selected_instructions::SelectedFunction,
        abi: Option<&target_vocabulary::LegalizedFunctionAbi>,
        unit_filter: Option<register_model::RegisterMask>,
    ) -> Result<selected_instructions::FunctionLiveRanges, RecoveryReanalysisError> {
        Self::ranges_with_flow(
            &mut self.flow,
            &mut self.from_flow,
            index,
            function,
            abi,
            unit_filter,
            false,
        )
    }

    fn ranges_with_flow(
        flow_scratch: &mut liveness::compute::FlowScratch,
        from_flow: &mut live_ranges::compute::FromFlowScratch,
        index: usize,
        function: &selected_instructions::SelectedFunction,
        abi: Option<&target_vocabulary::LegalizedFunctionAbi>,
        unit_filter: Option<register_model::RegisterMask>,
        defer_interference: bool,
    ) -> Result<selected_instructions::FunctionLiveRanges, RecoveryReanalysisError> {
        let mut flow = flow_scratch.take_flow();
        liveness::compute::compute_function_flow_compact_into(
            &mut flow,
            index,
            function,
            unit_filter,
            flow_scratch,
        )
        .map_err(RecoveryReanalysisError::Liveness)?;
        let ranges = from_flow.compute_function_with_unit_filter(
            index,
            function,
            &flow,
            abi,
            unit_filter,
            defer_interference,
        );
        liveness::compute::recycle_function_flow(flow_scratch, flow);
        ranges.map_err(RecoveryReanalysisError::Ranges)
    }
}

pub fn reanalyze_single_function_legality(
    scratch: &mut ReanalysisScratch,
    selected: &impl SelectedProgramView,
    availability: &ValidatedAllocatorAvailability,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    reservations: &register_model::ValidatedRegisterReservationProfile,
) -> Result<Result<FunctionFacts, NoCandidateViewsSite>, RecoveryReanalysisError> {
    let plan = selected.selected_plan();
    if plan.functions.len() != 1
        || availability.receipt().physical() != physical.identity()
        || availability.receipt().reservations != reservations.identity()
        || plan.target != reservations.target()
    {
        return Err(RecoveryReanalysisError::Legality(
            AllocationLegalityError::RootMismatch,
        ));
    }
    analyze_function_legality(
        scratch,
        None,
        &plan.functions[0],
        &plan.contracts,
        availability,
        physical,
        reservations,
    )
}

pub struct FunctionFacts {
    pub ranges: selected_instructions::FunctionLiveRanges,
    pub legality: register_homes::FunctionAllocationLegality,
}

impl FunctionFacts {
    /// Only a rewrite shared across competing spill searches or merged back
    /// into the program needs shared ownership of these rows.
    pub fn into_shared_rows(
        self,
    ) -> (
        Arc<selected_instructions::FunctionLiveness>,
        Arc<selected_instructions::FunctionLiveRanges>,
        Arc<register_homes::FunctionAllocationLegality>,
    ) {
        let liveness = selected_instructions::FunctionLiveness {
            machine: self.ranges.machine,
            entry_definitions: Vec::new(),
            operand_positions: arena::Arena::new(),
            blocks: Vec::new(),
        };
        (
            Arc::new(liveness),
            Arc::new(self.ranges),
            Arc::new(self.legality),
        )
    }

    pub fn into_recovery(
        self,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
    ) -> UnsealedRecoveryFacts {
        let (liveness, ranges, legality) = self.into_shared_rows();
        UnsealedRecoveryFacts {
            selected: selected.shared_selected_plan(),
            availability: availability.receipt().identity(),
            liveness_functions: vec![liveness],
            range_functions: vec![ranges],
            legality_functions: vec![legality],
            function_flags: vec![0],
            arch_unit_filter_active: true,
        }
    }
}

pub fn analyze_function_legality(
    scratch: &mut ReanalysisScratch,
    flow: Option<&mut liveness::compute::FlowScratch>,
    function: &selected_instructions::SelectedFunction,
    contracts: &selected_instructions::SelectedProgramContracts,
    availability: &ValidatedAllocatorAvailability,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    reservations: &register_model::ValidatedRegisterReservationProfile,
) -> Result<Result<FunctionFacts, NoCandidateViewsSite>, RecoveryReanalysisError> {
    let result = scratch.analyze_for_placement(
        flow,
        function,
        contracts,
        availability,
        physical,
        reservations,
    )?;
    Ok(result.map(|mut facts| {
        facts.ranges.interference = scratch.placement_interference(&facts.ranges).materialize();
        facts
    }))
}

impl ReanalysisScratch {
    /// Borrow the last placement's graph until the next analysis. The
    /// caller must materialize it before passing the ranges to recovery.
    pub fn placement_interference<'a>(
        &'a self,
        ranges: &'a selected_instructions::FunctionLiveRanges,
    ) -> live_ranges::compute::InterferenceView<'a> {
        self.from_flow.interference(ranges)
    }

    /// Streamed placement consumes the graph from this workspace. The
    /// published interference column stays empty until recovery needs it.
    pub fn analyze_for_placement(
        &mut self,
        flow: Option<&mut liveness::compute::FlowScratch>,
        function: &selected_instructions::SelectedFunction,
        contracts: &selected_instructions::SelectedProgramContracts,
        availability: &ValidatedAllocatorAvailability,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        reservations: &register_model::ValidatedRegisterReservationProfile,
    ) -> Result<Result<FunctionFacts, NoCandidateViewsSite>, RecoveryReanalysisError> {
        let scratch = self;
        if availability.receipt().physical() != physical.identity()
            || availability.receipt().reservations != reservations.identity()
        {
            return Err(RecoveryReanalysisError::Legality(
                AllocationLegalityError::RootMismatch,
            ));
        }
        let abi = contracts.function_abi(function.machine);
        let unit_filter = availability.function_used_unit_mask(function);
        let ranges = ReanalysisScratch::ranges_with_flow(
            flow.unwrap_or(&mut scratch.flow),
            &mut scratch.from_flow,
            0,
            function,
            abi,
            unit_filter,
            true,
        )?;
        if reservations.target().architecture == target::Architecture::X86_64
            && function
                .opt_flags()
                .contains(selected_instructions::FunctionOptFlags::HAS_PACKED)
        {
            allocation_legality::compute::EvexVl::single(
                function,
                contracts,
                reservations.target().architecture,
                &mut scratch.evex_eligible,
                &mut scratch.evex_scratch,
            );
        } else {
            scratch.evex_eligible.clear();
        }
        match scratch.legality.compute_function(
            allocation_legality::compute::FunctionLegalityInputs {
                function_index: 0,
                function: &ranges,
                blocks: &function.blocks,
                evex_eligible: &scratch.evex_eligible,
                availability,
                physical,
                reservations,
                previous: None,
            },
        ) {
            Ok(legality) => Ok(Ok(FunctionFacts { ranges, legality })),
            Err(AllocationLegalityError::NoCandidateViews {
                function: func_index,
                register,
                block,
                point,
            }) => Ok(Err(NoCandidateViewsSite {
                function: func_index,
                register,
                block,
                point,
            })),
            Err(error) => Err(RecoveryReanalysisError::Legality(error)),
        }
    }
}

#[derive(Clone)]
pub struct UnsealedRecoveryFacts {
    selected: Arc<selected_instructions::SelectedInstructionPlan>,
    availability: register_homes::AllocatorAvailabilityIdentity,
    liveness_functions: Vec<Arc<selected_instructions::FunctionLiveness>>, // Empty placeholder when `FLAG_LIVENESS_MATERIALIZED` is clear.
    range_functions: Vec<Arc<selected_instructions::FunctionLiveRanges>>,
    legality_functions: Vec<Arc<register_homes::FunctionAllocationLegality>>,
    function_flags: Vec<u8>, // Packed `FLAG_LIVENESS_MATERIALIZED | FLAG_RANGE_CARRIED | FLAG_LEGALITY_CARRIED`.
    arch_unit_filter_active: bool,
}

/// Per-function tables that [`UnsealedRecoveryFacts::replace_functions`]
/// superseded. The caller releases them, since freeing one large function's
/// tables takes long enough to be worth spreading over the workers.
pub struct ReplacedRecoveryFacts {
    functions: Vec<(
        Arc<selected_instructions::FunctionLiveness>,
        Arc<selected_instructions::FunctionLiveRanges>,
        Arc<register_homes::FunctionAllocationLegality>,
    )>,
}

impl ReplacedRecoveryFacts {
    pub fn parallel_drop(self) {
        drop(self);
    }
}

impl ReanalysisScratch {
    /// Recomputes facts only for functions whose selected body changed
    /// between `previous` and `selected`, reusing `self`'s buffers across rounds.
    pub fn reanalyze_changed_functions(
        &mut self,
        current: &UnsealedRecoveryFacts,
        previous: &impl SelectedProgramView,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        reservations: &register_model::ValidatedRegisterReservationProfile,
    ) -> Result<UnsealedRecoveryFacts, RecoveryReanalysisError> {
        if !current.belongs_to(previous)
            || availability.receipt().physical() != physical.identity()
            || availability.receipt().reservations != reservations.identity()
            || selected.selected_plan().target != reservations.target()
        {
            return Err(RecoveryReanalysisError::Legality(
                AllocationLegalityError::RootMismatch,
            ));
        }
        let prev_plan = previous.selected_plan();
        let next_plan = selected.selected_plan();
        let count = next_plan.functions.len();
        let availability_unchanged = current.availability == availability.receipt().identity();
        let skip_single_non_packed_evex = count == 1
            && prev_plan.functions.len() == 1
            && !next_plan.functions[0]
                .opt_flags()
                .contains(selected_instructions::FunctionOptFlags::HAS_PACKED)
            && !prev_plan.functions[0]
                .opt_flags()
                .contains(selected_instructions::FunctionOptFlags::HAS_PACKED);
        self.next_probes.clear();
        let evex_pair = if skip_single_non_packed_evex {
            self.next_probes.push(None);
            None
        } else {
            self.prev_probes.clear();
            self.prev_probes.extend(
                current
                    .function_flags
                    .iter()
                    .map(|&flags| decode_probe_bits(flags)),
            );
            self.next_probes.resize(count, None);
            Some(
                allocation_legality::compute::EvexVl::new_pair_with_known_probes(
                    prev_plan,
                    next_plan,
                    &self.prev_probes,
                    &mut self.next_probes,
                ),
            )
        };
        let filter_arch_units = current.arch_unit_filter_active;
        let mut next = UnsealedRecoveryFacts {
            selected: selected.shared_selected_plan(),
            availability: availability.receipt().identity(),
            liveness_functions: Vec::with_capacity(count),
            range_functions: Vec::with_capacity(count),
            legality_functions: Vec::with_capacity(count),
            function_flags: Vec::with_capacity(count),
            arch_unit_filter_active: filter_arch_units,
        };
        let analyze = |index: usize, scratch: &mut ReanalysisScratch| {
            let function = &next_plan.functions[index];
            let abi = next_plan.contracts.function_abi(function.machine);
            let function_unchanged = (prev_plan
                .functions
                .shares_function_storage(&next_plan.functions, index)
                || prev_plan.functions.get(index).is_some_and(|previous| {
                    previous.machine == function.machine
                        && previous.blocks.len() == function.blocks.len()
                        && previous.virtual_registers.len() == function.virtual_registers.len()
                        && previous == function
                }))
                && (Arc::ptr_eq(&prev_plan.contracts, &next_plan.contracts)
                    || prev_plan.contracts.function_abi(function.machine) == abi);
            let prior_flags = current.function_flags.get(index).copied().unwrap_or(0);
            let mut computed_unit_filter: Option<Option<register_model::RegisterMask>> = None;
            let (liveness, materialized, ranges) = if function_unchanged {
                (
                    Arc::clone(&current.liveness_functions[index]),
                    (prior_flags & FLAG_LIVENESS_MATERIALIZED) != 0,
                    Arc::clone(&current.range_functions[index]),
                )
            } else {
                let unit_filter = if filter_arch_units {
                    availability.function_used_unit_mask(function)
                } else {
                    None
                };
                computed_unit_filter = Some(unit_filter);
                let ranges = scratch.function_ranges(index, function, abi, unit_filter)?;
                let placeholder = selected_instructions::FunctionLiveness {
                    machine: function.machine,
                    entry_definitions: Vec::new(),
                    operand_positions: arena::Arena::new(),
                    blocks: Vec::new(),
                };
                (Arc::new(placeholder), false, Arc::new(ranges))
            };
            let range_carried = function_unchanged && (prior_flags & FLAG_RANGE_CARRIED) != 0;
            // Changing a caller can change a private callee's VL proof.
            let evex_unchanged = if let Some((previous_evex, evex)) = &evex_pair {
                evex.entry_features(index) == previous_evex.entry_features(index)
            } else {
                !(skip_single_non_packed_evex)
            };
            let (legality, legality_carried) =
                if function_unchanged && availability_unchanged && evex_unchanged {
                    (
                        Arc::clone(&current.legality_functions[index]),
                        (prior_flags & FLAG_LEGALITY_CARRIED) != 0,
                    )
                } else {
                    let unit_filter_unchanged = !filter_arch_units
                        || prev_plan.functions.get(index).is_some_and(|prev_fn| {
                            let curr_filter = computed_unit_filter
                                .unwrap_or_else(|| availability.function_used_unit_mask(function));
                            availability.function_used_unit_mask(prev_fn) == curr_filter
                        });
                    let prior = current
                        .range_functions
                        .get(index)
                        .zip(current.legality_functions.get(index))
                        .filter(|_| availability_unchanged && unit_filter_unchanged)
                        .map(|(ranges, legality)| (ranges.as_ref(), legality.as_ref()));
                    if let Some((_, evex)) = &evex_pair
                        && function
                            .opt_flags()
                            .contains(selected_instructions::FunctionOptFlags::HAS_PACKED)
                    {
                        evex.eligible_into(
                            index,
                            &mut scratch.evex_eligible,
                            &mut scratch.evex_scratch,
                        );
                    } else {
                        scratch.evex_eligible.clear();
                    }
                    let legality = scratch
                        .legality
                        .compute_function(allocation_legality::compute::FunctionLegalityInputs {
                            function_index: index,
                            function: &ranges,
                            blocks: &function.blocks,
                            evex_eligible: &scratch.evex_eligible,
                            availability,
                            physical,
                            reservations,
                            previous: prior,
                        })
                        .map_err(RecoveryReanalysisError::Legality)?;
                    (Arc::new(legality), false)
                };
            let known_probe = scratch.next_probes.get(index).copied().flatten();
            Ok::<_, RecoveryReanalysisError>((
                liveness,
                ranges,
                legality,
                pack_function_flags(materialized, range_carried, legality_carried)
                    | probe_bits(known_probe),
            ))
        };
        for index in 0..count {
            let (liveness, ranges, legality, flags) = analyze(index, self)?;
            next.liveness_functions.push(liveness);
            next.range_functions.push(ranges);
            next.legality_functions.push(legality);
            next.function_flags.push(flags);
        }
        Ok(next)
    }
}

impl UnsealedRecoveryFacts {
    pub fn from_validated(
        liveness: &ValidatedLiveness,
        ranges: &ValidatedLiveRanges,
        legality: &ValidatedAllocationLegality,
    ) -> Self {
        let plan = &liveness.plan().selected;
        let function_flags = liveness
            .plan()
            .functions
            .iter()
            .enumerate()
            .map(|(function_index, function_liveness)| {
                let materialized = plan.functions.get(function_index).is_some_and(|function| {
                    function_liveness.blocks.len() == function.blocks.len()
                });
                pack_function_flags(materialized, true, true)
            })
            .collect();
        Self {
            selected: Arc::clone(plan),
            availability: legality.plan().allocator_availability,
            liveness_functions: liveness.plan().functions.clone(),
            range_functions: ranges.plan().functions.clone(),
            legality_functions: legality.plan().functions.clone(),
            function_flags,
            arch_unit_filter_active: false,
        }
    }

    pub fn range_functions(&self) -> &[Arc<selected_instructions::FunctionLiveRanges>] {
        &self.range_functions
    }

    pub fn legality_functions(&self) -> &[Arc<register_homes::FunctionAllocationLegality>] {
        &self.legality_functions
    }

    /// Recomputes facts only for functions whose selected body changed
    /// between `previous` and `selected`.
    pub fn reanalyze_changed_functions(
        &self,
        previous: &impl SelectedProgramView,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        reservations: &register_model::ValidatedRegisterReservationProfile,
    ) -> Result<Self, RecoveryReanalysisError> {
        ReanalysisScratch::default().reanalyze_changed_functions(
            self,
            previous,
            selected,
            availability,
            physical,
            reservations,
        )
    }

    pub fn single_function(
        &self,
        selected: Arc<selected_instructions::SelectedInstructionPlan>,
        index: usize,
    ) -> Self {
        Self {
            selected,
            availability: self.availability,
            liveness_functions: vec![Arc::clone(&self.liveness_functions[index])],
            range_functions: vec![Arc::clone(&self.range_functions[index])],
            legality_functions: vec![Arc::clone(&self.legality_functions[index])],
            function_flags: vec![self.function_flags[index]],
            arch_unit_filter_active: self.arch_unit_filter_active,
        }
    }

    pub fn into_single_function(
        mut self,
    ) -> (
        Arc<selected_instructions::FunctionLiveness>,
        bool,
        Arc<selected_instructions::FunctionLiveRanges>,
        Arc<register_homes::FunctionAllocationLegality>,
    ) {
        (
            self.liveness_functions.swap_remove(0),
            (self.function_flags.swap_remove(0) & FLAG_LIVENESS_MATERIALIZED) != 0,
            self.range_functions.swap_remove(0),
            self.legality_functions.swap_remove(0),
        )
    }

    pub fn replace_functions(
        mut self,
        selected: Arc<selected_instructions::SelectedInstructionPlan>,
        updates: impl IntoIterator<
            Item = (
                usize,
                Arc<selected_instructions::FunctionLiveness>,
                bool,
                Arc<selected_instructions::FunctionLiveRanges>,
                Arc<register_homes::FunctionAllocationLegality>,
            ),
        >,
    ) -> (Self, ReplacedRecoveryFacts) {
        self.selected = selected;
        let mut replaced = ReplacedRecoveryFacts {
            functions: Vec::new(),
        };
        for (index, liveness, materialized, ranges, legality) in updates {
            replaced.functions.push((
                std::mem::replace(&mut self.liveness_functions[index], liveness),
                std::mem::replace(&mut self.range_functions[index], ranges),
                std::mem::replace(&mut self.legality_functions[index], legality),
            ));
            self.function_flags[index] = pack_function_flags(materialized, false, false);
        }
        (self, replaced)
    }

    fn belongs_to(&self, selected: &impl SelectedProgramView) -> bool {
        let count = selected.selected_plan().functions.len();
        self.liveness_functions.len() == count
            && self.range_functions.len() == count
            && self.legality_functions.len() == count
            && self.function_flags.len() == count
            && (Arc::ptr_eq(&self.selected, &selected.shared_selected_plan())
                || *self.selected == *selected.selected_plan())
    }

    pub fn seal(
        self,
        anchor_selected: &impl SelectedProgramView,
        anchor_ranges: &ValidatedLiveRanges,
        anchor_legality: Option<&ValidatedAllocationLegality>,
        target: RecoverySealTarget<'_, impl SelectedProgramView>,
    ) -> Result<
        (
            ValidatedLiveness,
            ValidatedLiveRanges,
            ValidatedAllocationLegality,
        ),
        AllocationLegalityError,
    > {
        if !self.belongs_to(target.selected)
            || self.availability != target.availability.receipt().identity()
            || target.availability.receipt().register_environment() != target.register_environment
        {
            return Err(AllocationLegalityError::RootMismatch);
        }
        let anchor_plan = anchor_selected.selected_plan();
        let next_plan = target.selected.selected_plan();
        // A function whose body and range rows are unchanged keeps the
        // anchor's range counts; legality rows are carried only when an
        // anchor legality analysis is available.
        let range_carried: Vec<bool> = next_plan
            .functions
            .iter()
            .enumerate()
            .map(|(index, function)| {
                (anchor_plan
                    .functions
                    .shares_function_storage(&next_plan.functions, index)
                    || anchor_plan.functions.get(index) == Some(function))
                    && anchor_ranges
                        .plan()
                        .functions
                        .get(index)
                        .is_some_and(|anchor_fn| {
                            self.range_functions.get(index).is_some_and(|current_fn| {
                                Arc::ptr_eq(anchor_fn, current_fn) || anchor_fn == current_fn
                            })
                        })
            })
            .collect();
        let (legality_carried, legality_counts) = match anchor_legality {
            Some(anchor_legality) => {
                let carried = range_carried
                    .iter()
                    .enumerate()
                    .map(|(index, &range_ok)| {
                        range_ok
                            && anchor_legality.plan().functions.get(index).is_some_and(
                                |anchor_fn| {
                                    self.legality_functions
                                        .get(index)
                                        .is_some_and(|current_fn| {
                                            Arc::ptr_eq(anchor_fn, current_fn)
                                                || anchor_fn == current_fn
                                        })
                                },
                            )
                    })
                    .collect();
                (carried, anchor_legality.function_counts.as_ref())
            }
            None => (Vec::new(), &[][..]),
        };
        self.seal_carried(
            &range_carried,
            anchor_ranges.function_counts.as_ref(),
            &legality_carried,
            legality_counts,
            target,
        )
    }

    /// Seal recovery facts using only the anchor's retained validation counts,
    /// allowing the caller to drop the pre-recovery selected program, liveness,
    /// and live-range tables before recovery runs.
    pub fn seal_from_anchor_counts(
        self,
        anchor_range_counts: &LiveRangeAnchorCounts,
        anchor_legality_counts: Option<&AllocationLegalityAnchorCounts>,
        target: RecoverySealTarget<'_, impl SelectedProgramView>,
    ) -> Result<
        (
            ValidatedLiveness,
            ValidatedLiveRanges,
            ValidatedAllocationLegality,
        ),
        AllocationLegalityError,
    > {
        let range_carried: Vec<bool> = self
            .function_flags
            .iter()
            .map(|&flags| (flags & FLAG_RANGE_CARRIED) != 0)
            .collect();
        let (legality_carried, legality_counts) = match anchor_legality_counts {
            Some(counts) => (
                self.function_flags
                    .iter()
                    .map(|&flags| (flags & FLAG_LEGALITY_CARRIED) != 0)
                    .collect(),
                counts.0.as_ref(),
            ),
            None => (Vec::new(), &[][..]),
        };
        self.seal_carried(
            &range_carried,
            anchor_range_counts.0.as_ref(),
            &legality_carried,
            legality_counts,
            target,
        )
    }

    fn seal_carried(
        self,
        range_carried: &[bool],
        anchor_range_counts: &[live_ranges::validate::FunctionCounts],
        legality_carried: &[bool],
        anchor_legality_counts: &[allocation_legality::validate::FunctionCounts],
        target: RecoverySealTarget<'_, impl SelectedProgramView>,
    ) -> Result<
        (
            ValidatedLiveness,
            ValidatedLiveRanges,
            ValidatedAllocationLegality,
        ),
        AllocationLegalityError,
    > {
        let RecoverySealTarget {
            selected,
            availability,
            register_environment,
            materialize_liveness,
        } = target;
        if !self.belongs_to(selected)
            || self.availability != availability.receipt().identity()
            || availability.receipt().register_environment() != register_environment
        {
            return Err(AllocationLegalityError::RootMismatch);
        }
        let next_plan = selected.selected_plan();
        let mut liveness_functions = self.liveness_functions;
        if materialize_liveness {
            let unmaterialized: Vec<usize> = self
                .function_flags
                .iter()
                .enumerate()
                .filter_map(|(index, &flags)| {
                    ((flags & FLAG_LIVENESS_MATERIALIZED) == 0).then_some(index)
                })
                .collect();
            if !unmaterialized.is_empty() {
                let compute_one = |index: usize| {
                    liveness::compute::compute_function(index, &next_plan.functions[index])
                        .map(|live| (index, Arc::new(live)))
                };
                let computed: Vec<_> = unmaterialized.into_iter().map(compute_one).collect();
                for result in computed {
                    let (index, live) =
                        result.map_err(|_| AllocationLegalityError::RootMismatch)?;
                    liveness_functions[index] = live;
                }
            }
        }
        let liveness_plan = selected_instructions::LivenessPlan {
            selected: selected.shared_selected_plan(),
            optimization_unit: selected.optimization_unit_identity(),
            work_schedule: selected.work_schedule_identity(),
            target: next_plan.target,
            functions: liveness_functions,
        };
        let validated_liveness = liveness::validate::admit_validated_liveness(liveness_plan);
        let range_plan = selected_instructions::LiveRangePlan {
            selected: selected.shared_selected_plan(),
            optimization_unit: selected.optimization_unit_identity(),
            work_schedule: selected.work_schedule_identity(),
            target: next_plan.target,
            functions: self.range_functions,
        };
        let legality_plan = register_homes::AllocationLegalityPlan {
            selected: selected.shared_selected_plan(),
            register_environment,
            allocator_availability: availability.receipt().identity(),
            functions: self.legality_functions,
        };
        let validated_ranges =
            live_ranges::validate::admit(range_plan, range_carried, anchor_range_counts);
        let validated_legality = allocation_legality::validate::admit(
            legality_plan,
            legality_carried,
            anchor_legality_counts,
        )?;
        Ok((validated_liveness, validated_ranges, validated_legality))
    }
}

/// Target selected program, allocator availability, register environment, and
/// liveness materialization policy for sealing [`UnsealedRecoveryFacts`].
pub struct RecoverySealTarget<'a, S: SelectedProgramView> {
    pub selected: &'a S,
    pub availability: &'a ValidatedAllocatorAvailability,
    pub register_environment: register_model::TargetRegisterEnvironmentIdentity,
    pub materialize_liveness: bool,
}

/// Liveness, live ranges and allocation legality for `selected`, a rewrite of
/// `previous`, given `previous`'s validated facts. Only the functions whose
/// selected body changed are recomputed; every other function keeps its rows
/// and counts. The result equals a fresh `analyze_liveness`,
/// `analyze_live_ranges` and `analyze_allocation_legality` over `selected`.
///
/// A rewrite pass that commits one change at a time and needs sealed facts
/// after each commit uses this instead of reanalyzing the whole program.
pub fn reanalyze_rewritten_functions(
    previous: &impl SelectedProgramView,
    liveness: &ValidatedLiveness,
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    selected: &impl SelectedProgramView,
    availability: &ValidatedAllocatorAvailability,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<
    (
        ValidatedLiveness,
        ValidatedLiveRanges,
        ValidatedAllocationLegality,
    ),
    RecoveryReanalysisError,
> {
    UnsealedRecoveryFacts::from_validated(liveness, ranges, legality)
        .reanalyze_changed_functions(
            previous,
            selected,
            availability,
            environment.physical(),
            environment.reservations(),
        )?
        .seal(
            previous,
            ranges,
            Some(legality),
            RecoverySealTarget {
                selected,
                availability,
                register_environment: environment.identity(),
                materialize_liveness: true,
            },
        )
        .map_err(RecoveryReanalysisError::Legality)
}
