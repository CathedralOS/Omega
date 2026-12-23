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

#[derive(Clone)]
pub struct PartialLegalityRecoveryFacts {
    selected: Arc<selected_instructions::SelectedInstructionPlan>,
    availability: register_homes::AllocatorAvailabilityIdentity,
    liveness_functions: Vec<Arc<selected_instructions::FunctionLiveness>>, // Empty placeholder when `liveness_materialized[i]` is `false`.
    liveness_materialized: Vec<bool>, // `false` for recomputed functions whose full `FunctionLiveness` is deferred until `seal_inner`.
    range_functions: Vec<Arc<selected_instructions::FunctionLiveRanges>>,
    range_carried_from_anchor: Vec<bool>, // `true` while function `i` still holds the untouched anchor live ranges.
    legality_functions: Vec<Option<Arc<register_homes::FunctionAllocationLegality>>>, // `None` for functions that hit `NoCandidateViews`.
    no_candidate_views: Vec<NoCandidateViewsSite>,
}

impl PartialLegalityRecoveryFacts {
    pub fn analyze_from_live_ranges(
        base_liveness: &ValidatedLiveness,
        base_ranges: &ValidatedLiveRanges,
        previous: &impl SelectedProgramView,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        reservations: &register_model::ValidatedRegisterReservationProfile,
    ) -> Result<Self, RecoveryReanalysisError> {
        Self::analyze_from_live_ranges_reusing(
            base_liveness,
            base_ranges,
            previous,
            selected,
            availability,
            physical,
            reservations,
            &[],
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn analyze_from_live_ranges_reusing(
        base_liveness: &ValidatedLiveness,
        base_ranges: &ValidatedLiveRanges,
        previous: &impl SelectedProgramView,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        reservations: &register_model::ValidatedRegisterReservationProfile,
        cached_legality: &[Option<Arc<register_homes::FunctionAllocationLegality>>],
    ) -> Result<Self, RecoveryReanalysisError> {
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
        let count = next_plan.functions.len();
        let base_liveness_functions = &base_liveness.plan().functions;
        let base_range_functions = &base_ranges.plan().functions;
        let (previous_evex, evex) =
            if !cached_legality.is_empty() && count > 1 && worker_budget::current_workers() > 1 {
                let (prev, next) = worker_budget::join(
                    || allocation_legality::compute::EvexVl::new(prev_plan),
                    || allocation_legality::compute::EvexVl::new(next_plan),
                );
                (Some(prev), next)
            } else {
                (
                    (!cached_legality.is_empty())
                        .then(|| allocation_legality::compute::EvexVl::new(prev_plan)),
                    allocation_legality::compute::EvexVl::new(next_plan),
                )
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
                let flow = liveness::compute::compute_function_flow_compact_with_scratch(
                    index,
                    function,
                    &mut scratch.flow,
                )
                .map_err(RecoveryReanalysisError::Liveness)?;
                let ranges = live_ranges::compute::compute_function_from_flow_with_scratch(
                    index,
                    function,
                    &flow,
                    abi,
                    &mut scratch.from_flow,
                )
                .map_err(RecoveryReanalysisError::Ranges)?;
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
                match allocation_legality::compute::compute_function_reusing(
                    index,
                    &ranges,
                    &function.blocks,
                    &evex.eligible(index),
                    availability,
                    physical,
                    reservations,
                    None,
                ) {
                    Ok(legality) => {
                        allocation_legality::validate::count_function(&legality, index)
                            .map_err(RecoveryReanalysisError::Legality)?;
                        (Some(Arc::new(legality)), None)
                    }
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
                liveness,
                materialized,
                ranges,
                function_unchanged,
                legality,
            ))
        };
        let functions: Vec<_> = if count > 1 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            // Schedule largest virtual-register counts first (LPT) so heavy modified
            // functions start immediately instead of forming a worker tail.
            let mut order: Vec<usize> = (0..count).collect();
            order.sort_unstable_by(|&left, &right| {
                let left_fn = &next_plan.functions[left];
                let right_fn = &next_plan.functions[right];
                (
                    right_fn.virtual_registers.len(),
                    right_fn.blocks.len(),
                    left,
                )
                    .cmp(&(
                        left_fn.virtual_registers.len(),
                        left_fn.blocks.len(),
                        right,
                    ))
            });
            let mut indexed: Vec<_> = order
                .into_par_iter()
                .with_max_len(1)
                .map_init(ReanalysisScratch::default, |scratch, index| {
                    (index, analyze(index, scratch))
                })
                .collect();
            indexed.sort_unstable_by_key(|(index, _)| *index);
            indexed.into_iter().map(|(_, result)| result).collect()
        } else {
            let mut scratch = ReanalysisScratch::default();
            (0..count)
                .map(|index| analyze(index, &mut scratch))
                .collect()
        };
        let mut liveness_functions = Vec::with_capacity(count);
        let mut liveness_materialized = Vec::with_capacity(count);
        let mut range_functions = Vec::with_capacity(count);
        let mut range_carried_from_anchor = Vec::with_capacity(count);
        let mut legality_functions = Vec::with_capacity(count);
        let mut no_candidate_views = Vec::new();
        for result in functions {
            let (liveness, materialized, ranges, carried, (legality, missing)) = result?;
            liveness_functions.push(liveness);
            liveness_materialized.push(materialized);
            range_functions.push(ranges);
            range_carried_from_anchor.push(carried);
            legality_functions.push(legality);
            if let Some(site) = missing {
                no_candidate_views.push(site);
            }
        }
        Ok(Self {
            selected: selected.shared_selected_plan(),
            availability: availability.receipt().identity(),
            liveness_functions,
            liveness_materialized,
            range_functions,
            range_carried_from_anchor,
            legality_functions,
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
            if index >= self.legality_functions.len() {
                return Err(AllocationLegalityError::RootMismatch);
            }
            self.liveness_functions[index] = liveness;
            self.liveness_materialized[index] = materialized;
            self.range_functions[index] = ranges;
            self.range_carried_from_anchor[index] = false;
            self.legality_functions[index] = Some(legality);
        }
        let legality_functions = self
            .legality_functions
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or(AllocationLegalityError::RootMismatch)?;
        let count = legality_functions.len();
        Ok(UnsealedRecoveryFacts {
            selected: self.selected,
            availability: self.availability,
            liveness_functions: self.liveness_functions,
            liveness_materialized: self.liveness_materialized,
            range_functions: self.range_functions,
            range_carried_from_anchor: self.range_carried_from_anchor,
            legality_functions,
            legality_carried_from_anchor: vec![false; count],
        })
    }
}

pub fn reanalyze_single_function_legality(
    selected: &impl SelectedProgramView,
    availability: &ValidatedAllocatorAvailability,
    physical: &register_model::ValidatedPhysicalRegisterModel,
    reservations: &register_model::ValidatedRegisterReservationProfile,
) -> Result<Result<UnsealedRecoveryFacts, NoCandidateViewsSite>, RecoveryReanalysisError> {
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
    let function = &plan.functions[0];
    let abi = plan.contracts.function_abi(function.machine);
    let flow = liveness::compute::compute_function_flow_compact(0, function)
        .map_err(RecoveryReanalysisError::Liveness)?;
    let ranges = live_ranges::compute::compute_function_from_flow(0, function, &flow, abi)
        .map_err(RecoveryReanalysisError::Ranges)?;
    match allocation_legality::compute::compute_function_reusing(
        0,
        &ranges,
        &function.blocks,
        &allocation_legality::compute::EvexVl::new(plan).eligible(0),
        availability,
        physical,
        reservations,
        None,
    ) {
        Ok(legality) => {
            allocation_legality::validate::count_function(&legality, 0)
                .map_err(RecoveryReanalysisError::Legality)?;
            let placeholder = selected_instructions::FunctionLiveness {
                machine: function.machine,
                entry_definitions: Vec::new(),
                operand_positions: arena::Arena::new(),
                blocks: Vec::new(),
            };
            Ok(Ok(UnsealedRecoveryFacts {
                selected: selected.shared_selected_plan(),
                availability: availability.receipt().identity(),
                liveness_functions: vec![Arc::new(placeholder)],
                liveness_materialized: vec![false],
                range_functions: vec![Arc::new(ranges)],
                range_carried_from_anchor: vec![false],
                legality_functions: vec![Arc::new(legality)],
                legality_carried_from_anchor: vec![false],
            }))
        }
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

#[derive(Clone)]
pub struct UnsealedRecoveryFacts {
    selected: Arc<selected_instructions::SelectedInstructionPlan>,
    availability: register_homes::AllocatorAvailabilityIdentity,
    liveness_functions: Vec<Arc<selected_instructions::FunctionLiveness>>, // Empty placeholder when `liveness_materialized[i]` is `false`.
    liveness_materialized: Vec<bool>, // `false` for functions rebuilt via compact flow; materialized on demand in `seal_inner`.
    range_functions: Vec<Arc<selected_instructions::FunctionLiveRanges>>,
    range_carried_from_anchor: Vec<bool>, // `true` while function `i` still holds the untouched anchor live ranges.
    legality_functions: Vec<Arc<register_homes::FunctionAllocationLegality>>,
    legality_carried_from_anchor: Vec<bool>, // `true` while function `i` still holds the untouched anchor legality.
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
        use worker_budget::prelude::*;
        self.functions.into_par_iter().for_each(drop);
    }
}

impl UnsealedRecoveryFacts {
    pub fn from_validated(
        liveness: &ValidatedLiveness,
        ranges: &ValidatedLiveRanges,
        legality: &ValidatedAllocationLegality,
    ) -> Self {
        let plan = &liveness.plan().selected;
        let count = liveness.plan().functions.len();
        let liveness_materialized = liveness
            .plan()
            .functions
            .iter()
            .enumerate()
            .map(|(function_index, function_liveness)| {
                plan.functions
                    .get(function_index)
                    .is_some_and(|function| function_liveness.blocks.len() == function.blocks.len())
            })
            .collect();
        Self {
            selected: Arc::clone(plan),
            availability: legality.plan().allocator_availability,
            liveness_functions: liveness.plan().functions.clone(),
            liveness_materialized,
            range_functions: ranges.plan().functions.clone(),
            range_carried_from_anchor: vec![true; count],
            legality_functions: legality.plan().functions.clone(),
            legality_carried_from_anchor: vec![true; count],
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
        let mut scratch = ReanalysisScratch::default();
        self.reanalyze_functions(
            previous,
            selected,
            availability,
            physical,
            reservations,
            &mut scratch,
        )
    }

    pub fn reanalyze_changed_functions_with_scratch(
        &self,
        previous: &impl SelectedProgramView,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        reservations: &register_model::ValidatedRegisterReservationProfile,
        scratch: &mut ReanalysisScratch,
    ) -> Result<Self, RecoveryReanalysisError> {
        self.reanalyze_functions(
            previous,
            selected,
            availability,
            physical,
            reservations,
            scratch,
        )
    }

    fn reanalyze_functions(
        &self,
        previous: &impl SelectedProgramView,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        reservations: &register_model::ValidatedRegisterReservationProfile,
        scratch: &mut ReanalysisScratch,
    ) -> Result<Self, RecoveryReanalysisError> {
        if !self.belongs_to(previous)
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
        let availability_unchanged = self.availability == availability.receipt().identity();
        let (previous_evex, evex) = if count > 1 && worker_budget::current_workers() > 1 {
            worker_budget::join(
                || allocation_legality::compute::EvexVl::new(prev_plan),
                || allocation_legality::compute::EvexVl::new(next_plan),
            )
        } else {
            (
                allocation_legality::compute::EvexVl::new(prev_plan),
                allocation_legality::compute::EvexVl::new(next_plan),
            )
        };
        let mut next = Self {
            selected: selected.shared_selected_plan(),
            availability: availability.receipt().identity(),
            liveness_functions: Vec::with_capacity(count),
            liveness_materialized: Vec::with_capacity(count),
            range_functions: Vec::with_capacity(count),
            range_carried_from_anchor: Vec::with_capacity(count),
            legality_functions: Vec::with_capacity(count),
            legality_carried_from_anchor: Vec::with_capacity(count),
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
                (
                    Arc::clone(&self.liveness_functions[index]),
                    self.liveness_materialized[index],
                    Arc::clone(&self.range_functions[index]),
                )
            } else {
                let flow = liveness::compute::compute_function_flow_compact_with_scratch(
                    index,
                    function,
                    &mut scratch.flow,
                )
                .map_err(RecoveryReanalysisError::Liveness)?;
                let ranges = live_ranges::compute::compute_function_from_flow_with_scratch(
                    index,
                    function,
                    &flow,
                    abi,
                    &mut scratch.from_flow,
                )
                .map_err(RecoveryReanalysisError::Ranges)?;
                let placeholder = selected_instructions::FunctionLiveness {
                    machine: function.machine,
                    entry_definitions: Vec::new(),
                    operand_positions: arena::Arena::new(),
                    blocks: Vec::new(),
                };
                (Arc::new(placeholder), false, Arc::new(ranges))
            };
            let range_carried = function_unchanged && self.range_carried_from_anchor[index];
            // Changing a caller can change a private callee's VL proof.
            let (legality, legality_carried) = if function_unchanged
                && availability_unchanged
                && evex.entry_features(index) == previous_evex.entry_features(index)
            {
                (
                    Arc::clone(&self.legality_functions[index]),
                    self.legality_carried_from_anchor[index],
                )
            } else {
                let prior = self
                    .range_functions
                    .get(index)
                    .zip(self.legality_functions.get(index))
                    .filter(|_| availability_unchanged)
                    .map(|(ranges, legality)| (ranges.as_ref(), legality.as_ref()));
                let legality = allocation_legality::compute::compute_function_reusing(
                    index,
                    &ranges,
                    &function.blocks,
                    &evex.eligible(index),
                    availability,
                    physical,
                    reservations,
                    prior,
                )
                .map_err(RecoveryReanalysisError::Legality)?;
                allocation_legality::validate::count_function(&legality, index)
                    .map_err(RecoveryReanalysisError::Legality)?;
                (Arc::new(legality), false)
            };
            Ok::<_, RecoveryReanalysisError>((
                liveness,
                materialized,
                ranges,
                range_carried,
                legality,
                legality_carried,
            ))
        };
        let functions: Vec<_> = if count > 1 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            let mut order: Vec<usize> = (0..count).collect();
            order.sort_unstable_by(|&left, &right| {
                let left_fn = &next_plan.functions[left];
                let right_fn = &next_plan.functions[right];
                let left_work = (left_fn.virtual_registers.len() as u64)
                    .saturating_mul(left_fn.blocks.len().max(1) as u64);
                let right_work = (right_fn.virtual_registers.len() as u64)
                    .saturating_mul(right_fn.blocks.len().max(1) as u64);
                (
                    right_work,
                    right_fn.virtual_registers.len(),
                    right_fn.blocks.len(),
                    left,
                )
                    .cmp(&(
                        left_work,
                        left_fn.virtual_registers.len(),
                        left_fn.blocks.len(),
                        right,
                    ))
            });
            let mut indexed: Vec<_> = order
                .into_par_iter()
                .with_max_len(1)
                .map_init(ReanalysisScratch::default, |worker_scratch, index| {
                    (index, analyze(index, worker_scratch))
                })
                .collect();
            indexed.sort_unstable_by_key(|(index, _)| *index);
            indexed.into_iter().map(|(_, result)| result).collect()
        } else {
            (0..count).map(|index| analyze(index, scratch)).collect()
        };
        for result in functions {
            let (liveness, materialized, ranges, range_carried, legality, legality_carried) =
                result?;
            next.liveness_functions.push(liveness);
            next.liveness_materialized.push(materialized);
            next.range_functions.push(ranges);
            next.range_carried_from_anchor.push(range_carried);
            next.legality_functions.push(legality);
            next.legality_carried_from_anchor.push(legality_carried);
        }
        Ok(next)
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
            liveness_materialized: vec![self.liveness_materialized[index]],
            range_functions: vec![Arc::clone(&self.range_functions[index])],
            range_carried_from_anchor: vec![self.range_carried_from_anchor[index]],
            legality_functions: vec![Arc::clone(&self.legality_functions[index])],
            legality_carried_from_anchor: vec![self.legality_carried_from_anchor[index]],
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
            self.liveness_materialized.swap_remove(0),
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
            self.liveness_materialized[index] = materialized;
            self.range_carried_from_anchor[index] = false;
            self.legality_carried_from_anchor[index] = false;
        }
        (self, replaced)
    }

    fn belongs_to(&self, selected: &impl SelectedProgramView) -> bool {
        let count = selected.selected_plan().functions.len();
        self.liveness_functions.len() == count
            && self.liveness_materialized.len() == count
            && self.range_functions.len() == count
            && self.range_carried_from_anchor.len() == count
            && self.legality_functions.len() == count
            && self.legality_carried_from_anchor.len() == count
            && (Arc::ptr_eq(&self.selected, &selected.shared_selected_plan())
                || *self.selected == *selected.selected_plan())
    }

    pub fn seal(
        self,
        anchor_selected: &impl SelectedProgramView,
        anchor_ranges: &ValidatedLiveRanges,
        anchor_legality: &ValidatedAllocationLegality,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        register_environment: register_model::TargetRegisterEnvironmentIdentity,
    ) -> Result<
        (
            ValidatedLiveness,
            ValidatedLiveRanges,
            ValidatedAllocationLegality,
        ),
        AllocationLegalityError,
    > {
        self.seal_inner(
            anchor_selected,
            anchor_ranges,
            Some(anchor_legality),
            selected,
            availability,
            register_environment,
            true,
        )
    }

    pub fn seal_with_liveness(
        self,
        anchor_selected: &impl SelectedProgramView,
        anchor_ranges: &ValidatedLiveRanges,
        anchor_legality: &ValidatedAllocationLegality,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        register_environment: register_model::TargetRegisterEnvironmentIdentity,
        materialize_liveness: bool,
    ) -> Result<
        (
            ValidatedLiveness,
            ValidatedLiveRanges,
            ValidatedAllocationLegality,
        ),
        AllocationLegalityError,
    > {
        self.seal_inner(
            anchor_selected,
            anchor_ranges,
            Some(anchor_legality),
            selected,
            availability,
            register_environment,
            materialize_liveness,
        )
    }

    pub fn seal_from_live_ranges(
        self,
        anchor_selected: &impl SelectedProgramView,
        anchor_ranges: &ValidatedLiveRanges,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        register_environment: register_model::TargetRegisterEnvironmentIdentity,
    ) -> Result<
        (
            ValidatedLiveness,
            ValidatedLiveRanges,
            ValidatedAllocationLegality,
        ),
        AllocationLegalityError,
    > {
        self.seal_inner(
            anchor_selected,
            anchor_ranges,
            None,
            selected,
            availability,
            register_environment,
            true,
        )
    }

    pub fn seal_from_live_ranges_with_liveness(
        self,
        anchor_selected: &impl SelectedProgramView,
        anchor_ranges: &ValidatedLiveRanges,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        register_environment: register_model::TargetRegisterEnvironmentIdentity,
        materialize_liveness: bool,
    ) -> Result<
        (
            ValidatedLiveness,
            ValidatedLiveRanges,
            ValidatedAllocationLegality,
        ),
        AllocationLegalityError,
    > {
        self.seal_inner(
            anchor_selected,
            anchor_ranges,
            None,
            selected,
            availability,
            register_environment,
            materialize_liveness,
        )
    }

    /// Seal recovery facts using only the anchor's retained validation counts,
    /// allowing the caller to drop the pre-recovery selected program, liveness,
    /// and live-range tables before recovery runs.
    #[allow(clippy::too_many_arguments)]
    pub fn seal_with_anchor_counts(
        self,
        anchor_range_counts: &LiveRangeAnchorCounts,
        anchor_legality_counts: Option<&AllocationLegalityAnchorCounts>,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        register_environment: register_model::TargetRegisterEnvironmentIdentity,
        materialize_liveness: bool,
    ) -> Result<
        (
            ValidatedLiveness,
            ValidatedLiveRanges,
            ValidatedAllocationLegality,
        ),
        AllocationLegalityError,
    > {
        let range_carried = self.range_carried_from_anchor.clone();
        let (legality_carried, legality_counts) = match anchor_legality_counts {
            Some(counts) => (self.legality_carried_from_anchor.clone(), counts.0.as_ref()),
            None => (Vec::new(), &[][..]),
        };
        self.seal_with_carried(
            &range_carried,
            anchor_range_counts.0.as_ref(),
            &legality_carried,
            legality_counts,
            selected,
            availability,
            register_environment,
            materialize_liveness,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn seal_inner(
        self,
        anchor_selected: &impl SelectedProgramView,
        anchor_ranges: &ValidatedLiveRanges,
        anchor_legality: Option<&ValidatedAllocationLegality>,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        register_environment: register_model::TargetRegisterEnvironmentIdentity,
        materialize_liveness: bool,
    ) -> Result<
        (
            ValidatedLiveness,
            ValidatedLiveRanges,
            ValidatedAllocationLegality,
        ),
        AllocationLegalityError,
    > {
        if !self.belongs_to(selected)
            || self.availability != availability.receipt().identity()
            || availability.receipt().register_environment() != register_environment
        {
            return Err(AllocationLegalityError::RootMismatch);
        }
        let anchor_plan = anchor_selected.selected_plan();
        let next_plan = selected.selected_plan();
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
                    && anchor_ranges.plan().functions.get(index).is_some_and(|a| {
                        self.range_functions
                            .get(index)
                            .is_some_and(|b| Arc::ptr_eq(a, b) || a == b)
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
                            && anchor_legality
                                .plan()
                                .functions
                                .get(index)
                                .is_some_and(|a| {
                                    self.legality_functions
                                        .get(index)
                                        .is_some_and(|b| Arc::ptr_eq(a, b) || a == b)
                                })
                    })
                    .collect();
                (carried, anchor_legality.function_counts.as_ref())
            }
            None => (Vec::new(), &[][..]),
        };
        self.seal_with_carried(
            &range_carried,
            anchor_ranges.function_counts.as_ref(),
            &legality_carried,
            legality_counts,
            selected,
            availability,
            register_environment,
            materialize_liveness,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn seal_with_carried(
        self,
        range_carried: &[bool],
        anchor_range_counts: &[live_ranges::validate::FunctionCounts],
        legality_carried: &[bool],
        anchor_legality_counts: &[allocation_legality::validate::FunctionCounts],
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        register_environment: register_model::TargetRegisterEnvironmentIdentity,
        materialize_liveness: bool,
    ) -> Result<
        (
            ValidatedLiveness,
            ValidatedLiveRanges,
            ValidatedAllocationLegality,
        ),
        AllocationLegalityError,
    > {
        if !self.belongs_to(selected)
            || self.availability != availability.receipt().identity()
            || availability.receipt().register_environment() != register_environment
        {
            return Err(AllocationLegalityError::RootMismatch);
        }
        let next_plan = selected.selected_plan();
        let mut liveness_functions = self.liveness_functions;
        if materialize_liveness {
            let mut unmaterialized: Vec<usize> = self
                .liveness_materialized
                .iter()
                .enumerate()
                .filter_map(|(index, &materialized)| (!materialized).then_some(index))
                .collect();
            if !unmaterialized.is_empty() {
                let compute_one = |index: usize| {
                    liveness::compute::compute_function(index, &next_plan.functions[index])
                        .map(|live| (index, Arc::new(live)))
                };
                let computed: Vec<_> =
                    if unmaterialized.len() > 1 && worker_budget::current_workers() > 1 {
                        use worker_budget::prelude::*;
                        unmaterialized.sort_unstable_by(|&left, &right| {
                            let left_fn = &next_plan.functions[left];
                            let right_fn = &next_plan.functions[right];
                            (
                                right_fn.virtual_registers.len(),
                                right_fn.blocks.len(),
                                left,
                            )
                                .cmp(&(
                                    left_fn.virtual_registers.len(),
                                    left_fn.blocks.len(),
                                    right,
                                ))
                        });
                        unmaterialized
                            .into_par_iter()
                            .with_max_len(1)
                            .map(compute_one)
                            .collect()
                    } else {
                        unmaterialized.into_iter().map(compute_one).collect()
                    };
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
        let (validated_ranges, validated_legality) =
            if next_plan.functions.len() > 1 && worker_budget::current_workers() > 1 {
                let (ranges, legality) = worker_budget::join(
                    || live_ranges::validate::admit(range_plan, range_carried, anchor_range_counts),
                    || {
                        allocation_legality::validate::admit(
                            legality_plan,
                            legality_carried,
                            anchor_legality_counts,
                        )
                    },
                );
                (ranges, legality?)
            } else {
                let ranges =
                    live_ranges::validate::admit(range_plan, range_carried, anchor_range_counts);
                let legality = allocation_legality::validate::admit(
                    legality_plan,
                    legality_carried,
                    anchor_legality_counts,
                )?;
                (ranges, legality)
            };
        Ok((validated_liveness, validated_ranges, validated_legality))
    }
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
        .reanalyze_functions(
            previous,
            selected,
            availability,
            environment.physical(),
            environment.reservations(),
            &mut ReanalysisScratch::default(),
        )?
        .seal(
            previous,
            ranges,
            legality,
            selected,
            availability,
            environment.identity(),
        )
        .map_err(RecoveryReanalysisError::Legality)
}
