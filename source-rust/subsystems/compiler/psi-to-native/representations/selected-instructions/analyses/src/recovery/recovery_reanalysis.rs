//! Incremental per-function reanalysis across selected rewrites and allocation recovery.

use std::sync::Arc;

use crate::{
    AllocationLegalityError, LiveRangeError, LivenessError, SelectedProgramView,
    ValidatedAllocationLegality, ValidatedAllocatorAvailability, ValidatedLiveRanges,
    ValidatedLiveness, allocation_legality, live_ranges, liveness,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecoveryReanalysisError {
    Liveness(LivenessError),
    Ranges(LiveRangeError),
    Legality(AllocationLegalityError),
}

#[derive(Clone)]
pub struct UnsealedRecoveryFacts {
    selected: Arc<selected_instructions::SelectedInstructionPlan>,
    availability: register_homes::AllocatorAvailabilityIdentity,
    liveness_functions: Vec<Arc<selected_instructions::FunctionLiveness>>,
    liveness_materialized: Vec<bool>,
    range_functions: Vec<Arc<selected_instructions::FunctionLiveRanges>>,
    legality_functions: Vec<Arc<register_homes::FunctionAllocationLegality>>,
}

impl UnsealedRecoveryFacts {
    pub fn from_validated(
        liveness: &ValidatedLiveness,
        ranges: &ValidatedLiveRanges,
        legality: &ValidatedAllocationLegality,
    ) -> Self {
        let count = liveness.plan().functions.len();
        Self {
            selected: Arc::clone(&liveness.plan().selected),
            availability: legality.plan().allocator_availability,
            liveness_functions: liveness.plan().functions.clone(),
            liveness_materialized: vec![true; count],
            range_functions: ranges.plan().functions.clone(),
            legality_functions: legality.plan().functions.clone(),
        }
    }

    pub fn range_functions(&self) -> &[Arc<selected_instructions::FunctionLiveRanges>] {
        &self.range_functions
    }

    pub fn legality_functions(&self) -> &[Arc<register_homes::FunctionAllocationLegality>] {
        &self.legality_functions
    }

    /// Recomputes facts only for functions whose selected body changed
    /// between `previous` and `selected`. Changed functions get the liveness
    /// live ranges need and nothing more; `seal` fills in the per-instruction
    /// live sets once, so a caller that reanalyzes many times before sealing
    /// pays for them only at the end.
    pub fn reanalyze_changed_functions(
        &self,
        previous: &impl SelectedProgramView,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        reservations: &register_model::ValidatedRegisterReservationProfile,
    ) -> Result<Self, RecoveryReanalysisError> {
        self.reanalyze_functions(
            previous,
            selected,
            availability,
            physical,
            reservations,
            LivenessDetail::RangesOnly,
        )
    }

    fn reanalyze_functions(
        &self,
        previous: &impl SelectedProgramView,
        selected: &impl SelectedProgramView,
        availability: &ValidatedAllocatorAvailability,
        physical: &register_model::ValidatedPhysicalRegisterModel,
        reservations: &register_model::ValidatedRegisterReservationProfile,
        detail: LivenessDetail,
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
        let mut next = Self {
            selected: selected.shared_selected_plan(),
            availability: availability.receipt().identity(),
            liveness_functions: Vec::with_capacity(count),
            liveness_materialized: Vec::with_capacity(count),
            range_functions: Vec::with_capacity(count),
            legality_functions: Vec::with_capacity(count),
        };
        let analyze = |index: usize| {
            let function = &next_plan.functions[index];
            let abi = next_plan.contracts.function_abi(function.machine);
            let function_unchanged = (prev_plan
                .functions
                .shares_function_storage(&next_plan.functions, index)
                || prev_plan.functions.get(index) == Some(function))
                && (Arc::ptr_eq(&prev_plan.contracts, &next_plan.contracts)
                    || prev_plan.contracts.function_abi(function.machine) == abi);
            let (liveness, materialized, ranges) = if function_unchanged {
                (
                    Arc::clone(&self.liveness_functions[index]),
                    self.liveness_materialized[index],
                    Arc::clone(&self.range_functions[index]),
                )
            } else {
                let liveness = match detail {
                    LivenessDetail::RangesOnly => {
                        liveness::compute::compute_function_for_ranges(index, function)
                    }
                    LivenessDetail::Complete => {
                        liveness::compute::compute_function(index, function)
                    }
                }
                .map_err(RecoveryReanalysisError::Liveness)?;
                let ranges =
                    live_ranges::compute::compute_function(index, function, &liveness, abi)
                        .map_err(RecoveryReanalysisError::Ranges)?;
                (
                    Arc::new(liveness),
                    detail == LivenessDetail::Complete,
                    Arc::new(ranges),
                )
            };
            let legality = if function_unchanged && availability_unchanged {
                Arc::clone(&self.legality_functions[index])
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
                    availability,
                    physical,
                    reservations,
                    prior,
                )
                .map_err(RecoveryReanalysisError::Legality)?;
                allocation_legality::validate::count_function(&legality, index)
                    .map_err(RecoveryReanalysisError::Legality)?;
                Arc::new(legality)
            };
            Ok::<_, RecoveryReanalysisError>((liveness, materialized, ranges, legality))
        };
        let functions: Vec<_> = if count > 1 && worker_budget::current_workers() > 1 {
            use rayon::prelude::*;
            (0..count).into_par_iter().map(analyze).collect()
        } else {
            (0..count).map(analyze).collect()
        };
        for result in functions {
            let (liveness, materialized, ranges, legality) = result?;
            next.liveness_functions.push(liveness);
            next.liveness_materialized.push(materialized);
            next.range_functions.push(ranges);
            next.legality_functions.push(legality);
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
            legality_functions: vec![Arc::clone(&self.legality_functions[index])],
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
    ) -> Self {
        self.selected = selected;
        for (index, liveness, materialized, ranges, legality) in updates {
            self.liveness_functions[index] = liveness;
            self.liveness_materialized[index] = materialized;
            self.range_functions[index] = ranges;
            self.legality_functions[index] = legality;
        }
        self
    }

    fn belongs_to(&self, selected: &impl SelectedProgramView) -> bool {
        let count = selected.selected_plan().functions.len();
        (Arc::ptr_eq(&self.selected, &selected.shared_selected_plan())
            || *self.selected == *selected.selected_plan())
            && self.liveness_functions.len() == count
            && self.liveness_materialized.len() == count
            && self.range_functions.len() == count
            && self.legality_functions.len() == count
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
        if !self.belongs_to(selected)
            || self.availability != availability.receipt().identity()
            || availability.receipt().register_environment() != register_environment
        {
            return Err(AllocationLegalityError::RootMismatch);
        }
        let anchor_plan = anchor_selected.selected_plan();
        let next_plan = selected.selected_plan();
        let mut liveness_functions = self.liveness_functions;
        let unmaterialized: Vec<usize> = self
            .liveness_materialized
            .into_iter()
            .enumerate()
            .filter_map(|(index, materialized)| (!materialized).then_some(index))
            .collect();
        if unmaterialized.len() >= 2 && worker_budget::current_workers() > 1 {
            use rayon::prelude::*;
            let computed: Vec<_> = unmaterialized
                .into_par_iter()
                .map(|index| {
                    liveness::compute::compute_function(index, &next_plan.functions[index])
                        .map(|full| (index, Arc::new(full)))
                        .map_err(|_| AllocationLegalityError::RootMismatch)
                })
                .collect::<Result<Vec<_>, _>>()?;
            for (index, full) in computed {
                liveness_functions[index] = full;
            }
        } else {
            for index in unmaterialized {
                let full = liveness::compute::compute_function(index, &next_plan.functions[index])
                    .map_err(|_| AllocationLegalityError::RootMismatch)?;
                liveness_functions[index] = Arc::new(full);
            }
        }
        // A function whose body and range and legality rows are unchanged
        // keeps the anchor's counts instead of counting its rows again.
        let carried: Vec<bool> = next_plan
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
        let validated_ranges =
            live_ranges::validate::admit(range_plan, &carried, &anchor_ranges.function_counts);
        let legality_plan = register_homes::AllocationLegalityPlan {
            selected: selected.shared_selected_plan(),
            register_environment,
            allocator_availability: availability.receipt().identity(),
            functions: self.legality_functions,
        };
        let validated_legality = allocation_legality::validate::admit(
            legality_plan,
            &carried,
            &anchor_legality.function_counts,
        )?;
        Ok((validated_liveness, validated_ranges, validated_legality))
    }
}

/// How much liveness `UnsealedRecoveryFacts` computes for a changed function.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LivenessDetail {
    /// Only what live ranges read; `seal` adds per-instruction live sets.
    RangesOnly,
    /// The full liveness `analyze_liveness` publishes, so `seal` adds nothing.
    Complete,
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
            LivenessDetail::Complete,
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
