// Register-home computation driver and cross-iteration reuse cache.
//
// `compute_terminal_register_homes` turns validated allocation legality and
// live ranges into a `RegisterHomePlan`. After verifying that legality,
// ranges, and the target register environment agree, it either runs
// bottom-up interprocedural register allocation (`ipra::CallGraphOrder`) —
// recording each acyclic callee's exact clobbered units and refining its
// callers' legality spans — or colors functions in index order. Per-function
// coloring delegates to `placement` (or `research` under
// `feature = "allocation-research"`), reusing a single growable
// `PlacementScratch` across functions.
//
// During spill/split recovery, `FunctionHomeReuse` caches both successful
// `FunctionRegisterHomes` and recoverable pressure failures per function
// slot, keyed by `(register_environment, legality, ranges)`. Lookups check
// `Arc::ptr_eq` first before falling back to structural equality so untouched
// functions skip re-coloring in O(1) across recovery rounds.

// Scope boundary: this module computes an unsealed `RegisterHomePlan` from
// validated legality and live-range facts. Sealing and receipt verification
// live in `home_assignment.rs`; spill/split/rematerialization recovery on
// pressure failures lives in `assignment/runtime_spill/`.

pub(crate) mod conflicts;
pub(crate) mod domain;
pub(crate) mod ipra;
pub(crate) mod placement;
pub(crate) mod prepared_affinities;
pub(crate) mod prepared_conflicts;
pub(crate) mod preservation_preference;
pub(crate) mod two_address;

use crate::register_mask::RegisterMask;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    infrastructure_environment_agrees,
};

use std::sync::Arc;

use crate::allocation::{RegisterHomeError, RegisterHomePlan};
use register_homes::{FunctionAllocationLegality, FunctionRegisterHomes};
use selected_instruction_analyses::{ValidatedAllocationLegality, ValidatedLiveRanges};
use selected_instructions::{FunctionLiveRanges, SelectedFunction, SelectedInstructionPlan};

#[cfg(not(feature = "allocation-research"))]
pub(crate) use placement::compute_function_with_avoided_views;
#[cfg(not(feature = "allocation-research"))]
pub(crate) use placement::compute_function_with_avoided_views_and_scratch;
pub(crate) use placement::{PlacementInputs, PlacementScratch, compute_function};
#[cfg(feature = "allocation-research")]
pub(crate) mod research;
#[cfg(feature = "allocation-research")]
pub(crate) use research::compute_function_with_avoided_views;
#[cfg(feature = "allocation-research")]
pub(crate) use research::compute_function_with_avoided_views_and_scratch;

#[derive(Default)]
pub(crate) struct FunctionHomeReuse {
    register_environment: Option<TargetRegisterEnvironmentIdentity>, // Switching environments invalidates `functions`, `failures`, and `ipra`.
    functions: Vec<Option<ReusableFunctionHomes>>, // Per-function cached homes keyed by `(legality, ranges)`.
    failures: Vec<Option<ReusableFunctionFailure>>, // Per-function cached recoverable pressure errors, cleared once that slot succeeds.
    pressure: Vec<RegisterHomeError>, // Aggregated recoverable pressure errors from the most recent `compute` or `probe_all` pass.
    ipra: ipra::IpraClobberTable,
    ipra_enabled: bool,
    scratch: PlacementScratch, // Reused high-water coloring buffers across all functions in this session.
}

struct ReusableFunctionHomes {
    legality: Arc<FunctionAllocationLegality>,
    refined_legality: Option<Arc<FunctionAllocationLegality>>,
    ranges: Arc<FunctionLiveRanges>,
    homes: FunctionRegisterHomes,
}

struct ReusableFunctionFailure {
    legality: Arc<FunctionAllocationLegality>,
    refined_legality: Option<Arc<FunctionAllocationLegality>>,
    ranges: Arc<FunctionLiveRanges>,
    error: RegisterHomeError,
    pressure: Vec<RegisterHomeError>,
}

fn refined_legality_matches(
    prior: Option<&FunctionAllocationLegality>,
    current: Option<&FunctionAllocationLegality>,
) -> bool {
    match (prior, current) {
        (None, None) => true,
        (Some(prev), Some(curr)) => prev == curr,
        (None, Some(_)) | (Some(_), None) => false,
    }
}

fn homes_admitted_by_legality(
    homes: &FunctionRegisterHomes,
    legality: &FunctionAllocationLegality,
) -> bool {
    if homes.machine != legality.machine {
        return false;
    }
    let assignments_sorted = homes
        .assignments
        .windows(2)
        .all(|pair| pair[0].virtual_register < pair[1].virtual_register);
    for register in &legality.virtual_registers {
        if register.spans.is_empty() {
            continue;
        }
        if !register.entry_transitions.is_empty() {
            return false;
        }
        let home = if assignments_sorted {
            homes
                .assignments
                .binary_search_by_key(&register.virtual_register, |entry| entry.virtual_register)
                .ok()
                .map(|pos| &homes.assignments[pos])
        } else {
            homes
                .assignments
                .iter()
                .find(|entry| entry.virtual_register == register.virtual_register)
        };
        let Some(home) = home else {
            return false;
        };
        if home.class != register.class
            || !register
                .spans
                .iter()
                .all(|span| span.candidates.contains(&home.view))
            || !register
                .early_clobber_points
                .iter()
                .all(|point| point.candidates.contains(&home.view))
        {
            return false;
        }
    }
    true
}

impl ReusableFunctionHomes {
    fn matches_inputs(
        &self,
        legality: &Arc<FunctionAllocationLegality>,
        refined_legality: Option<&FunctionAllocationLegality>,
        ranges: &Arc<FunctionLiveRanges>,
    ) -> bool {
        if !(Arc::ptr_eq(&self.legality, legality) || self.legality == *legality)
            || !(Arc::ptr_eq(&self.ranges, ranges) || self.ranges == *ranges)
        {
            return false;
        }
        if refined_legality_matches(self.refined_legality.as_deref(), refined_legality) {
            return true;
        }
        homes_admitted_by_legality(&self.homes, refined_legality.unwrap_or(legality.as_ref()))
    }
}

impl ReusableFunctionFailure {
    fn matches_inputs(
        &self,
        legality: &Arc<FunctionAllocationLegality>,
        refined_legality: Option<&FunctionAllocationLegality>,
        ranges: &Arc<FunctionLiveRanges>,
    ) -> bool {
        (Arc::ptr_eq(&self.legality, legality) || self.legality == *legality)
            && (Arc::ptr_eq(&self.ranges, ranges) || self.ranges == *ranges)
            && refined_legality_matches(self.refined_legality.as_deref(), refined_legality)
    }
}

impl FunctionHomeReuse {
    pub(crate) fn with_options(ipra_enabled: bool, post_coloring_coalescing: bool) -> Self {
        let mut reuse = Self {
            ipra_enabled,
            ..Self::default()
        };
        reuse.scratch.post_coloring_coalescing = post_coloring_coalescing;
        reuse
    }

    /// Clears per-function entries and IPRA state while keeping `PlacementScratch`
    /// capacities warm across consecutive single-function recovery passes.
    pub(crate) fn reset_for_single_function(
        &mut self,
        ipra_enabled: bool,
        post_coloring_coalescing: bool,
    ) {
        self.register_environment = None;
        self.functions.clear();
        self.failures.clear();
        self.pressure.clear();
        self.ipra.clear();
        self.ipra_enabled = ipra_enabled;
        self.scratch
            .reset_for_single_function(post_coloring_coalescing);
    }

    pub(crate) fn ipra(&self) -> &ipra::IpraClobberTable {
        &self.ipra
    }

    pub(crate) fn ipra_mut(&mut self) -> &mut ipra::IpraClobberTable {
        &mut self.ipra
    }

    pub(crate) fn scratch_mut(&mut self) -> &mut PlacementScratch {
        &mut self.scratch
    }

    pub(crate) fn take_pressure(&mut self) -> Vec<RegisterHomeError> {
        std::mem::take(&mut self.pressure)
    }

    pub(crate) fn insert_cached(
        &mut self,
        register_environment: TargetRegisterEnvironmentIdentity,
        index: usize,
        legality: Arc<FunctionAllocationLegality>,
        refined_legality: Option<Arc<FunctionAllocationLegality>>,
        ranges: Arc<FunctionLiveRanges>,
        homes: FunctionRegisterHomes,
    ) {
        if self.register_environment != Some(register_environment) {
            self.register_environment = Some(register_environment);
            self.functions.clear();
            self.failures.clear();
            self.ipra.clear();
        }
        if self.functions.len() <= index {
            self.functions.resize_with(index + 1, || None);
        }
        self.functions[index] = Some(ReusableFunctionHomes {
            legality,
            refined_legality,
            ranges,
            homes,
        });
        if let Some(slot) = self.failures.get_mut(index) {
            *slot = None;
        }
    }

    pub(crate) fn has_matching(
        &self,
        register_environment: TargetRegisterEnvironmentIdentity,
        index: usize,
        legality: &Arc<FunctionAllocationLegality>,
        refined_legality: Option<&FunctionAllocationLegality>,
        ranges: &Arc<FunctionLiveRanges>,
    ) -> bool {
        self.register_environment == Some(register_environment)
            && self
                .functions
                .get(index)
                .and_then(Option::as_ref)
                .is_some_and(|prior| prior.matches_inputs(legality, refined_legality, ranges))
    }

    pub(crate) fn cached_homes(&self, index: usize) -> Option<&FunctionRegisterHomes> {
        self.functions
            .get(index)
            .and_then(Option::as_ref)
            .map(|entry| &entry.homes)
    }

    pub(crate) fn take_matching_failure(
        &mut self,
        register_environment: TargetRegisterEnvironmentIdentity,
        index: usize,
        legality: &Arc<FunctionAllocationLegality>,
        refined_legality: Option<&FunctionAllocationLegality>,
        ranges: &Arc<FunctionLiveRanges>,
    ) -> Option<(RegisterHomeError, Vec<RegisterHomeError>)> {
        if self.register_environment != Some(register_environment) {
            return None;
        }
        let matches = self
            .failures
            .get(index)
            .and_then(Option::as_ref)
            .is_some_and(|prior| prior.matches_inputs(legality, refined_legality, ranges));
        if !matches {
            return None;
        }
        self.failures[index]
            .take()
            .map(|entry| (entry.error, entry.pressure))
    }

    pub(crate) fn take_cached(&mut self, index: usize) -> Option<FunctionRegisterHomes> {
        self.functions
            .get_mut(index)
            .and_then(Option::take)
            .map(|entry| entry.homes)
    }

    pub(crate) fn take_matching_homes(
        &mut self,
        register_environment: TargetRegisterEnvironmentIdentity,
        index: usize,
        legality: &Arc<FunctionAllocationLegality>,
        refined_legality: Option<&FunctionAllocationLegality>,
        ranges: &Arc<FunctionLiveRanges>,
    ) -> Option<FunctionRegisterHomes> {
        if self.register_environment != Some(register_environment) {
            return None;
        }
        let matches = self
            .functions
            .get(index)
            .and_then(Option::as_ref)
            .is_some_and(|prior| prior.matches_inputs(legality, refined_legality, ranges));
        if !matches {
            return None;
        }
        self.functions[index].take().map(|entry| entry.homes)
    }

    /// Ensures `self.functions[index]` holds valid homes for `(legality, ranges)`
    /// without cloning `FunctionRegisterHomes` on success or `pressure` on failure.
    #[allow(clippy::too_many_arguments)]
    fn probe_into_slot(
        &mut self,
        register_environment: TargetRegisterEnvironmentIdentity,
        index: usize,
        legality: &Arc<FunctionAllocationLegality>,
        refined_legality: Option<&FunctionAllocationLegality>,
        ranges: &Arc<FunctionLiveRanges>,
        selected: Option<&SelectedFunction>,
        physical: &ValidatedPhysicalRegisterModel,
    ) -> Result<(), RegisterHomeError> {
        if self.register_environment != Some(register_environment) {
            self.register_environment = Some(register_environment);
            self.functions.clear();
            self.failures.clear();
            self.ipra.clear();
        }
        if let Some(Some(prior)) = self.functions.get(index)
            && prior.matches_inputs(legality, refined_legality, ranges)
        {
            return Ok(());
        }
        if let Some(Some(prior)) = self.failures.get(index)
            && prior.matches_inputs(legality, refined_legality, ranges)
        {
            self.pressure.extend(prior.pressure.iter().cloned());
            return Err(prior.error.clone());
        }
        let effective = refined_legality.unwrap_or(legality.as_ref());
        let stored_refined = refined_legality.map(|refined| Arc::new(refined.clone()));
        let mut local_pressure = Vec::new();
        let homes = match compute_function_with_avoided_views_and_scratch(
            PlacementInputs {
                function: index,
                legality: effective,
                ranges,
                selected,
                physical,
                avoid_mask: RegisterMask::EMPTY,
                avoid_views: &[],
            },
            Some(&mut local_pressure),
            &mut self.scratch,
        ) {
            Ok(homes) => homes,
            Err(error) => {
                if error.admits_runtime_recovery() {
                    if self.failures.len() <= index {
                        self.failures.resize_with(index + 1, || None);
                    }
                    self.pressure.extend(local_pressure.iter().cloned());
                    self.failures[index] = Some(ReusableFunctionFailure {
                        legality: Arc::clone(legality),
                        refined_legality: stored_refined,
                        ranges: Arc::clone(ranges),
                        error: error.clone(),
                        pressure: local_pressure,
                    });
                } else {
                    self.pressure.extend(local_pressure);
                }
                return Err(error);
            }
        };
        if self.functions.len() <= index {
            self.functions.resize_with(index + 1, || None);
        }
        self.functions[index] = Some(ReusableFunctionHomes {
            legality: Arc::clone(legality),
            refined_legality: stored_refined,
            ranges: Arc::clone(ranges),
            homes,
        });
        if let Some(slot) = self.failures.get_mut(index) {
            *slot = None;
        }
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn compute(
        &mut self,
        register_environment: TargetRegisterEnvironmentIdentity,
        index: usize,
        legality: &Arc<FunctionAllocationLegality>,
        ranges: &Arc<FunctionLiveRanges>,
        selected: Option<&SelectedFunction>,
        physical: &ValidatedPhysicalRegisterModel,
    ) -> Result<FunctionRegisterHomes, RegisterHomeError> {
        self.compute_with_refined(
            register_environment,
            index,
            legality,
            None,
            ranges,
            selected,
            physical,
            RegisterMask::EMPTY,
            &[],
        )
    }

    pub(crate) fn compute_with_refined(
        &mut self,
        register_environment: TargetRegisterEnvironmentIdentity,
        index: usize,
        legality: &Arc<FunctionAllocationLegality>,
        refined_legality: Option<&FunctionAllocationLegality>,
        ranges: &Arc<FunctionLiveRanges>,
        selected: Option<&SelectedFunction>,
        physical: &ValidatedPhysicalRegisterModel,
        avoid_mask: RegisterMask,
        avoid_views: &[bool],
    ) -> Result<FunctionRegisterHomes, RegisterHomeError> {
        if self.register_environment != Some(register_environment) {
            self.register_environment = Some(register_environment);
            self.functions.clear();
            self.failures.clear();
            self.ipra.clear();
        }
        if let Some(Some(prior)) = self.functions.get(index)
            && prior.matches_inputs(legality, refined_legality, ranges)
        {
            let homes = prior.homes.clone();
            return Ok(homes);
        }
        if let Some(Some(prior)) = self.failures.get(index)
            && prior.matches_inputs(legality, refined_legality, ranges)
        {
            self.pressure.extend(prior.pressure.iter().cloned());
            return Err(prior.error.clone());
        }
        let mut local_pressure = Vec::new();
        let effective_legality = refined_legality.unwrap_or(legality.as_ref());
        let stored_refined = refined_legality.map(|refined| Arc::new(refined.clone()));
        let homes = match compute_function_with_avoided_views_and_scratch(
            PlacementInputs {
                function: index,
                legality: effective_legality,
                ranges,
                selected,
                physical,
                avoid_mask,
                avoid_views,
            },
            Some(&mut local_pressure),
            &mut self.scratch,
        ) {
            Ok(homes) => homes,
            Err(error) => {
                if error.admits_runtime_recovery() {
                    if self.failures.len() <= index {
                        self.failures.resize_with(index + 1, || None);
                    }
                    self.failures[index] = Some(ReusableFunctionFailure {
                        legality: Arc::clone(legality),
                        refined_legality: stored_refined,
                        ranges: Arc::clone(ranges),
                        error: error.clone(),
                        pressure: local_pressure.clone(),
                    });
                }
                self.pressure.extend(local_pressure);
                return Err(error);
            }
        };
        if self.functions.len() <= index {
            self.functions.resize_with(index + 1, || None);
        }
        self.functions[index] = Some(ReusableFunctionHomes {
            legality: Arc::clone(legality),
            refined_legality: stored_refined,
            ranges: Arc::clone(ranges),
            homes: homes.clone(),
        });
        if let Some(slot) = self.failures.get_mut(index) {
            *slot = None;
        }
        Ok(homes)
    }

    pub(crate) fn probe_all(
        &mut self,
        register_environment: TargetRegisterEnvironmentIdentity,
        selected_plan: &SelectedInstructionPlan,
        legality_functions: &[Arc<FunctionAllocationLegality>],
        range_functions: &[Arc<FunctionLiveRanges>],
        physical: &ValidatedPhysicalRegisterModel,
        callees: Option<(&ipra::IpraContext, &ipra::IpraClobberTable)>,
    ) -> Result<(), RegisterHomeError> {
        if legality_functions.len() != range_functions.len() {
            return Err(RegisterHomeError::RootMismatch);
        }
        self.pressure.clear();
        if self.register_environment != Some(register_environment) {
            self.register_environment = Some(register_environment);
            self.functions.clear();
            self.failures.clear();
        }
        for (index, (legality, ranges)) in
            legality_functions.iter().zip(range_functions).enumerate()
        {
            if legality.machine != ranges.machine {
                return Err(RegisterHomeError::FunctionMismatch { function: index });
            }
            let selected = selected_plan.functions.get(index);
            // Retry on the rewritten live ranges. Only use completed callees
            // from the immutable batch snapshot, never a parallel job's output.
            let refined = callees
                .zip(selected)
                .and_then(|((context, summaries), body)| {
                    match ipra::refine_caller_legality(
                        body, legality, ranges, physical, context, summaries,
                    ) {
                        std::borrow::Cow::Owned(refined) => Some(refined),
                        std::borrow::Cow::Borrowed(_) => None,
                    }
                });
            self.probe_into_slot(
                register_environment,
                index,
                legality,
                refined.as_ref(),
                ranges,
                selected,
                physical,
            )?;
        }
        Ok(())
    }
}

pub(crate) fn compute_terminal_register_homes(
    legality: &ValidatedAllocationLegality,
    ranges: &ValidatedLiveRanges,
    environment: &ValidatedTargetRegisterEnvironment,
    reuse: Option<&mut FunctionHomeReuse>,
) -> Result<RegisterHomePlan, RegisterHomeError> {
    compute_terminal_register_homes_mode(legality, ranges, environment, reuse, false)
}

pub(crate) fn compute_terminal_register_homes_taking(
    legality: &ValidatedAllocationLegality,
    ranges: &ValidatedLiveRanges,
    environment: &ValidatedTargetRegisterEnvironment,
    reuse: &mut FunctionHomeReuse,
) -> Result<RegisterHomePlan, RegisterHomeError> {
    compute_terminal_register_homes_mode(legality, ranges, environment, Some(reuse), true)
}

fn compute_terminal_register_homes_mode(
    legality: &ValidatedAllocationLegality,
    ranges: &ValidatedLiveRanges,
    environment: &ValidatedTargetRegisterEnvironment,
    mut reuse: Option<&mut FunctionHomeReuse>,
    take_homes: bool,
) -> Result<RegisterHomePlan, RegisterHomeError> {
    let register_environment = environment.identity();
    if legality.plan().selected != ranges.plan().selected
        || legality.receipt().register_environment() != register_environment
        || ranges.plan().target.architecture != environment.physical().model().architecture
        || !infrastructure_environment_agrees(
            ranges.plan().target,
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &environment.allocation_constraint_keys(),
            register_environment,
        )
        || legality.plan().functions.len() != ranges.plan().functions.len()
    {
        return Err(RegisterHomeError::RootMismatch);
    }
    if let Some(reuse) = reuse.as_deref_mut() {
        reuse.pressure.clear();
    }
    let selected_plan = &ranges.plan().selected;
    let count = legality.plan().functions.len();
    for (index, (fn_legality, fn_ranges)) in legality
        .plan()
        .functions
        .iter()
        .zip(&ranges.plan().functions)
        .enumerate()
    {
        if fn_legality.machine != fn_ranges.machine {
            return Err(RegisterHomeError::FunctionMismatch { function: index });
        }
    }

    let ipra_enabled = reuse.as_deref().is_some_and(|reuse| reuse.ipra_enabled);
    let ipra_ctx = (ipra_enabled && count >= 2 && selected_plan.functions.len() == count)
        .then(|| {
            ipra::IpraContext::for_environment(
                environment,
                legality.receipt().allocator_availability(),
            )
        })
        .flatten();
    let mut local_scratch = PlacementScratch::default();
    let functions = if let Some(ctx) = ipra_ctx {
        let order = ipra::CallGraphOrder::compute(selected_plan);
        let mut local_ipra = ipra::IpraClobberTable::default();
        let mut allocated: Vec<Option<FunctionRegisterHomes>> = vec![None; count];

        for entry in order.entries {
            let index = entry.index;
            let ipra_eligible = entry.ipra_eligible;
            let (avoid_mask, avoid_views) = if entry.preserve_arg_regs {
                ctx.argument_views(selected_plan, legality.plan().functions[index].machine)
            } else {
                (RegisterMask::EMPTY, &[][..])
            };
            let fn_legality = &legality.plan().functions[index];
            let fn_ranges = &ranges.plan().functions[index];
            let selected = selected_plan.functions.get(index);
            let homes = match reuse.as_deref_mut() {
                Some(reuse) => {
                    let refined = selected.and_then(|sel| {
                        match ipra::refine_caller_legality(
                            sel,
                            fn_legality,
                            fn_ranges,
                            environment.physical(),
                            &ctx,
                            reuse.ipra(),
                        ) {
                            std::borrow::Cow::Owned(refined) => Some(refined),
                            std::borrow::Cow::Borrowed(_) => None,
                        }
                    });
                    let homes = reuse.compute_with_refined(
                        register_environment,
                        index,
                        fn_legality,
                        refined.as_ref(),
                        fn_ranges,
                        selected,
                        environment.physical(),
                        avoid_mask,
                        avoid_views,
                    )?;
                    if ipra_eligible && let Some(sel) = selected {
                        reuse.ipra_mut().record_function(
                            sel,
                            &homes,
                            environment.physical(),
                            &ctx,
                            selected_plan.uses_private_windows_x64(sel.machine),
                        );
                    }
                    homes
                }
                None => {
                    let refined = selected.map(|sel| {
                        ipra::refine_caller_legality(
                            sel,
                            fn_legality,
                            fn_ranges,
                            environment.physical(),
                            &ctx,
                            &local_ipra,
                        )
                    });
                    let effective = refined.as_deref().unwrap_or(fn_legality.as_ref());
                    let homes = compute_function_with_avoided_views_and_scratch(
                        PlacementInputs {
                            function: index,
                            legality: effective,
                            ranges: fn_ranges,
                            selected,
                            physical: environment.physical(),
                            avoid_mask,
                            avoid_views,
                        },
                        None,
                        &mut local_scratch,
                    )?;
                    if ipra_eligible && let Some(sel) = selected {
                        local_ipra.record_function(
                            sel,
                            &homes,
                            environment.physical(),
                            &ctx,
                            selected_plan.uses_private_windows_x64(sel.machine),
                        );
                    }
                    homes
                }
            };
            allocated[index] = Some(homes);
        }

        allocated
            .into_iter()
            .map(|homes| homes.expect("every function in CallGraphOrder allocated"))
            .collect()
    } else {
        let mut functions = Vec::with_capacity(count);
        for index in 0..count {
            let fn_legality = &legality.plan().functions[index];
            let fn_ranges = &ranges.plan().functions[index];
            let selected = selected_plan.functions.get(index);
            let homes = match reuse.as_deref_mut() {
                Some(reuse) => {
                    if take_homes
                        && let Some(homes) = reuse.take_matching_homes(
                            register_environment,
                            index,
                            fn_legality,
                            None,
                            fn_ranges,
                        )
                    {
                        homes
                    } else {
                        reuse.compute_with_refined(
                            register_environment,
                            index,
                            fn_legality,
                            None,
                            fn_ranges,
                            selected,
                            environment.physical(),
                            RegisterMask::EMPTY,
                            &[],
                        )?
                    }
                }
                None => compute_function_with_avoided_views_and_scratch(
                    PlacementInputs {
                        function: index,
                        legality: fn_legality.as_ref(),
                        ranges: fn_ranges,
                        selected,
                        physical: environment.physical(),
                        avoid_mask: RegisterMask::EMPTY,
                        avoid_views: &[],
                    },
                    None,
                    &mut local_scratch,
                )?,
            };
            functions.push(homes);
        }
        functions
    };
    Ok(RegisterHomePlan {
        selected: ranges.plan().selected.clone(),
        register_environment,
        allocator_availability: legality.receipt().allocator_availability(),
        functions,
    })
}

#[cfg(test)]
mod tests {
    use super::FunctionHomeReuse;
    use crate::allocation::RegisterHomeError;
    use crate::register_mask::RegisterMask;
    use register_environment::baseline_target_register_environment;
    use register_homes::{
        FunctionAllocationLegality, FunctionRegisterHomes, VirtualLegalitySpan,
        VirtualRegisterAllocationLegality, VirtualRegisterHome,
    };
    use register_model::RegisterViewId;
    use selected_instructions::{
        FunctionLiveRanges, LiveRangeFragment, LiveRangePoint, SelectedBlockId,
        VirtualInterference, VirtualLiveRange, VirtualRegisterId,
    };
    use semantic_vocabulary::MachineId;
    use std::sync::Arc;
    use target::NativeTarget;

    #[test]
    fn function_home_reuse_retains_recoverable_failure_and_clears_on_success() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let other_env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let gpr_class = env.physical().model().views[0].class;
        let single_view = env.physical().model().views[0].id;
        let machine = MachineId::new(1).unwrap();
        let span = VirtualLegalitySpan {
            block: SelectedBlockId(0),
            start: LiveRangePoint(0),
            end: LiveRangePoint(10),
            candidates: Arc::from([single_view]),
        };
        let legality = Arc::new(FunctionAllocationLegality {
            machine,
            virtual_registers: vec![
                VirtualRegisterAllocationLegality {
                    virtual_register: VirtualRegisterId(0),
                    class: gpr_class,
                    spans: vec![span.clone()],
                    early_clobber_points: Vec::new(),
                    entry_transitions: Vec::new(),
                },
                VirtualRegisterAllocationLegality {
                    virtual_register: VirtualRegisterId(1),
                    class: gpr_class,
                    spans: vec![span],
                    early_clobber_points: Vec::new(),
                    entry_transitions: Vec::new(),
                },
            ],
        });
        let range_of = |id: u32, frag_idx: usize| VirtualLiveRange {
            virtual_register: VirtualRegisterId(id),
            class: gpr_class,
            occurrences: selected_instructions::LiveRangeSlice::EMPTY,
            fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
            fragments: selected_instructions::LiveRangeSlice::from_parts(frag_idx, 1),
            edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
        };
        let ranges = Arc::new(FunctionLiveRanges {
            machine,
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([
                LiveRangeFragment {
                    block: SelectedBlockId(0),
                    start: LiveRangePoint(0),
                    end: LiveRangePoint(10),
                },
                LiveRangeFragment {
                    block: SelectedBlockId(0),
                    start: LiveRangePoint(0),
                    end: LiveRangePoint(10),
                },
            ]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: vec![range_of(0, 0), range_of(1, 1)],
            architectural_units: Vec::new(),
            interference: vec![VirtualInterference {
                lower: VirtualRegisterId(0),
                higher: VirtualRegisterId(1),
            }]
            .into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        });

        #[cfg(feature = "home-probes")]
        check_pressure_probe(&legality, &ranges, env.physical());

        let mut reuse = FunctionHomeReuse::default();
        let err = reuse
            .compute(env.identity(), 1, &legality, &ranges, None, env.physical())
            .expect_err("conflicting single-candidate pair must fail placement");
        assert!(matches!(
            err,
            RegisterHomeError::NoCompatibleHome {
                function: 1,
                register: 1
            }
        ));
        assert!(
            reuse
                .take_matching_failure(other_env.identity(), 1, &legality, None, &ranges)
                .is_none()
        );
        let (retained_err, retained_pressure) = reuse
            .take_matching_failure(env.identity(), 1, &legality, None, &ranges)
            .expect("identical legality and ranges should reuse the retained failure");
        assert_eq!(retained_err, err);
        assert_eq!(retained_pressure, vec![err.clone()]);
        assert!(
            reuse
                .take_matching_failure(env.identity(), 1, &legality, None, &ranges)
                .is_none()
        );

        let err_again = reuse
            .compute(env.identity(), 1, &legality, &ranges, None, env.physical())
            .unwrap_err();
        assert_eq!(err_again, err);
        reuse.insert_cached(
            env.identity(),
            1,
            Arc::clone(&legality),
            None,
            Arc::clone(&ranges),
            FunctionRegisterHomes {
                machine,
                assignments: vec![VirtualRegisterHome {
                    virtual_register: VirtualRegisterId(0),
                    class: gpr_class,
                    view: RegisterViewId(single_view.0),
                }],
            },
        );
        assert!(
            reuse
                .take_matching_failure(env.identity(), 1, &legality, None, &ranges)
                .is_none()
        );
    }

    #[test]
    fn function_home_reuse_checks_refined_legality_for_cached_homes_and_failures() {
        let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
        let gpr_class = env.physical().model().views[0].class;
        let class_views: Vec<RegisterViewId> = env
            .physical()
            .model()
            .views
            .iter()
            .filter(|v| v.class == gpr_class && v.allocatable)
            .map(|v| v.id)
            .collect();
        let view_a = class_views[0];
        let view_b = class_views[1];
        let machine = MachineId::new(2).unwrap();

        let make_legality = |v0_views: &[RegisterViewId], v1_views: &[RegisterViewId]| {
            Arc::new(FunctionAllocationLegality {
                machine,
                virtual_registers: vec![
                    VirtualRegisterAllocationLegality {
                        virtual_register: VirtualRegisterId(0),
                        class: gpr_class,
                        spans: vec![VirtualLegalitySpan {
                            block: SelectedBlockId(0),
                            start: LiveRangePoint(0),
                            end: LiveRangePoint(10),
                            candidates: Arc::from(v0_views),
                        }],
                        early_clobber_points: Vec::new(),
                        entry_transitions: Vec::new(),
                    },
                    VirtualRegisterAllocationLegality {
                        virtual_register: VirtualRegisterId(1),
                        class: gpr_class,
                        spans: vec![VirtualLegalitySpan {
                            block: SelectedBlockId(0),
                            start: LiveRangePoint(0),
                            end: LiveRangePoint(10),
                            candidates: Arc::from(v1_views),
                        }],
                        early_clobber_points: Vec::new(),
                        entry_transitions: Vec::new(),
                    },
                ],
            })
        };
        let range_of = |id: u32, frag_idx: usize| VirtualLiveRange {
            virtual_register: VirtualRegisterId(id),
            class: gpr_class,
            occurrences: selected_instructions::LiveRangeSlice::EMPTY,
            fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
            fragments: selected_instructions::LiveRangeSlice::from_parts(frag_idx, 1),
            edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
        };
        let ranges = Arc::new(FunctionLiveRanges {
            machine,
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([
                LiveRangeFragment {
                    block: SelectedBlockId(0),
                    start: LiveRangePoint(0),
                    end: LiveRangePoint(10),
                },
                LiveRangeFragment {
                    block: SelectedBlockId(0),
                    start: LiveRangePoint(0),
                    end: LiveRangePoint(10),
                },
            ]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: vec![range_of(0, 0), range_of(1, 1)],
            architectural_units: Vec::new(),
            interference: vec![VirtualInterference {
                lower: VirtualRegisterId(0),
                higher: VirtualRegisterId(1),
            }]
            .into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        });

        let unrefined_conflict = make_legality(&[view_a], &[view_a]);
        let refined_a_then_b = make_legality(&[view_a], &[view_b]);
        let refined_b_then_a = make_legality(&[view_b], &[view_a]);
        let refined_both = make_legality(&[view_a, view_b], &[view_a, view_b]);

        // 1. A cached failure under unrefined legality must NOT block a more permissive
        //    refined legality that admits a valid coloring.
        let mut reuse = FunctionHomeReuse::default();
        assert!(
            reuse
                .compute_with_refined(
                    env.identity(),
                    0,
                    &unrefined_conflict,
                    None,
                    &ranges,
                    None,
                    env.physical(),
                    RegisterMask::EMPTY,
                    &[],
                )
                .is_err()
        );
        assert!(
            reuse
                .take_matching_failure(
                    env.identity(),
                    0,
                    &unrefined_conflict,
                    Some(&refined_a_then_b),
                    &ranges,
                )
                .is_none()
        );
        let homes_a = reuse
            .compute_with_refined(
                env.identity(),
                0,
                &unrefined_conflict,
                Some(&refined_a_then_b),
                &ranges,
                None,
                env.physical(),
                RegisterMask::EMPTY,
                &[],
            )
            .expect("permissive refined legality must bypass stale unrefined failure");
        assert_eq!(homes_a.assignments[0].view, view_a);
        assert_eq!(homes_a.assignments[1].view, view_b);

        // 2. Cached homes remain reusable when a new refined legality still admits every
        //    assigned view (e.g. a newly finalized callee only widens caller candidates).
        assert!(reuse.has_matching(
            env.identity(),
            0,
            &unrefined_conflict,
            Some(&refined_both),
            &ranges,
        ));

        // 3. Stricter/incompatible refined legality MUST invalidate cached homes that
        //    assign a now-forbidden view and re-allocate under the new legality.
        assert!(!reuse.has_matching(
            env.identity(),
            0,
            &unrefined_conflict,
            Some(&refined_b_then_a),
            &ranges,
        ));
        let homes_b = reuse
            .compute_with_refined(
                env.identity(),
                0,
                &unrefined_conflict,
                Some(&refined_b_then_a),
                &ranges,
                None,
                env.physical(),
                RegisterMask::EMPTY,
                &[],
            )
            .expect("re-allocation under stricter refined legality must succeed with valid views");
        assert_eq!(homes_b.assignments[0].view, view_b);
        assert_eq!(homes_b.assignments[1].view, view_a);
    }
    #[cfg(feature = "home-probes")]
    fn check_pressure_probe(
        legality: &FunctionAllocationLegality,
        ranges: &FunctionLiveRanges,
        physical: &register_model::ValidatedPhysicalRegisterModel,
    ) {
        worker_budget::ExecutionBudget::with_workers(2)
            .unwrap()
            .run(|| {
                let capture = Arc::new(crate::HomeCapture::default());
                let scope = worker_budget::begin_experiment(capture.clone()).unwrap();
                let mut original = Vec::new();
                let outcome = super::placement::compute_function_with_avoided_views(
                    super::PlacementInputs {
                        function: 1,
                        legality,
                        ranges,
                        selected: None,
                        physical,
                        avoid_mask: RegisterMask::EMPTY,
                        avoid_views: &[],
                    },
                    Some(&mut original),
                );
                assert!(outcome.is_err());
                assert!(!original.is_empty());
                drop(scope);
                let probe = Arc::into_inner(capture).unwrap().finish().unwrap();
                let _scope = worker_budget::begin_experiment(Arc::new(probe)).unwrap();
                let mut report = Vec::new();
                let actual = crate::home_probe::place(
                    1,
                    legality,
                    ranges,
                    None,
                    physical,
                    RegisterMask::EMPTY,
                    &[],
                    Some(&mut report),
                    |_| panic!("unchanged pressure should reuse the complete failure"),
                );
                assert_eq!(actual, outcome);
                assert_eq!(report, original);
                let missed = RegisterHomeError::FunctionMismatch { function: 1 };
                let mut changed = ranges.clone();
                changed.interference = Vec::<VirtualInterference>::new().into();
                for (input, mask, pressure) in [
                    (&changed, RegisterMask::EMPTY, Some(&mut Vec::new())),
                    (ranges, RegisterMask::from_low(1), Some(&mut Vec::new())),
                    (ranges, RegisterMask::EMPTY, None),
                    (ranges, RegisterMask::EMPTY, Some(&mut report)),
                ] {
                    assert_eq!(
                        crate::home_probe::place(
                            1,
                            legality,
                            input,
                            None,
                            physical,
                            mask,
                            &[],
                            pressure,
                            |_| Err(missed.clone())
                        ),
                        Err(missed.clone())
                    );
                }
            });
    }
}
