pub(crate) mod conflicts;
pub(crate) mod domain;
pub(crate) mod placement;
pub(crate) mod prepared_affinities;
pub(crate) mod prepared_conflicts;

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    TargetRegisterEnvironmentIdentity, ValidatedPhysicalRegisterModel,
    infrastructure_environment_agrees,
};

use std::sync::Arc;

use crate::allocation::{RegisterHomeError, RegisterHomePlan};
use register_homes::{FunctionAllocationLegality, FunctionRegisterHomes};
use selected_instruction_analyses::{ValidatedAllocationLegality, ValidatedLiveRanges};
use selected_instructions::FunctionLiveRanges;

pub(crate) use placement::compute_function;

#[derive(Default)]
pub(crate) struct FunctionHomeReuse {
    register_environment: Option<TargetRegisterEnvironmentIdentity>,
    functions: Vec<Option<ReusableFunctionHomes>>,
    pressure: Vec<RegisterHomeError>,
}

struct ReusableFunctionHomes {
    legality: Arc<FunctionAllocationLegality>,
    ranges: Arc<FunctionLiveRanges>,
    homes: FunctionRegisterHomes,
}

impl FunctionHomeReuse {
    pub(crate) fn take_pressure(&mut self) -> Vec<RegisterHomeError> {
        std::mem::take(&mut self.pressure)
    }

    pub(crate) fn insert_cached(
        &mut self,
        register_environment: TargetRegisterEnvironmentIdentity,
        index: usize,
        legality: Arc<FunctionAllocationLegality>,
        ranges: Arc<FunctionLiveRanges>,
        homes: FunctionRegisterHomes,
    ) {
        if self.register_environment != Some(register_environment) {
            self.register_environment = Some(register_environment);
            self.functions.clear();
        }
        if self.functions.len() <= index {
            self.functions.resize_with(index + 1, || None);
        }
        self.functions[index] = Some(ReusableFunctionHomes {
            legality,
            ranges,
            homes,
        });
    }

    pub(crate) fn has_matching(
        &self,
        register_environment: TargetRegisterEnvironmentIdentity,
        index: usize,
        legality: &Arc<FunctionAllocationLegality>,
        ranges: &Arc<FunctionLiveRanges>,
    ) -> bool {
        self.register_environment == Some(register_environment)
            && self
                .functions
                .get(index)
                .and_then(Option::as_ref)
                .is_some_and(|prior| {
                    (Arc::ptr_eq(&prior.legality, legality) || prior.legality == *legality)
                        && (Arc::ptr_eq(&prior.ranges, ranges) || prior.ranges == *ranges)
                })
    }

    pub(crate) fn take_cached(&mut self, index: usize) -> Option<FunctionRegisterHomes> {
        self.functions
            .get_mut(index)
            .and_then(Option::take)
            .map(|entry| entry.homes)
    }

    pub(crate) fn compute(
        &mut self,
        register_environment: TargetRegisterEnvironmentIdentity,
        index: usize,
        legality: &Arc<FunctionAllocationLegality>,
        ranges: &Arc<FunctionLiveRanges>,
        physical: &ValidatedPhysicalRegisterModel,
    ) -> Result<FunctionRegisterHomes, RegisterHomeError> {
        if self.register_environment != Some(register_environment) {
            self.register_environment = Some(register_environment);
            self.functions.clear();
        }
        if let Some(Some(prior)) = self.functions.get(index)
            && (Arc::ptr_eq(&prior.legality, legality) || prior.legality == *legality)
            && (Arc::ptr_eq(&prior.ranges, ranges) || prior.ranges == *ranges)
        {
            let homes = prior.homes.clone();
            return Ok(homes);
        }
        let homes = compute_function(index, legality, ranges, physical, Some(&mut self.pressure))?;
        if self.functions.len() <= index {
            self.functions.resize_with(index + 1, || None);
        }
        self.functions[index] = Some(ReusableFunctionHomes {
            legality: Arc::clone(legality),
            ranges: Arc::clone(ranges),
            homes: homes.clone(),
        });
        Ok(homes)
    }

    pub(crate) fn probe_all(
        &mut self,
        register_environment: TargetRegisterEnvironmentIdentity,
        legality_functions: &[Arc<FunctionAllocationLegality>],
        range_functions: &[Arc<FunctionLiveRanges>],
        physical: &ValidatedPhysicalRegisterModel,
    ) -> Result<(), RegisterHomeError> {
        if legality_functions.len() != range_functions.len() {
            return Err(RegisterHomeError::RootMismatch);
        }
        self.pressure.clear();
        if self.register_environment != Some(register_environment) {
            self.register_environment = Some(register_environment);
            self.functions.clear();
        }
        for (index, (legality, ranges)) in
            legality_functions.iter().zip(range_functions).enumerate()
        {
            if let Some(Some(prior)) = self.functions.get(index)
                && Arc::ptr_eq(&prior.legality, legality)
                && Arc::ptr_eq(&prior.ranges, ranges)
            {
                continue;
            }
            if legality.machine != ranges.machine {
                return Err(RegisterHomeError::FunctionMismatch { function: index });
            }
            if let Some(Some(prior)) = self.functions.get(index)
                && prior.legality == *legality
                && prior.ranges == *ranges
            {
                continue;
            }
            self.compute(register_environment, index, legality, ranges, physical)?;
        }
        Ok(())
    }
}

pub(crate) fn compute_terminal_register_homes(
    legality: &ValidatedAllocationLegality,
    ranges: &ValidatedLiveRanges,
    environment: &ValidatedTargetRegisterEnvironment,
    mut reuse: Option<&mut FunctionHomeReuse>,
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
    let functions = legality
        .plan()
        .functions
        .iter()
        .zip(&ranges.plan().functions)
        .enumerate()
        .map(|(index, (legality, ranges))| {
            if legality.machine != ranges.machine {
                return Err(RegisterHomeError::FunctionMismatch { function: index });
            }
            match reuse.as_deref_mut() {
                Some(reuse) => reuse.compute(
                    register_environment,
                    index,
                    legality,
                    ranges,
                    environment.physical(),
                ),
                None => compute_function(index, legality, ranges, environment.physical(), None),
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(RegisterHomePlan {
        selected: ranges.plan().selected.clone(),
        register_environment,
        allocator_availability: legality.receipt().allocator_availability(),
        functions,
    })
}
