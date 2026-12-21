//! Seal checked implementations and inline backing on the admitted abstract program.
use super::{
    AdmittedLoweringFacts, VerifiedPsiOptimizationInput, checked_call,
    inline_views::has_inline_views,
};
use abstract_operations::{
    AbstractBoundaryResult, AbstractOperation, AbstractStructuralCallResult,
};
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId, PlaceId};
use std::borrow::Cow;
use terminal_semantics::{
    callable_values::CallableBoundaryImplementation,
    descriptor_results::{DescriptorAnalysis, DescriptorCallOrigin},
};

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub(super) struct NativeCalls {
    reference_slots: crate::reference_slots::StoredEffectCatalog,
    private_entries: terminal_semantics::callable_values::CallableInvocationRoots,
    bindings: Vec<CheckedBinding>,
    bodies: Vec<CallableBoundaryImplementation>,
    results: Vec<CallResult>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CheckedBinding {
    key: (MachineId, OperationId, BoundaryMachineId),
    machine: MachineId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CallResult {
    key: (MachineId, OperationId, PlaceId),
    origins: Vec<DescriptorCallOrigin>,
}

impl VerifiedPsiOptimizationInput {
    /// Called after provider admission, before handing the body to target lowering.
    pub fn seal_native_calls(
        &mut self,
        installation: Option<&provider_admission::AdmittedProviderInstallation>,
    ) -> Result<(), String> {
        let plan = &self.plan;
        if installation.is_some_and(|selected| selected.psi() != plan.psi) {
            return Err("provider installation belongs to another program".into());
        }
        let mut installed = installation
            .map(|selected| selected.installed_provider_calls())
            .unwrap_or_default();
        installed.sort_unstable_by_key(|call| (call.caller, call.invocation_site, call.boundary));
        let mut calls = NativeCalls {
            private_entries: self.collect_private_entries()?,
            ..NativeCalls::default()
        };
        let mut pending = Vec::new();

        for function in &plan.functions {
            for operation in function.operations() {
                let (site, result) = if let AbstractOperation::BoundaryCall {
                    psi_operation,
                    boundary,
                    result,
                    ..
                } = operation
                {
                    let key = (function.machine, (*psi_operation).into(), *boundary);
                    let provider = installed
                        .binary_search_by_key(&key, |call| {
                            (call.caller, call.invocation_site, call.boundary)
                        })
                        .ok()
                        .map(|index| installed[index].provider.candidate);
                    let entry = self
                        .selected_program_entry_call()
                        .filter(|entry| entry.boundary() == *boundary)
                        .map(|entry| entry.entry());
                    let machine = match (entry, provider) {
                        (Some(machine), None) | (None, Some(machine)) => machine,
                        (None, None) => continue,
                        (Some(_), Some(_)) => {
                            return Err("ambiguous checked boundary implementation".into());
                        }
                    };
                    plan.function(machine)
                        .ok_or("missing checked boundary implementation")?;
                    calls.bindings.push(CheckedBinding {
                        key: (function.machine, *psi_operation, *boundary),
                        machine,
                    });
                    calls.bodies.push(CallableBoundaryImplementation {
                        boundary: *boundary,
                        machine,
                    });
                    let AbstractBoundaryResult::Structural(result) = result else {
                        continue;
                    };
                    (*psi_operation, result)
                } else if let AbstractOperation::CallStructural {
                    psi_operation,
                    result: AbstractStructuralCallResult::Structural { result, .. },
                    ..
                } = operation
                {
                    (*psi_operation, result)
                } else {
                    continue;
                };
                if matches!(
                    result.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                ) && has_inline_views(&plan.structural_types, result)
                    .ok_or("call result has unresolved descriptor slots")?
                {
                    pending.push(calls.results.len());
                }
                calls.results.push(CallResult {
                    key: (function.machine, site, result.place),
                    origins: Vec::new(),
                });
            }
        }
        calls.bindings.sort_unstable_by_key(|row| row.key);
        if calls
            .bindings
            .windows(2)
            .any(|pair| pair[0].key == pair[1].key)
        {
            return Err("duplicate checked boundary occurrence".into());
        }
        calls.bodies.sort_unstable();
        calls.bodies.dedup();
        let mut seed = self
            .reconstruct_unit(terminal_work::WorkSchedule::CURRENT.identity())
            .map_err(|_| "cannot construct admitted abstract unit")?;
        optimization_unit::attach_verified_module_context(&mut seed, self.context().module())
            .map_err(|_| "missing structural catalog machine")?;
        if !pending.is_empty() {
            let graph = optimization_unit_semantics::descriptor_results::optimized_catalog_graph(
                seed.functions.iter(),
                &plan.boundary_machines,
                &plan.structural_types,
                &plan.callables,
                |function, node| {
                    if let AbstractOperation::BoundaryCall {
                        psi_operation,
                        boundary,
                        ..
                    } = &node.operation
                        && let Ok(index) = calls.bindings.binary_search_by_key(
                            &(function.machine, *psi_operation, *boundary),
                            |row| row.key,
                        )
                    {
                        return checked_call(
                            &node.operation,
                            plan.function(calls.bindings[index].machine)?,
                        )
                        .map(Cow::Owned);
                    }
                    Some(Cow::Borrowed(&node.operation))
                },
            )
            .ok_or("descriptor backing graph is unresolved")?;
            let mut analysis =
                DescriptorAnalysis::for_native_returned_views(&plan.structural_types, &graph);
            for index in pending {
                let row = &mut calls.results[index];
                row.origins = analysis.try_call_origins(row.key.0, row.key.2)?;
            }
        }
        calls.results.sort_unstable_by_key(|row| row.key);
        if calls
            .results
            .windows(2)
            .any(|pair| pair[0].key == pair[1].key)
        {
            return Err("duplicate structural call occurrence".into());
        }
        calls.reference_slots =
            crate::reference_slots::catalog(self, &seed, |machine, operation, boundary| {
                calls
                    .bindings
                    .binary_search_by_key(&(machine, operation, boundary), |row| row.key)
                    .ok()
                    .map(|index| calls.bindings[index].machine)
            });
        self.native_calls = calls;
        self.native_seed = Some(Box::new(seed));
        Ok(())
    }

    pub fn take_native_seed(&mut self) -> Option<optimization_unit::PsiOptimizationUnit> {
        self.native_seed.take().map(|unit| *unit)
    }
}

impl AdmittedLoweringFacts {
    pub fn reference_slots(&self) -> &crate::reference_slots::StoredEffectCatalog {
        &self.native_calls.reference_slots
    }
    pub fn checked_body(
        &self,
        caller: MachineId,
        operation: OperationId,
        boundary: BoundaryMachineId,
    ) -> Option<MachineId> {
        let rows = &self.native_calls.bindings;
        let index = rows
            .binary_search_by_key(&(caller, operation, boundary), |row| row.key)
            .ok()?;
        Some(rows[index].machine)
    }

    pub fn private_entry_roots(
        &self,
    ) -> &terminal_semantics::callable_values::CallableInvocationRoots {
        &self.native_calls.private_entries
    }

    pub fn checked_bodies(&self) -> &[CallableBoundaryImplementation] {
        &self.native_calls.bodies
    }
    pub fn call_origins(
        &self,
        machine: MachineId,
        operation: OperationId,
        place: PlaceId,
    ) -> Option<&[DescriptorCallOrigin]> {
        let rows = &self.native_calls.results;
        let index = rows
            .binary_search_by_key(&(machine, operation, place), |row| row.key)
            .ok()?;
        Some(&rows[index].origins)
    }
}
