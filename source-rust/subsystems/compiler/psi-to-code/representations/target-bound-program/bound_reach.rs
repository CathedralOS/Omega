//! Reach, storage geometry and scalar inputs bound to one native entry.

#![deny(clippy::wildcard_enum_match_arm)]
// We bind one selected native entry's reachable machines, boundaries, and
// callbacks (`ExecutionReach`) to a single canonical artifact and target
// profile. `TargetBoundReach::bind` derives the closed owned-sequence bounds,
// boundary-application demands, admitted target layouts (inherited via `Arc`
// from the deployment parent for private entries), activation owner homes, and
// per-entry scalar application demand in one pass.
//
// Around `TargetBoundReach`, this crate layers `NativeScopeSource` /
// `NativeScopeBinding` / `NativeExecutionScope` (keeping provider selections,
// local adapters, callbacks, and assembly call plans tied to one artifact),
// `ScopedProviderSelection`, and the stage-01-issued `PreparedNativeExecution`
// and `BoundNativeCallable` records gated by `issuer::TargetBindingIssuer`.

// This crate validates and retains target-bound reach and provider custody; it
// does not run reachability traversal itself, select native instructions, or
// emit object files.
#![forbid(unsafe_code)]

#[path = "issuer/src/lib.rs"]
pub mod issuer;

// Scope discovery and binding share the caller's execution budget.
pub use worker_budget;
pub mod builtins;
mod execution_preparation;
pub use execution_preparation::PreparedWorker;
#[path = "entry_settlement/entry_settlement.rs"]
pub mod entry_settlement;
pub use program_entry_contracts::hosted_receiver;
mod native_execution_scope;

pub use native_execution_scope::{
    AssemblyCallingPlan, AssemblyHardwareEntryPlan, NativeExecutionScope, NativeRoot,
    NativeScopeBinding, NativeScopeSource, ScopedProviderSelection,
};
pub use provider_bindings::{
    SelectedProviderAdapter, SelectedProviderAdapters, retain_selected_provider_adapters,
};
mod prepared_execution;
mod provider_bindings;
mod scalar_demand;

pub use prepared_execution::{BoundNativeCallable, PreparedNativeExecution};
pub use provider_bindings::ScopedProviderBindings;

use native_execution_reach::ExecutionReach;
use psi_target_layouts::{AdmittedTargetLayouts, TerminalTargetContext};
use scalar_demand::ScalarDemand;
use semantic_vocabulary::{BoundaryMachineId, MachineId, ScalarApplicationId};
use std::sync::Arc;
use terminal_psi::TerminalModule;
use terminal_semantics::closed_owned_sequence_bounds;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetBoundReach {
    target_context: TerminalTargetContext, // Artifact + target identity pair that all layouts and demands are checked against.
    entry: MachineId,                      // Selected entry machine; guaranteed to be in `emitted`.
    emitted: Arc<ExecutionReach>, // Sorted reachable machines, boundaries, and callbacks for this entry.
    layouts: Arc<AdmittedTargetLayouts>, // Admitted target geometry; shared with the parent deployment for private entries.
    scalar_applications: Arc<[ScalarApplicationId]>, // Scalar applications demanded by `emitted` under `layouts`.
    owned_sequence_bounds: Vec<(semantic_vocabulary::StructuralTypeId, u64)>, // Closed-roster byte bounds derived from `emitted`.
    execution_owners: Vec<runtime_abi::ExecutionOwnerHome>, // Deduplicated, type-sorted owner homes for activation boundaries.
    steps: Vec<(
        BoundaryMachineId,
        terminal_semantics::calls::owned_activation::StepShape,
    )>, // Sorted by `BoundaryMachineId` so `step()` can binary-search.
    demands: terminal_psi::TerminalBoundaryApplicationDemands, // Boundary-application demands scoped to `emitted.machines()`.
    selected_candidate_positions: Vec<usize>, // Sorted indices into `module.interfaces.provider_candidates`; binary-searched by `contains_candidate_position`.
}

impl TargetBoundReach {
    /// Bind the traversal to this program and entry. Private entries inherit their
    /// deployment's layouts and derive scalar demand from their own reach.
    pub fn bind(
        artifact: terminal_codec::TerminalArtifactView<'_>,
        targets: TerminalTargetContext,
        profile: target::TargetProfile,
        entry: MachineId,
        emitted: ExecutionReach,
        mut selected_candidate_positions: Vec<usize>,
        prepared: &[PreparedWorker],
        parent: Option<&Self>,
    ) -> Result<Self, String> {
        if targets.terminal_psi() != artifact.identity()
            || targets.target() != profile.target_name()
        {
            return Err("native scope belongs to another canonical artifact or target".into());
        }
        let module = artifact.module();
        if !emitted.contains_machine(entry) {
            return Err("native execution scope omitted its selected entry".into());
        }
        if selected_candidate_positions.len() > 1 {
            selected_candidate_positions.sort_unstable();
        }
        if selected_candidate_positions
            .last()
            .is_some_and(|position| *position >= module.interfaces.provider_candidates.len())
        {
            return Err(
                "selected native provider candidate is outside the canonical catalog".into(),
            );
        }
        let compute_owned_bounds = || {
            closed_owned_sequence_bounds(module, |machine| emitted.contains_machine(machine))
                .map_err(str::to_owned)
        };
        let compute_demands =
            || -> Result<terminal_psi::TerminalBoundaryApplicationDemands, String> {
                let rows = module
                    .boundary_application_demands_for_machines(emitted.machines())
                    .map_err(str::to_owned)?;
                terminal_psi::TerminalBoundaryApplicationDemands::new(artifact.identity(), rows)
                    .map_err(str::to_owned)
            };
        let compute_layouts =
            || -> Result<Arc<psi_target_layouts::AdmittedTargetLayouts>, String> {
                if let Some(parent) = parent {
                    if parent.target_context != targets {
                        return Err(
                            "callable layouts belong to another canonical artifact or target"
                                .into(),
                        );
                    }
                    Ok(Arc::clone(&parent.layouts))
                } else {
                    profile.admit_address_representation()?;
                    let facts = profile
                        .layout_target_facts()
                        .ok_or("selected native target has no representation facts")?;
                    let layouts =
                        psi_target_layouts::admit_target_layouts(artifact, &targets, &facts)
                            .map_err(|error| error.to_string())?;
                    Ok(Arc::new(layouts))
                }
            };
        let compute_owners = || {
            execution_preparation::owner_homes(
                module,
                &emitted,
                profile.native_target(),
                prepared,
                parent,
            )
        };
        // Scalar demand needs bounds, layouts and owners, but has no
        // dependency on the boundary application census. Let that census
        // overlap the entire storage computation, including scalar demand.
        let compute_storage = || {
            let (bounds, (layouts, owners_and_steps)) =
                worker_budget::join(compute_owned_bounds, || {
                    worker_budget::join(compute_layouts, compute_owners)
                });
            let bounds = bounds?;
            let storage = layouts.and_then(|layouts| {
                let (owners, steps) = owners_and_steps?;
                let applications = ScalarDemand {
                    emitted: Some(&emitted),
                    owned_sequence_bounds: &bounds,
                    execution_owners: &owners,
                }
                .scalar_application_demand(module, &layouts)?;
                Ok((layouts, owners, steps, applications))
            });
            Ok::<_, String>((bounds, storage))
        };
        let (storage, demands) = worker_budget::join(compute_storage, compute_demands);
        // Keep the original refusal order even if the census finishes last.
        let (owned_sequence_bounds, storage) = storage?;
        let demands = demands?;
        let (layouts, execution_owners, steps, scalar_applications) = storage?;
        Ok(Self {
            target_context: targets,
            entry,
            emitted: Arc::new(emitted),
            layouts,
            scalar_applications: scalar_applications.into(),
            owned_sequence_bounds,
            execution_owners,
            steps,
            demands,
            selected_candidate_positions,
        })
    }

    /// Derive bounds from all machine bodies when lowering the complete input.
    pub fn full_module_owned_sequence_bounds(
        module: &TerminalModule,
    ) -> Result<Vec<(semantic_vocabulary::StructuralTypeId, u64)>, &'static str> {
        closed_owned_sequence_bounds(module, |_| true)
    }

    pub fn full_module_scalar_demand(
        module: &TerminalModule,
        layouts: &psi_target_layouts::AdmittedTargetLayouts,
    ) -> Result<Vec<semantic_vocabulary::ScalarApplicationId>, String> {
        let bounds = Self::full_module_owned_sequence_bounds(module).map_err(str::to_owned)?;
        ScalarDemand {
            emitted: None,
            owned_sequence_bounds: &bounds,
            execution_owners: &[],
        }
        .scalar_application_demand(module, layouts)
    }

    pub fn owned_sequence_bounds(&self) -> &[(semantic_vocabulary::StructuralTypeId, u64)] {
        &self.owned_sequence_bounds
    }

    pub fn execution_owners(&self) -> &[runtime_abi::ExecutionOwnerHome] {
        &self.execution_owners
    }

    pub fn step(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<&terminal_semantics::calls::owned_activation::StepShape> {
        self.steps
            .binary_search_by_key(&boundary, |(id, _)| *id)
            .ok()
            .map(|step_index| &self.steps[step_index].1)
    }

    pub const fn entry(&self) -> MachineId {
        self.entry
    }

    pub const fn target_context(&self) -> &psi_target_layouts::TerminalTargetContext {
        &self.target_context
    }

    pub fn machines(&self) -> &[MachineId] {
        self.emitted.machines()
    }

    pub fn contains_machine(&self, machine: MachineId) -> bool {
        self.emitted.contains_machine(machine)
    }

    pub const fn boundary_application_demands(
        &self,
    ) -> &terminal_psi::TerminalBoundaryApplicationDemands {
        &self.demands
    }

    /// All entries in this deployment use the same admitted geometry.
    pub fn layouts(&self) -> &AdmittedTargetLayouts {
        &self.layouts
    }

    /// Only storage extents and scalar values needed by this entry’s reach.
    pub fn scalar_application_demand(&self) -> &[ScalarApplicationId] {
        &self.scalar_applications
    }

    pub const fn emitted_reach(&self) -> &Arc<ExecutionReach> {
        &self.emitted
    }

    pub fn contains_boundary(&self, boundary: BoundaryMachineId) -> bool {
        self.emitted.contains_boundary(boundary)
    }

    pub fn contains_candidate_position(&self, position: usize) -> bool {
        self.selected_candidate_positions
            .binary_search(&position)
            .is_ok()
    }
}
