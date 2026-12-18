// We derive and place `PhysicalEntryRequirements` for UEFI x86-64 physical entries:
// - `partitions` sums the body's finite stack demand ceiling, bridge frame + call stack bias,
//   `StackSwitch` overhead, arrival admission reserve, and installed interrupt root reserve,
//   floored by `arrival.guaranteed_available_bytes()`, and lays out BSS via
//   `PhysicalEntryPartitions::derive`.
// - `place` freezes an already-planned requirement against the artifact's actual `existing_bss`.
// - `derive` recomputes the full requirement from the artifact, verifying the arrival stack
//   contract, collecting deduplicated `(MachineId, OperationId)` installed interrupt scopes,
//   and delegating CPU-mode verification to `cpu::derive`.

use super::{PhysicalEntryPartitions, StackSwitch, invalid};
use crate::{ObjectArtifact, StackDemand};
use calling_conventions::BoundaryEntryPlan;
use diagnostics::Diagnostic;
use program_entry_contracts::ProgramEntryPhysicalContractPlan;
use published_object::NativeEntryBridge;
use semantic_vocabulary::{MachineId, OperationId};

mod cpu;

pub use physical_recipes::physical_entry::InstalledPhysicalCpuRequirement;

pub use physical_recipes::physical_entry::PhysicalEntryStackRequirement;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalEntryRequirements {
    psi: terminal_psi::TerminalPsiIdentity,
    target: target::NativeTarget,
    semantic_entry: MachineId,
    adapter: MachineId,
    contract: ProgramEntryPhysicalContractPlan,
    stack: PhysicalEntryStackRequirement,
    retained_storage: PhysicalEntryPartitions,
    installed_scopes: Vec<(MachineId, OperationId)>, // Sorted and deduplicated.
    installed_cpu: Option<InstalledPhysicalCpuRequirement>,
}

impl PhysicalEntryRequirements {
    pub const fn psi(&self) -> terminal_psi::TerminalPsiIdentity {
        self.psi
    }
    pub const fn target(&self) -> target::NativeTarget {
        self.target
    }
    pub const fn semantic_entry(&self) -> MachineId {
        self.semantic_entry
    }
    pub const fn adapter(&self) -> MachineId {
        self.adapter
    }
    pub fn contract(&self) -> &ProgramEntryPhysicalContractPlan {
        &self.contract
    }
    pub const fn stack(&self) -> PhysicalEntryStackRequirement {
        self.stack
    }
    pub const fn retained_storage(&self) -> PhysicalEntryPartitions {
        self.retained_storage
    }
    pub fn installed_scopes(&self) -> &[(MachineId, OperationId)] {
        &self.installed_scopes
    }
    pub const fn installed_cpu(&self) -> Option<InstalledPhysicalCpuRequirement> {
        self.installed_cpu
    }
}

pub(super) fn partitions(
    existing_bss_bytes: u64,
    plan: &BoundaryEntryPlan,
    demand: &StackDemand,
    bridge: &NativeEntryBridge,
    switch: &StackSwitch,
    arrival: &target::TargetEntryStackGuarantee,
    installed_reserve: u64,
) -> Result<PhysicalEntryPartitions, Diagnostic> {
    let stack_demand = demand
        .ceiling_bytes()
        .ok_or_else(|| invalid("private entry requires an admitted finite foreign-stack bound"))?
        .checked_add(u64::from(bridge.frame_bytes()))
        .and_then(|bytes| bytes.checked_add(u64::from(bridge.call_stack_bias())))
        .and_then(|bytes| bytes.checked_add(switch.stack_overhead_bytes()))
        .and_then(|bytes| bytes.checked_add(arrival.admission_reserve_bytes()))
        .and_then(|bytes| bytes.checked_add(installed_reserve))
        .ok_or_else(|| invalid("private entry stack demand overflows"))?;
    PhysicalEntryPartitions::derive(
        existing_bss_bytes,
        u64::from(plan.call.stack_alignment),
        stack_demand,
        arrival.guaranteed_available_bytes(),
    )
}

pub(super) fn place(
    plan: physical_recipes::physical_entry::PlannedRequirements<
        program_entry_contracts::ProgramEntryPhysicalContractPlan,
    >,
    existing_bss: u64,
) -> Result<PhysicalEntryRequirements, Diagnostic> {
    let retained_storage = PhysicalEntryPartitions::derive(
        existing_bss,
        plan.alignment,
        plan.stack_bytes,
        plan.minimum_stack_bytes,
    )?;
    Ok(PhysicalEntryRequirements {
        psi: plan.psi,
        target: plan.target,
        semantic_entry: plan.semantic_entry,
        adapter: plan.adapter,
        contract: plan.contract,
        stack: plan.stack,
        retained_storage,
        installed_scopes: plan.installed_scopes,
        installed_cpu: plan.installed_cpu,
    })
}

pub(super) fn derive(
    artifact: &ObjectArtifact,
    semantic_entry: MachineId,
    contract: &ProgramEntryPhysicalContractPlan,
    demand: &StackDemand,
    bridge: &NativeEntryBridge,
    switch: &StackSwitch,
    installed_reserve: u64,
) -> Result<PhysicalEntryRequirements, Diagnostic> {
    if contract.target_slot().owner != target::TargetProfile::UefiX64
        || artifact.profile != Some(contract.target_slot().owner)
        || contract.target_slot().owner.native_target() != artifact.target()
    {
        return Err(invalid(
            "physical memory requirement changed its selected target contract",
        ));
    }
    let arrival = contract
        .guaranteed_entry_stack()
        .ok_or_else(|| invalid("physical memory requirement lost its arrival contract"))?;
    if !arrival.admits_demand(
        switch.incoming.bytes_below_entry_rsp,
        switch.incoming.caller_alignment,
    ) || switch.incoming.caller_alignment
        != u64::from(contract.boundary_entry_plan().call.stack_alignment)
    {
        return Err(invalid(
            "physical switch incoming demand changed its target contract",
        ));
    }
    let stack = PhysicalEntryStackRequirement::CheckedPrivateImage {
        incoming: switch.incoming,
        minimum_private_stack_bytes: arrival.guaranteed_available_bytes(),
    };
    let retained_storage = partitions(
        artifact.original_bss_bytes()?,
        contract.boundary_entry_plan(),
        demand,
        bridge,
        switch,
        arrival,
        installed_reserve,
    )?;
    let source = artifact.composition_source.as_deref().unwrap_or(artifact);
    let mut installed_scopes = Vec::new();
    for requirement in source
        .emission_input
        .installation_authority()
        .installed_stack_requirements()
    {
        let Some(arrival) = &requirement.arrival else {
            continue;
        };
        if arrival.physical_entry.semantic_entry != semantic_entry
            || arrival.physical_entry.adapter != artifact.entry()
            || requirement.psi != artifact.psi()
            || requirement.target != artifact.target()
        {
            return Err(invalid(
                "physical memory requirement changed its installed occurrence",
            ));
        }
        installed_scopes.push((requirement.installation_machine, requirement.operation));
    }
    if installed_scopes.len() > 1 {
        if !installed_scopes.is_sorted() {
            installed_scopes.sort_unstable();
        }
        installed_scopes.dedup();
    }
    let installed_cpu = cpu::derive(artifact, &installed_scopes)?;
    Ok(PhysicalEntryRequirements {
        psi: artifact.psi(),
        target: artifact.target(),
        semantic_entry,
        adapter: artifact.entry(),
        contract: contract.clone(),
        stack,
        retained_storage,
        installed_scopes,
        installed_cpu,
    })
}
