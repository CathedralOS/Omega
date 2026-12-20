// Settled per-function stack, call, and local-overlay demands carried through
// encoding so frame checking does not re-scan instructions.

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineFrameDemands {
    pub plan: post_allocation_machine::PostAllocationMachinePlanHandle, // Shared with later records for identity checks.
    pub selected: selected_instructions::SelectedInstructionPlanHandle,
    pub homes: register_homes::RegisterHomePlanHandle,
    pub post_allocation_manifest:
        std::sync::Arc<register_homes::PostAllocationOptimizationManifest>,
    pub target: target::NativeTarget,
    pub register_environment: register_model::TargetRegisterEnvironmentIdentity,
    pub physical_register_model: register_model::PhysicalRegisterModelIdentity,
    pub functions: Vec<FunctionFrameDemands>,
}
/// Sentinel entry in `FunctionFrameDemands::local_overlays` indicating that
/// a local storage slot owns its own physical frame home rather than overlaying
/// another slot.
pub const NO_LOCAL_OVERLAY: u32 = u32::MAX;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFrameDemands {
    pub machine: semantic_vocabulary::MachineId,
    /// None for leaves, otherwise the maximum shadow space across calls.
    pub call_shadow_bytes: Option<u16>,
    pub private_windows_x64: bool,
    pub writes_link_register: bool,
    /// True when any instruction writes below or modifies the stack pointer while
    /// the function body is live (e.g. temporary stack bytes or stack-modifying
    /// privilege exits), forbidding red-zone-resident storage below `rsp`.
    pub uses_uncommitted_stack: bool,
    pub stable_address_loans: Vec<selected_instructions::LocalStorageSlotId>,
    /// Storage row backing each proven disjoint home, in logical slot order,
    /// or `NO_LOCAL_OVERLAY` when the slot owns its own physical home.
    pub local_overlays: Vec<u32>,
    pub local_storage_slots: Vec<selected_instructions::SelectedLocalStorageSlot>,
    pub outgoing_arguments: Vec<selected_instructions::SelectedOutgoingArgumentSlot>,
}
