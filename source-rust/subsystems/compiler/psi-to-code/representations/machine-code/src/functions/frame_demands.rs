//! Settled physical storage and preservation demands carried through encoding.
//! Frame checking needs these resources, not the instructions which caused them.
//! `plan` shares the machine plan so later records can be compared against it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachineFrameDemands {
    pub plan: post_allocation_machine::PostAllocationMachinePlanHandle,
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
    pub contains_call: bool,
    pub writes_link_register: bool,
    pub stable_address_loans: Vec<selected_instructions::LocalStorageSlotId>,
    /// Storage row backing each proven disjoint home, in logical slot order,
    /// or `NO_LOCAL_OVERLAY` when the slot owns its own physical home.
    pub local_overlays: Vec<u32>,
    pub local_storage_slots: Vec<selected_instructions::SelectedLocalStorageSlot>,
    pub outgoing_arguments: Vec<selected_instructions::SelectedOutgoingArgumentSlot>,
}
