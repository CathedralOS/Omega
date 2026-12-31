// Pre-encoding fault origin records used for independent installed-handler fault readback.

use selected_instructions::{SelectedCallTarget, SelectedInstructionId, SelectedInstructionKind};
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalFaultOrigins {
    pub psi: terminal_psi::TerminalPsiIdentity,
    pub entry: MachineId,
    pub target: target::NativeTarget,
    pub post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle, // Binds these fault origins to one specific physical plan.
    pub functions: Vec<PhysicalFunctionFaultOrigins>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalFunctionFaultOrigins {
    pub machine: MachineId,
    pub instructions: Vec<PhysicalInstructionFaultOrigin>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhysicalInstructionFaultOrigin {
    pub instruction: SelectedInstructionId,
    pub operation: FaultOperation,
    pub selected_kind: SelectedInstructionKind, // Copy enum formatted lazily only on fault refusal.
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FaultOperation {
    MemoryOrStack,
    Privileged,
    Call(SelectedCallTarget),
    Other,
}
