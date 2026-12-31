// Call provenance contracts and exact instruction coordinates carried from physical planning without a control graph.

use selected_instructions::{SelectedBlockId, SelectedInstructionId};
use semantic_vocabulary::{EdgeId, MachineId, OperationId};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalCallOrigins {
    pub psi: terminal_psi::TerminalPsiIdentity,
    pub target: target::NativeTarget,
    pub post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle, // Binds these call origins to one physical plan.
    pub functions: Vec<PhysicalFunctionCallOrigins>, // Expected unique by `machine`; duplicates cause `function()` to fail closed.
}

impl PhysicalCallOrigins {
    // Rejects duplicate `MachineId` rows instead of silently returning the first match.
    pub fn function(&self, machine: MachineId) -> Option<&PhysicalFunctionCallOrigins> {
        let mut rows = self.functions.iter().filter(|row| row.machine == machine);
        let row = rows.next()?;
        rows.next().is_none().then_some(row)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalFunctionCallOrigins {
    pub machine: MachineId,
    pub calls: Vec<PhysicalInternalCallOrigin>,
    pub structural_types:
        Option<structural_storage::structural_type_catalog::StructuralTypeCatalog>,
}

#[derive(Debug, Clone, Eq)]
pub struct PhysicalInternalCallOrigin {
    pub owner: target_vocabulary::CallSiteOwner,
    pub instruction: SelectedInstructionId,
    pub call: std::sync::Arc<target_vocabulary::LegalizedScalarCall>,
    /// The outer owner determines outgoing storage. The innermost operation
    /// determines the namespace of the arguments, effects and obligations.
    pub inline_path: selected_instructions::InlineCallPath,
    pub effect: operation_evidence::provenance::EffectLink,
    pub ownership: std::sync::Arc<[operation_evidence::provenance::OwnershipEvent]>,
    // A retained contract may be unused after optimization. Absence is not a
    // call: a consumer demanding this origin must require one exact instruction.
    pub occurrence: Option<PhysicalCallInstructionOrigin>,
}

impl PartialEq for PhysicalInternalCallOrigin {
    fn eq(&self, other: &Self) -> bool {
        self.owner == other.owner
            && self.instruction == other.instruction
            && self.inline_path == other.inline_path
            && self.effect == other.effect
            && self.occurrence == other.occurrence
            && (std::sync::Arc::ptr_eq(&self.call, &other.call) || self.call == other.call)
            && (std::sync::Arc::ptr_eq(&self.ownership, &other.ownership)
                || self.ownership == other.ownership)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalCallInstructionOrigin {
    pub target: Option<selected_instructions::SelectedCallTarget>,
    pub block: SelectedBlockId,
    pub callee: Option<MachineId>,
    pub operations: Vec<OperationId>,
    pub edges: Vec<EdgeId>,
}
