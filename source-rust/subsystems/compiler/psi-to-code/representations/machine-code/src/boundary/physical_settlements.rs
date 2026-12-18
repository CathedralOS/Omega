// Pre-encoding boundary publication obligations keyed by anchor instruction IDs rather than a retained instruction graph.

use selected_instructions::{
    SelectedBlockId, SelectedBoundarySettlementPayload, SelectedInstructionId,
};
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalBoundarySettlements {
    pub functions: Vec<PhysicalBoundarySettlementFunction>, // Expected unique by `machine`; duplicates are rejected by `function()`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalBoundarySettlementFunction {
    pub machine: MachineId,
    pub rows: Result<Vec<PhysicalBoundarySettlement>, &'static str>, // Carries per-function planning refusals until publication queries this machine.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalBoundarySettlement {
    pub block: SelectedBlockId,
    pub anchor: SelectedInstructionId, // Identifies the encoded occurrence without retaining a source graph.
    pub settlement: SelectedBoundarySettlementPayload,
}

impl PhysicalBoundarySettlements {
    // Rejects missing or duplicate `MachineId` rows so publication cannot silently pick one of two plans.
    pub fn function(
        &self,
        machine: MachineId,
    ) -> Result<&[PhysicalBoundarySettlement], &'static str> {
        let mut matching = self.functions.iter().filter(|row| row.machine == machine);
        let function = matching
            .next()
            .ok_or("settlements have no physical function")?;
        if matching.next().is_some() {
            return Err("settlements have duplicate physical functions");
        }
        function.rows.as_deref().map_err(|reason| *reason)
    }
}
