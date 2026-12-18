// Projects active-resident rematerialization allocation into `AllocationOutput` over the rematerialized selected plan.

use super::{AllocationEvidence, AllocationOutput, ProjectAllocation};
use crate::allocation::StagedOptimizedActiveResidentRematerialization;
use selected_instruction_analyses::SelectedProgramRef;

impl ProjectAllocation for StagedOptimizedActiveResidentRematerialization {
    fn project_allocation(&self) -> AllocationOutput<'_> {
        allocation_output!(
            self,
            self.rematerialization().transformed(),
            SelectedProgramRef::new(self.rematerialization()),
            self.history(),
            AllocationEvidence::ActiveResidentRematerialization(self.custody().to_owned(),)
        )
    }
}
