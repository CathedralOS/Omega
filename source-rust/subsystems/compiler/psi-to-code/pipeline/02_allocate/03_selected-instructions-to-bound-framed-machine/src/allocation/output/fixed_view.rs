// Projects post-fixed-view-copy register-home assignment into `AllocationOutput` over the transformed selected plan.

use super::{AllocationEvidence, AllocationOutput, ProjectAllocation};
use crate::allocation::StagedOptimizedRegisterHomesAfterFixedViewCopies;
use selected_instruction_analyses::SelectedProgramRef;

impl ProjectAllocation for StagedOptimizedRegisterHomesAfterFixedViewCopies {
    fn project_allocation(&self) -> AllocationOutput<'_> {
        allocation_output!(
            self,
            &self.selected().plan().transformed,
            SelectedProgramRef::new(self.selected()),
            self.history(),
            AllocationEvidence::FixedViewCopies(self.custody().to_owned())
        )
    }
}
