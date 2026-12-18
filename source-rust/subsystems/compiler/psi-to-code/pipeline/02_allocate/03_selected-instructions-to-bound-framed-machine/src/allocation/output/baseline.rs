// Projects plain baseline register-home assignment (`StagedOptimizedRegisterHomes`) into `AllocationOutput`.

use super::{AllocationEvidence, AllocationOutput, ProjectAllocation};
use crate::allocation::StagedOptimizedRegisterHomes;

impl ProjectAllocation for StagedOptimizedRegisterHomes {
    fn project_allocation(&self) -> AllocationOutput<'_> {
        allocation_output!(
            self,
            self.selected().plan(),
            self.selected(),
            self.history(),
            AllocationEvidence::RegisterHomes(self.custody().to_owned())
        )
    }
}
