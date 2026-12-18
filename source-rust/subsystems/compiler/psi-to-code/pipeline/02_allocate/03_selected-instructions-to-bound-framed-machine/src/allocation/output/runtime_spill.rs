// Projects runtime-spill recovery (`RuntimeSpillAllocation`) into `AllocationOutput`, pairing the final rewrite's refreshed analyses with the original source environment and history.

use super::{AllocationEvidence, AllocationOutput};
use crate::allocation::assignment::runtime_spill::RuntimeSpillAllocation;

impl RuntimeSpillAllocation {
    pub(crate) fn project_allocation(&self) -> AllocationOutput<'_> {
        let rewrite = &self.last.rewrite;
        AllocationOutput {
            program: register_homes::AllocatedProgramRef {
                selected: rewrite.transformed(),
                homes: self.homes.plan(),
            },
            selected: rewrite.selected(),
            liveness: &self.facts.liveness,
            ranges: &self.facts.ranges,
            legality: &self.facts.legality,
            homes: &self.homes,
            manifest: &self.manifest,
            environment: self.source.register_environment(),
            selections: self.source.selections(),
            budget: self.source.budget_per_pass(),
            history: self.source.history(),
            evidence: AllocationEvidence::RuntimeSpill(std::sync::Arc::clone(
                self.manifest.record(),
            )),
        }
    }
}
