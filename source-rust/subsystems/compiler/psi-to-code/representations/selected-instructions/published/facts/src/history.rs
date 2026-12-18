// Provenance record of completed selected-instruction rewrite phases and applied transformations.

use register_homes::PostAllocationSelectedTransformation;
use selected_instructions::SelectedInstructionPlanHandle;

/// What earlier selected-instruction rewrites did to the program a stage
/// receives: the program each completed Omega 04 phase ended with, and the
/// transformations they applied in order. Allocation copies it into its
/// manifest as evidence; it never chooses how a later stage runs.
/// Instruction selection's output carries the empty record.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SelectedOptimizationRecord {
    pub selected_lowering_output: Option<SelectedInstructionPlanHandle>, // Snapshot after selected-lowering phase, if run.
    pub pre_allocation_output: Option<SelectedInstructionPlanHandle>, // Snapshot after pre-allocation rewrite phase, if run.
    pub transformations: Vec<PostAllocationSelectedTransformation>, // Ordered audit log of applied transformations.
}

impl SelectedOptimizationRecord {
    /// This record followed by transformations a later stage applied.
    pub fn followed_by(
        &self,
        later: &[PostAllocationSelectedTransformation],
    ) -> Vec<PostAllocationSelectedTransformation> {
        if later.is_empty() {
            return self.transformations.clone();
        }
        if self.transformations.is_empty() {
            return later.to_vec();
        }
        let mut transformations = Vec::with_capacity(self.transformations.len() + later.len());
        transformations.extend_from_slice(&self.transformations);
        transformations.extend_from_slice(later);
        transformations
    }
}
