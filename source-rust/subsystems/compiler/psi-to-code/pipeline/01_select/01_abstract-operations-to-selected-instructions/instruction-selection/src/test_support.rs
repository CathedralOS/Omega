pub use crate::input::{BoundInstallations, InstallationBindingError};
pub use crate::installation_resources::InstallationRequirements;

pub use crate::streaming::PreparedSelectionSession;
use crate::{OptimizedSelectionPipelineError, streaming::SelectionPreparation};
pub use legalized_operations::function_ranges::SingleRange;
use std::sync::Arc;

/// Hand-authored plans have no authority to publish emission facts.
pub struct FixtureInput(
    pub legalized_operations::PreparedExecutionPlan,
    pub BoundInstallations,
);
impl TryFrom<FixtureInput> for SelectionPreparation<()> {
    type Error = OptimizedSelectionPipelineError;
    fn try_from(FixtureInput(plan, installations): FixtureInput) -> Result<Self, Self::Error> {
        let selections = optimization_core::OptimizationSelections::default();
        let program = legalized_operations::PreparedInstructionSelection {
            plan: Arc::new(plan),
            target_rules: selections
                .project_phase(optimization_core::OptimizationExecutionPhase::TargetOperations),
            selections,
            budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
        };
        Ok(Self {
            program,
            installation_facts: Arc::new(installations),
            features: target::X86FeatureSet::EMPTY,
            disabled_features: target::X86FeatureSet::EMPTY,
            aarch64_features: target::Aarch64FeatureSet::EMPTY,
            aarch64_disabled_features: target::Aarch64FeatureSet::EMPTY,
            permits_vectors: true,
            crypto_rounds: Vec::new(),
            publication: (),
        })
    }
}

#[cfg(test)]
use legalized_operations as operations;
#[cfg(test)]
use target_vocabulary::TerminalPsiProvenance;
#[cfg(test)]
#[path = "../../../../../representations/target-operations/legalized-operations/tests/fixtures/slab.rs"]
pub(crate) mod fixtures;

#[cfg(test)]
pub(crate) fn fixture_slab(input: fixtures::FunctionFixture) -> operations::LegalizedSlab {
    let mut slab = operations::LegalizedSlab::default();
    let header = input.write(&mut slab);
    slab.finish(header)
}
