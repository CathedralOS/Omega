// Internal macro-support re-exports and the `Sealed` supertrait that closes `ValidatedSelectedAnalysis` to admitted types.

pub use optimization_core::OptimizationUnitIdentity;
pub use selected_instructions::SelectedInstructionPlan;
pub use semantic_vocabulary::WorkScheduleIdentity;

/// Keeps `ValidatedSelectedAnalysis` closed to the types the macro admits.
pub trait Sealed {}
