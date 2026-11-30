pub use optimization_core::OptimizationUnitIdentity;
pub use selected_instructions::SelectedInstructionPlan;
pub use semantic_vocabulary::WorkScheduleIdentity;

/// Keeps `ValidatedSelectedAnalysis` closed to the types the macro admits.
pub trait Sealed {}
