// Read-only views (`SelectedProgramView`, `SelectedProgramRef`,
// `OwnedSelectedProgram`) and the sealed `ValidatedSelectedAnalysis` marker
// over a `SelectedInstructionPlan`.
//
// Analyses accept any `SelectedProgramView` so they can run uniformly over
// `SelectedProgram`, a borrowed `SelectedProgramRef`, or a retained
// `OwnedSelectedProgram`. Downstream stages that must never accept an
// unvalidated `SelectedInstructionPlan` bound on `ValidatedSelectedAnalysis`,
// which is sealed via `validated_selected_support::Sealed` and only implemented
// for instruction selection's output and rewrite results admitted through
// `validated_selected_analysis!`.

// Scope boundary: this module only exposes view adapters and the sealed
// admission trait; actual plan validation happens in the producing stages and
// analysis modules.

use optimization_core::OptimizationUnitIdentity;
use selected_instructions::{CurrentSelectedProgram, SelectedInstructionPlan, SelectedProgram};
use semantic_vocabulary::WorkScheduleIdentity;

pub trait SelectedProgramView {
    fn selected_plan(&self) -> &SelectedInstructionPlan;
    fn shared_selected_plan(&self) -> std::sync::Arc<SelectedInstructionPlan>;
    fn optimization_unit_identity(&self) -> OptimizationUnitIdentity;
    fn work_schedule_identity(&self) -> WorkScheduleIdentity;

    fn current_program(&self) -> CurrentSelectedProgram<'_> {
        CurrentSelectedProgram {
            plan: self.selected_plan(),
            optimization_unit: self.optimization_unit_identity(),
            work_schedule: self.work_schedule_identity(),
        }
    }
}

#[derive(Clone, Copy)]
pub struct SelectedProgramRef<'program> {
    program: &'program dyn SelectedProgramView,
}

impl<'program> SelectedProgramRef<'program> {
    pub fn plan(self) -> &'program SelectedInstructionPlan {
        self.program.selected_plan()
    }

    pub fn new(program: &'program impl SelectedProgramView) -> Self {
        Self { program }
    }
}

impl SelectedProgramView for SelectedProgramRef<'_> {
    fn shared_selected_plan(&self) -> std::sync::Arc<SelectedInstructionPlan> {
        self.program.shared_selected_plan()
    }

    fn selected_plan(&self) -> &SelectedInstructionPlan {
        self.program.selected_plan()
    }

    fn optimization_unit_identity(&self) -> OptimizationUnitIdentity {
        self.program.optimization_unit_identity()
    }

    fn work_schedule_identity(&self) -> WorkScheduleIdentity {
        self.program.work_schedule_identity()
    }
}

impl SelectedProgramView for SelectedProgram {
    fn shared_selected_plan(&self) -> std::sync::Arc<SelectedInstructionPlan> {
        self.shared_plan()
    }

    fn selected_plan(&self) -> &SelectedInstructionPlan {
        self.plan()
    }

    fn optimization_unit_identity(&self) -> OptimizationUnitIdentity {
        self.optimization_unit()
    }

    fn work_schedule_identity(&self) -> WorkScheduleIdentity {
        self.work_schedule()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OwnedSelectedProgram {
    plan: std::sync::Arc<SelectedInstructionPlan>, // Shared immutable plan retained via `Arc::clone`.
    optimization_unit: OptimizationUnitIdentity,
    work_schedule: WorkScheduleIdentity, // Must match `plan.work_schedule`.
}

impl OwnedSelectedProgram {
    pub fn retain(source: &impl SelectedProgramView) -> Self {
        Self {
            plan: source.shared_selected_plan(),
            optimization_unit: source.optimization_unit_identity(),
            work_schedule: source.work_schedule_identity(),
        }
    }
}

impl SelectedProgramView for OwnedSelectedProgram {
    fn selected_plan(&self) -> &SelectedInstructionPlan {
        &self.plan
    }
    fn shared_selected_plan(&self) -> std::sync::Arc<SelectedInstructionPlan> {
        std::sync::Arc::clone(&self.plan)
    }
    fn optimization_unit_identity(&self) -> OptimizationUnitIdentity {
        self.optimization_unit
    }
    fn work_schedule_identity(&self) -> WorkScheduleIdentity {
        self.work_schedule
    }
}

/// A selected program a stage may treat as already validated: instruction
/// selection's output, a retained copy or view of it, or a stage's own
/// validated rewrite result. Stage code that must never receive an
/// unchecked `SelectedInstructionPlan` bounds on this trait. The trait is
/// sealed; stages 06 and 07 admit their rewrite results through
/// `validated_selected_analysis!`.
pub trait ValidatedSelectedAnalysis:
    crate::validated_selected_support::Sealed + SelectedProgramView
{
}

/// Names `validated_selected_analysis!` expands to in the stage crates.
#[doc(hidden)]
pub mod validated_selected_support;

crate::validated_selected_analysis!(@sealed SelectedProgram);
crate::validated_selected_analysis!(@sealed OwnedSelectedProgram);
crate::validated_selected_analysis!(@sealed SelectedProgramRef<'_>);
