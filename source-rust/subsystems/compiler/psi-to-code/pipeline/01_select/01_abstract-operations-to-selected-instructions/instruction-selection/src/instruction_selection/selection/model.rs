// Defines the validated instruction-selection output wrapper, validation
// receipt, and error taxonomy.

use register_model::RegisterConstraintKey;
#[cfg(feature = "test-support")]
use selected_instructions::SelectedInstructionPlan;

#[cfg(feature = "test-support")]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedSelectedInstructions {
    pub(crate) plan: std::sync::Arc<SelectedInstructionPlan>, // Shared immutable selected instruction plan.
    pub(crate) receipt: SelectedInstructionValidationReceipt, // Proof token tying `plan` to its unit and schedule.
}

#[cfg(feature = "test-support")]
impl ValidatedSelectedInstructions {
    pub fn shared_plan(&self) -> std::sync::Arc<SelectedInstructionPlan> {
        std::sync::Arc::clone(&self.plan)
    }

    #[cfg(feature = "test-support")]
    pub fn plan(&self) -> &SelectedInstructionPlan {
        &self.plan
    }

    pub const fn receipt(&self) -> SelectedInstructionValidationReceipt {
        self.receipt
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SelectedInstructionValidationReceipt {
    pub(crate) optimization_unit: optimization_core::OptimizationUnitIdentity, // Unit identity verified during selection.
    pub(crate) work_schedule: semantic_vocabulary::WorkScheduleIdentity, // Schedule identity bound to the selected plan.
}

impl SelectedInstructionValidationReceipt {
    pub const fn optimization_unit(self) -> optimization_core::OptimizationUnitIdentity {
        self.optimization_unit
    }

    #[cfg(feature = "test-support")]
    pub const fn work_schedule(self) -> semantic_vocabulary::WorkScheduleIdentity {
        self.work_schedule
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectedInstructionError {
    SourceCustodyMismatch {
        machine: Option<semantic_vocabulary::MachineId>,
        operation: Option<semantic_vocabulary::OperationId>,
        site: compiler_check_site::CompilerCheckSite,
        reason: Option<&'static str>,
    },
    UnsupportedSourceShape {
        function: usize,
        machine: Option<semantic_vocabulary::MachineId>,
        operation: Option<semantic_vocabulary::OperationId>,
        site: compiler_check_site::CompilerCheckSite,
    },
    AtomicFormUnavailable {
        target: target::NativeTarget,
        form: selected_instructions::AtomicForm,
        function: usize,
        machine: semantic_vocabulary::MachineId,
        operation: semantic_vocabulary::OperationId,
    },
    MissingConstraint(RegisterConstraintKey),
    FunctionProjectionMismatch {
        function: usize,
    },
    ConstraintOperandMismatch {
        function: usize,
        instruction: u32,
    },
    ConstraintEffectMismatch {
        function: usize,
        instruction: u32,
    },
    UseBeforeDefinition {
        function: usize,
        instruction: u32,
        register: u32,
    },
}

impl SelectedInstructionError {
    #[track_caller]
    pub(crate) fn unsupported_shape(function: usize) -> Self {
        Self::UnsupportedSourceShape {
            function,
            machine: None,
            operation: None,
            site: compiler_check_site::CompilerCheckSite::caller(),
        }
    }

    // Attach machine and operation context only on unattributed errors so the
    // innermost failure site is never overwritten by an outer caller.
    pub(crate) fn attributed(
        self,
        machine: semantic_vocabulary::MachineId,
        operation: Option<semantic_vocabulary::OperationId>,
    ) -> Self {
        match self {
            Self::UnsupportedSourceShape {
                function,
                machine: None,
                operation: None,
                site,
            } => Self::UnsupportedSourceShape {
                function,
                machine: Some(machine),
                operation,
                site,
            },
            Self::SourceCustodyMismatch {
                machine: None,
                operation: None,
                site,
                reason,
            } => Self::SourceCustodyMismatch {
                machine: Some(machine),
                operation,
                site,
                reason,
            },
            other @ Self::SourceCustodyMismatch { .. }
            | other @ Self::UnsupportedSourceShape { .. }
            | other @ Self::AtomicFormUnavailable { .. }
            | other @ Self::MissingConstraint(_)
            | other @ Self::FunctionProjectionMismatch { .. }
            | other @ Self::ConstraintOperandMismatch { .. }
            | other @ Self::ConstraintEffectMismatch { .. }
            | other @ Self::UseBeforeDefinition { .. } => other,
        }
    }
}

failed_display!(
    SelectedInstructionError,
    "Terminal instruction selection failed"
);

impl std::error::Error for SelectedInstructionError {}

impl SelectedInstructionError {
    #[track_caller]
    pub fn custody() -> Self {
        Self::SourceCustodyMismatch {
            machine: None,
            operation: None,
            site: compiler_check_site::CompilerCheckSite::caller(),
            reason: None,
        }
    }

    #[track_caller]
    pub fn custody_because(reason: &'static str) -> Self {
        Self::SourceCustodyMismatch {
            machine: None,
            operation: None,
            site: compiler_check_site::CompilerCheckSite::caller(),
            reason: Some(reason),
        }
    }
}
