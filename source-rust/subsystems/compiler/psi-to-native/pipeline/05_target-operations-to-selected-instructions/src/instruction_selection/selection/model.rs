use register_model::RegisterConstraintKey;
use selected_instructions::SelectedInstructionPlan;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedSelectedInstructions {
    pub(crate) plan: std::sync::Arc<SelectedInstructionPlan>,
    pub(crate) receipt: SelectedInstructionValidationReceipt,
}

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
    pub(crate) optimization_unit: optimization_core::OptimizationUnitIdentity,
    pub(crate) work_schedule: semantic_vocabulary::WorkScheduleIdentity,
}

impl SelectedInstructionValidationReceipt {
    pub const fn optimization_unit(self) -> optimization_core::OptimizationUnitIdentity {
        self.optimization_unit
    }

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
    TargetRegisterArchitectureMismatch,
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
    AmbiguousSourceShape {
        function: usize,
        first: &'static str,
        second: &'static str,
    },
    MissingConstraint(RegisterConstraintKey),
    MissingInputRegisterView {
        function: usize,
    },
    NonCanonicalVirtualRegisters {
        function: usize,
    },
    NonCanonicalBlocks {
        function: usize,
    },
    NonCanonicalInstructions {
        function: usize,
    },
    FunctionProjectionMismatch {
        function: usize,
    },
    VirtualRegisterProjectionMismatch {
        function: usize,
        register: u32,
    },
    BlockProjectionMismatch {
        function: usize,
        block: u32,
    },
    InstructionProjectionMismatch {
        function: usize,
        instruction: u32,
    },
    ConstraintOperandMismatch {
        function: usize,
        instruction: u32,
    },
    ConstraintEffectMismatch {
        function: usize,
        instruction: u32,
    },
    SuccessorProjectionMismatch {
        function: usize,
        block: u32,
    },
    UseBeforeDefinition {
        function: usize,
        instruction: u32,
        register: u32,
    },
    MultipleDefinitions {
        function: usize,
        register: u32,
    },
    ProvenancePartitionMismatch {
        function: usize,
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
            other => other,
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
