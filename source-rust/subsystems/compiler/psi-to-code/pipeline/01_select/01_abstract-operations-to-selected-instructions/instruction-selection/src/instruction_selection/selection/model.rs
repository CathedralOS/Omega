// Instruction selection errors.
use register_model::RegisterConstraintKey;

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
