// Legalization validator identity and structured error types raised while
// preparing or auditing a target execution plan.

use std::sync::Arc;

use optimization_core::OptimizationValidatorIdentity;

pub(crate) fn legalization_validator_identity() -> OptimizationValidatorIdentity {
    OptimizationValidatorIdentity::from_canonical_bytes(
        b"omega.terminal-target-legalization-independent-replay.v75",
    )
}

/// Errors raised while preparing or validating a target execution plan.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LegalizationError {
    InstructionMetadata {
        machine: Option<semantic_vocabulary::MachineId>,
        operation: Option<semantic_vocabulary::OperationId>,
        reason: &'static str,
    },
    /// The plan stage 04 published differs from the plan the validator
    /// derived from the target operations, or states a closed type the
    /// module does not retain. `machine` names the first function that
    /// differs; `None` means the plan's header or its seal.
    PublishedPlanMismatch {
        machine: Option<semantic_vocabulary::MachineId>,
        part: &'static str,
    },
    CallableValueProvenance {
        reason: &'static str,
    },
    CallablePublication {
        cause: target_vocabulary::NativeExecutionFactsError,
    },
    CallableBindings {
        reason: Arc<str>,
    },
    InstalledInterruptAssociation {
        operation: Option<semantic_vocabulary::OperationId>,
        reason: &'static str,
    },
    SourceCustodyMismatch {
        machine: Option<semantic_vocabulary::MachineId>,
        operation: Option<semantic_vocabulary::OperationId>,
        site: compiler_check_site::CompilerCheckSite,
        cause: Option<Arc<str>>,
    },
}

impl std::fmt::Display for LegalizationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "target legalization failed: {self:?}")
    }
}

impl std::error::Error for LegalizationError {}

impl LegalizationError {
    pub(crate) fn instruction_metadata(reason: &'static str) -> Self {
        Self::InstructionMetadata {
            machine: None,
            operation: None,
            reason,
        }
    }

    #[track_caller]
    pub fn custody() -> Self {
        Self::custody_reason(None)
    }

    /// Keep the failed query's reason as well as this conversion's site.
    /// Some input queries expose only Debug, so retain that description
    /// without imposing another error vocabulary on their owners.
    #[track_caller]
    pub(crate) fn custody_with_cause(cause: impl std::fmt::Debug) -> Self {
        Self::custody_reason(Some(Arc::from(format!("{cause:?}"))))
    }

    #[track_caller]
    fn custody_reason(cause: Option<Arc<str>>) -> Self {
        Self::SourceCustodyMismatch {
            machine: None,
            operation: None,
            site: compiler_check_site::CompilerCheckSite::caller(),
            cause,
        }
    }

    pub(crate) fn attributed(
        self,
        machine: semantic_vocabulary::MachineId,
        operation: Option<semantic_vocabulary::OperationId>,
    ) -> Self {
        match self {
            Self::InstructionMetadata {
                machine: None,
                operation: reported,
                reason,
            } => Self::InstructionMetadata {
                machine: Some(machine),
                operation: reported.or(operation),
                reason,
            },
            Self::SourceCustodyMismatch {
                machine: None,
                operation: None,
                site,
                cause,
            } => Self::SourceCustodyMismatch {
                machine: Some(machine),
                operation,
                site,
                cause,
            },
            other @ Self::InstructionMetadata { .. }
            | other @ Self::PublishedPlanMismatch { .. }
            | other @ Self::CallableValueProvenance { .. }
            | other @ Self::CallablePublication { .. }
            | other @ Self::CallableBindings { .. }
            | other @ Self::InstalledInterruptAssociation { .. }
            | other @ Self::SourceCustodyMismatch { .. } => other,
        }
    }
}
