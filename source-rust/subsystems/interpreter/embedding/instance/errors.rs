// Host-facing rejection and error types for binding, invoking, and closing a `TerminalInstance`.

use semantic_vocabulary::BoundaryMachineId;

use crate::boundary::errors::TerminalInterpretError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalBindingRejection {
    ExternalCompletionRequiresDomainAdmission {
        boundary: BoundaryMachineId,
    },
    ExternalCompletionDomainMismatch {
        boundary: BoundaryMachineId,
    },
    DomainDeathCrossingAdmissionMissing {
        boundary: BoundaryMachineId,
    },
    UnknownImport {
        boundary: BoundaryMachineId,
    },
    NotRequiredImport {
        boundary: BoundaryMachineId,
    },
    ProviderRealized {
        boundary: BoundaryMachineId,
    },
    DuplicateBinding {
        boundary: BoundaryMachineId,
    },
    SignatureMismatch {
        boundary: BoundaryMachineId,
    },
    /// The adapter does not serve a guest admitted without producer trust.
    UncontainedAdapter {
        boundary: BoundaryMachineId,
    },
    InstanceClosed,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalInstanceError {
    Closed,
    /// The guest was discarded and can never resume.
    Discarded,
    UnboundImports {
        missing: Vec<BoundaryMachineId>,
    },
    UnboundExternalCompletions {
        missing: Vec<crate::engine::capabilities::TerminalExternalCompletionDemand>,
    },
    Synchronization(psi_provider_selections::PrivateWaitFailure),
    Execution(TerminalInterpretError),
}

impl TerminalInstanceError {
    /// Follow the interpreter's operation context to the resource the host refused.
    pub fn sponsor_exhaustion(&self) -> Option<&str> {
        let Self::Execution(error) = self else {
            return None;
        };
        // Peel `ExecutionSite` and `StructuralReplacement` wrappers to reach
        // the underlying host `EffectRejected`, if any.
        let mut current = error;
        loop {
            match current {
                TerminalInterpretError::ExecutionSite { cause, .. }
                | TerminalInterpretError::StructuralReplacement { cause, .. } => {
                    current = cause;
                }
                TerminalInterpretError::EffectRejected { rejection, .. } => {
                    return rejection.exhaustion_reason();
                }
                TerminalInterpretError::UnsuppliedErasedEntryInputs { .. }
                | TerminalInterpretError::ZeroInitializedArgumentInvalid { .. }
                | TerminalInterpretError::StructuralContentsArgumentInvalid { .. }
                | TerminalInterpretError::StructuralContentsResultInvalid { .. }
                | TerminalInterpretError::UnboundExternalCompletions { .. }
                | TerminalInterpretError::ExternalCompletion(_)
                | TerminalInterpretError::ExternalCompletionProviderReturned { .. }
                | TerminalInterpretError::NoNormalInvocationReturned { .. }
                | TerminalInterpretError::ScalarEntryQualificationUnsupported
                | TerminalInterpretError::HostAddressMixed
                | TerminalInterpretError::UnsupportedCapability(_)
                | TerminalInterpretError::UnsupportedSemanticVariant(_)
                | TerminalInterpretError::ScalarDescriptorNotRetained { .. }
                | TerminalInterpretError::ResidentStorage(_)
                | TerminalInterpretError::AffineFrontierMismatch
                | TerminalInterpretError::StructuralReturnAffineFrontierMismatch { .. }
                | TerminalInterpretError::UnsettledReturnFrontier { .. }
                | TerminalInterpretError::StructuralReturnClaimsMismatch { .. }
                | TerminalInterpretError::AffineProjectionNotRepresentable { .. }
                | TerminalInterpretError::AccessViewInputsRequireCustody
                | TerminalInterpretError::AccessReference(_)
                | TerminalInterpretError::AccessViewInputEstablishmentDuplicate { .. }
                | TerminalInterpretError::AccessViewInputEstablishmentUnexpected { .. }
                | TerminalInterpretError::AccessViewInputEstablishmentAliasing(_)
                | TerminalInterpretError::AccessViewReferent(_)
                | TerminalInterpretError::AccessViewInput(_)
                | TerminalInterpretError::ArgumentCount { .. }
                | TerminalInterpretError::ArgumentType { .. }
                | TerminalInterpretError::ArgumentIntegerOutsideType { .. }
                | TerminalInterpretError::StructuralArgumentCount { .. }
                | TerminalInterpretError::StructuralArgumentType { .. }
                | TerminalInterpretError::StructuralQualificationsNonCanonical
                | TerminalInterpretError::StructuralCallResultContract { .. }
                | TerminalInterpretError::StructuralArgumentPreparation { .. }
                | TerminalInterpretError::StructuralStorePreparation { .. }
                | TerminalInterpretError::ReferenceFormation { .. }
                | TerminalInterpretError::StructuralQualificationMissing(_)
                | TerminalInterpretError::StructuralArgumentAliasing(_)
                | TerminalInterpretError::StructuralPrimitiveValueCount { .. }
                | TerminalInterpretError::StructuralPrimitiveValueInvalid { .. }
                | TerminalInterpretError::StructuralPrimitiveValueType { .. }
                | TerminalInterpretError::StructuralPrimitiveStorageMissing(_)
                | TerminalInterpretError::StructuralIdentityExhausted
                | TerminalInterpretError::StructuralScalarFieldMissing { .. }
                | TerminalInterpretError::StructuralScalarFieldArgumentInvalid { .. }
                | TerminalInterpretError::StructuralBooleanFieldArgumentInvalid { .. }
                | TerminalInterpretError::StructuralBooleanFieldMissing { .. }
                | TerminalInterpretError::BoundaryQualificationMissing { .. }
                | TerminalInterpretError::ClaimTransferMismatch
                | TerminalInterpretError::OwnedValueCustodyMismatch { .. }
                | TerminalInterpretError::ContentTransformationMismatch(_)
                | TerminalInterpretError::ResourceProfile { .. }
                | TerminalInterpretError::ValueImage(_)
                | TerminalInterpretError::ValueImageGeometry(_)
                | TerminalInterpretError::CompletionReceiptMismatch
                | TerminalInterpretError::ProviderInstallationIdentityMismatch
                | TerminalInterpretError::FoldedConstantClosure(_)
                | TerminalInterpretError::InstallationServiceReach(_)
                | TerminalInterpretError::EntryResultObservation(_)
                | TerminalInterpretError::UnclosedScalarApplication(_)
                | TerminalInterpretError::ScalarApplicationEvaluation(_)
                | TerminalInterpretError::UnclosedArrayExtent(_)
                | TerminalInterpretError::TargetContextIdentityMismatch
                | TerminalInterpretError::TargetLayoutSelectionIdentityMismatch
                | TerminalInterpretError::TargetLayoutSelectionMissing(_)
                | TerminalInterpretError::TargetLayoutSelection(_)
                | TerminalInterpretError::TerminalEntry(_)
                | TerminalInterpretError::RuntimeSupplySelectionRejected { .. }
                | TerminalInterpretError::ProviderInstallationMissing(_)
                | TerminalInterpretError::VerifiedEntryMachineMissing
                | TerminalInterpretError::VerifiedCallTargetMissing(_)
                | TerminalInterpretError::VerifiedBoundaryMachineMissing(_)
                | TerminalInterpretError::VerifiedBlockMissing
                | TerminalInterpretError::VerifiedOperationMalformed { .. }
                | TerminalInterpretError::ScalarObligationViolated { .. }
                | TerminalInterpretError::VerifiedOperationContractInvalid { .. }
                | TerminalInterpretError::VerifiedStructuralPlaceMissing(_)
                | TerminalInterpretError::VerifiedValueMissing(_)
                | TerminalInterpretError::BoundaryCrashNotPermitted { .. }
                | TerminalInterpretError::Crash(_)
                | TerminalInterpretError::Work(_)
                | TerminalInterpretError::Storage(_)
                | TerminalInterpretError::StorageAllocationFailed { .. } => return None,
            }
        }
    }
}

impl std::fmt::Display for TerminalInstanceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Execution(reason) => reason.fmt(formatter),
            Self::Synchronization(reason) => reason.fmt(formatter),
            other @ Self::Closed
            | other @ Self::Discarded
            | other @ Self::UnboundImports { .. }
            | other @ Self::UnboundExternalCompletions { .. } => write!(formatter, "{other:?}"),
        }
    }
}

impl std::error::Error for TerminalInstanceError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalInstanceCloseError {
    Busy,
}
