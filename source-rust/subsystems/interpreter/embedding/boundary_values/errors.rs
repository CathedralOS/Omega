use crate::boundary::effects::TerminalEffectRejection;
use crate::boundary::results::TerminalCrash;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, MachineId, OperationId, PlaceId, ScalarType, StructuralDomainId,
    StructuralFieldId, StructuralTypeId, ValueId,
};
use terminal_psi::CrashCause;
use terminal_work::WorkMeterError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalInterpretError {
    UnsuppliedErasedEntryInputs {
        machine: MachineId,
        reason: &'static str,
    },
    ZeroInitializedArgumentInvalid {
        argument_index: u32,
    },
    StructuralContentsArgumentInvalid {
        argument_index: u32,
        reason: &'static str,
    },
    StructuralContentsResultInvalid {
        reason: &'static str,
    },
    UnboundExternalCompletions {
        missing: Vec<crate::engine::capabilities::TerminalExternalCompletionDemand>,
    },
    ExternalCompletion(crate::boundary::results::TerminalExternalCompletion),
    ExternalCompletionProviderReturned {
        boundary: BoundaryMachineId,
        edge: semantic_vocabulary::EdgeId,
    },
    NoNormalInvocationReturned {
        callee: MachineId,
        edge: semantic_vocabulary::EdgeId,
    },
    ScalarEntryQualificationUnsupported,
    /// The program offset, cast, reinterpreted or did arithmetic on a
    /// host-returned address, or compared it with an address the
    /// interpreter created.
    HostAddressMixed,
    UnsupportedCapability(crate::engine::capabilities::TerminalUnsupportedCapability),
    UnsupportedSemanticVariant(&'static str),
    ScalarDescriptorNotRetained {
        scalar_type: ScalarType,
        cause: terminal_codec::CodecError,
    },
    ResidentStorage(TerminalEffectRejection),
    AffineFrontierMismatch,
    NominalCleanupHasLiveLoans {
        cleanup: terminal_psi::OwnedCleanupInvocation,
        backing_identity: u64,
        backing_path: Vec<terminal_psi::StructuralPathSegment>,
        loan_carriers: Vec<(u64, Vec<terminal_psi::StructuralPathSegment>)>,
        loan_carrier_homes: Vec<(PlaceId, crate::boundary::values::TerminalStructuralValue)>,
    },
    StructuralReturnAffineFrontierMismatch {
        source: PlaceId,
        expected: Vec<terminal_psi::StructuralAffineDiscard>,
        actual: Vec<terminal_psi::StructuralAffineDiscard>,
    },
    UnsettledReturnFrontier {
        affine: Vec<terminal_psi::StructuralAffineDiscard>,
        claims: Vec<semantic_vocabulary::ClaimId>,
    },
    StructuralReturnClaimsMismatch {
        source: PlaceId,
        expected: Vec<terminal_psi::StructuralResultClaimBinding>,
        actual: Vec<terminal_psi::StructuralResultClaimBinding>,
        unreturned: Vec<semantic_vocabulary::ClaimId>,
    },
    AffineProjectionNotRepresentable {
        context: String,
    },
    AccessViewInputsRequireCustody,
    AccessReference(String),
    AccessViewInputEstablishmentDuplicate {
        machine: MachineId,
        position: u32,
    },
    AccessViewInputEstablishmentUnexpected {
        machine: MachineId,
        position: u32,
    },
    AccessViewInputEstablishmentAliasing(u64),
    AccessViewReferent(terminal_semantics::AccessViewReferentError),
    AccessViewInput(terminal_semantics::AccessViewInputError),
    ArgumentCount {
        expected: usize,
        actual: usize,
    },
    ArgumentType {
        value: ValueId,
        expected: ScalarType,
        actual: ScalarType,
    },
    ArgumentIntegerOutsideType {
        value: ValueId,
    },
    StructuralArgumentCount {
        expected: usize,
        actual: usize,
    },
    StructuralArgumentType {
        place: PlaceId,
        expected: StructuralTypeId,
        actual: StructuralTypeId,
    },
    StructuralQualificationsNonCanonical,
    StructuralCallResultContract {
        callee: MachineId,
        place: PlaceId,
        actual: StructuralTypeId,
        expected: Option<StructuralTypeId>,
        reason: &'static str,
    },
    StructuralArgumentPreparation {
        stage: &'static str,
        detail: String,
    },
    StructuralStorePreparation {
        stage: &'static str,
        detail: String,
    },
    ReferenceFormation {
        stage: &'static str,
        detail: String,
    },
    StructuralQualificationMissing(PlaceId),
    StructuralArgumentAliasing(u64),
    StructuralPrimitiveValueCount {
        expected: usize,
        actual: usize,
    },
    StructuralPrimitiveValueInvalid {
        argument_index: u32,
    },
    StructuralPrimitiveValueType {
        argument_index: u32,
        expected: ScalarType,
        actual: ScalarType,
    },
    StructuralPrimitiveStorageMissing(PlaceId),
    StructuralIdentityExhausted,
    StructuralScalarFieldMissing {
        source: PlaceId,
        field: StructuralFieldId,
    },
    StructuralScalarFieldArgumentInvalid {
        argument_index: u32,
        field: StructuralFieldId,
    },
    StructuralBooleanFieldArgumentInvalid {
        argument_index: u32,
        field: StructuralFieldId,
    },
    StructuralBooleanFieldMissing {
        source: PlaceId,
        field: StructuralFieldId,
    },
    BoundaryQualificationMissing {
        boundary: BoundaryMachineId,
        argument_index: u32,
        domain: StructuralDomainId,
    },
    ClaimTransferMismatch,
    OwnedValueCustodyMismatch {
        source: PlaceId,
        structural_type: StructuralTypeId,
        path_length: usize,
        path_prefix: Vec<terminal_psi::StructuralPathSegment>,
        reason: &'static str,
    },
    ContentTransformationMismatch(&'static str),
    ResourceProfile {
        boundary: BoundaryMachineId,
        diagnostic: access_vocabulary::AccessPlanDiagnostic,
    },
    ValueImage(layout_plans::MaterializationDiagnostic),
    ValueImageGeometry(terminal_semantics::StorageGeometryError),
    CompletionReceiptMismatch,
    ProviderInstallationIdentityMismatch,
    FoldedConstantClosure(&'static str),
    InstallationServiceReach(String),
    EntryResultObservation(&'static str),
    UnclosedScalarApplication(semantic_vocabulary::ScalarApplicationId),
    ScalarApplicationEvaluation(String),
    UnclosedArrayExtent(semantic_vocabulary::StructuralTypeId),
    TargetContextIdentityMismatch,
    TargetLayoutSelectionIdentityMismatch,
    TargetLayoutSelectionMissing(terminal_psi::LayoutApplicationId),
    TargetLayoutSelection(psi_target_layouts::TargetLayoutSelectionError),
    TerminalEntry(psi_target_layouts::TerminalEntryError),
    RuntimeSupplySelectionRejected {
        boundary: BoundaryMachineId,
        reason: &'static str,
    },
    ProviderInstallationMissing(BoundaryMachineId),
    VerifiedEntryMachineMissing,
    VerifiedCallTargetMissing(MachineId),
    VerifiedBoundaryMachineMissing(BoundaryMachineId),
    VerifiedBlockMissing,
    /// The verified artifact holds a shape the interpreter cannot execute.
    /// `check` is the interpreter line that refused it, so two refusals of
    /// different shapes never read as the same verdict.
    VerifiedOperationMalformed {
        check: &'static std::panic::Location<'static>,
    },
    /// A proof-bearing scalar operation received operands for which its
    /// discharged range obligation is false. The checker accepted a proof
    /// that does not hold: this is a proof defect, not a program crash,
    /// since only a trapping operation may crash at run time.
    ScalarObligationViolated {
        obligation: semantic_vocabulary::ObligationId,
    },
    VerifiedOperationContractInvalid {
        reason: &'static str,
    },
    ExecutionSite {
        machine: MachineId,
        block: BlockId,
        operation: Option<OperationId>,
        operation_tag: Option<terminal_semantics::OperationSemanticTag>,
        cause: Box<TerminalInterpretError>,
    },
    StructuralReplacement {
        operation: OperationId,
        phase: &'static str,
        cause: Box<TerminalInterpretError>,
    },
    VerifiedStructuralPlaceMissing(PlaceId),
    VerifiedValueMissing(ValueId),
    EffectRejected {
        operation: OperationId,
        rejection: TerminalEffectRejection,
    },
    BoundaryCrashNotPermitted {
        operation: OperationId,
        boundary: BoundaryMachineId,
        cause: CrashCause,
        reason: crate::boundary::effects::crash_outcome::BoundaryCrashOutcomeError,
    },
    Crash(TerminalCrash),
    Work(WorkMeterError),
    Storage(build_model::contracts::EvaluationAccountingError),
    StorageAllocationFailed {
        requested_bytes: usize,
        reason: String,
    },
}

pub use psi_provider_selections::ProviderInstallationError;

#[derive(Debug)]
pub enum TerminalArtifactInterpretError {
    Synchronization(psi_provider_selections::PrivateWaitFailure),
    ArtifactDecode(terminal_codec::CanonicalTerminalArtifactError),
    SemanticDecode(terminal_codec::CodecError),
    Execution(TerminalInterpretError),
}

impl std::fmt::Display for TerminalArtifactInterpretError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Self::Synchronization(failure) = self {
            return failure.fmt(formatter);
        }
        write!(formatter, "{self:?}")
    }
}

impl std::error::Error for TerminalArtifactInterpretError {}

/// Every interpreter refusal of an artifact shape goes through here; the
/// caller's location names the check, so the report says which one failed.
#[track_caller]
pub(crate) fn malformed() -> TerminalInterpretError {
    TerminalInterpretError::VerifiedOperationMalformed {
        check: std::panic::Location::caller(),
    }
}

/// A host-returned `address` is opaque: only storing, copying, comparing
/// with another host address or null, and passing it back to a native
/// import are defined (terminal-psi/boundary_calls.md#host-result-validation).
pub(crate) fn undetermined_nan_bits() -> TerminalInterpretError {
    TerminalInterpretError::UnsupportedSemanticVariant(
        "compile-time representation observation requires determined NaN bits",
    )
}

pub(crate) fn host_address_mixed() -> TerminalInterpretError {
    TerminalInterpretError::HostAddressMixed
}

impl TerminalInterpretError {
    pub(crate) fn in_reference_formation(self, stage: &'static str) -> Self {
        Self::ReferenceFormation {
            stage,
            detail: format!("{self:?}"),
        }
    }

    pub(crate) fn in_argument_preparation(self, stage: &'static str) -> Self {
        let detail = match self {
            // A host refusal already names the operation and its reason.
            Self::EffectRejected { .. } => return self,
            Self::StructuralArgumentPreparation { stage, detail } => {
                format!("{stage}: {detail}")
            }
            other => format!("{other:?}"),
        };
        Self::StructuralArgumentPreparation { stage, detail }
    }
}

impl From<WorkMeterError> for TerminalInterpretError {
    fn from(error: WorkMeterError) -> Self {
        Self::Work(error)
    }
}

impl std::fmt::Display for TerminalInterpretError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ExecutionSite {
                machine,
                block,
                operation,
                operation_tag,
                cause,
            } => {
                write!(
                    formatter,
                    "{cause} in {machine:?}/{block:?} at {operation:?}"
                )?;
                if let Some(tag) = operation_tag {
                    write!(formatter, " ({tag:?})")?;
                }
                Ok(())
            }
            Self::StructuralReplacement {
                operation,
                phase,
                cause,
            } => {
                write!(formatter, "{cause} during {phase} at {operation:?}")
            }
            Self::EffectRejected {
                operation,
                rejection,
            } => {
                write!(formatter, "{} at {operation:?}", rejection.reason)
            }
            Self::VerifiedOperationMalformed { check } => write!(
                formatter,
                "the verified artifact is malformed: refused by the interpreter check at {}:{}",
                check.file(),
                check.line()
            ),
            Self::ScalarObligationViolated { obligation } => write!(
                formatter,
                "the checked range obligation {obligation:?} is false for these operands: \
                 the artifact's proof does not hold"
            ),
            Self::Work(reason) => reason.fmt(formatter),
            Self::Storage(reason) => reason.fmt(formatter),
            other => write!(formatter, "{other:?}"),
        }
    }
}

impl std::error::Error for TerminalInterpretError {}
