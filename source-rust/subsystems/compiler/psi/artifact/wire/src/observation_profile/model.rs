use crate::CodecError;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, EdgeId, ExternalCompletionKind, IeeeFloatFormat, IntegerType,
    MachineId, OperationId, ScalarType, ServiceId, StructuralDomainId, StructuralTypeId,
};
use terminal_psi::{
    CrashCause, CrashRouteBucket, SemanticFingerprint, StructuralAccess, StructuralMultiplicity,
    TerminalPsiIdentity, TrappingIntegerPrimitive,
};

/// Domain tag opening every canonical revision-2 observation profile.
pub const OBSERVATION_PROFILE_DOMAIN: &[u8] = b"omega.terminal.observation-profile.v2";

/// Schema version carried immediately after [`OBSERVATION_PROFILE_DOMAIN`].
pub const OBSERVATION_PROFILE_SCHEMA_VERSION: u16 = 2;

/// Complete static observation profile (`TerminalTraceV1`) bound to one validated Psi module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObservationProfile {
    pub identity: TerminalPsiIdentity,
    pub root: ObservationRootRow,
    pub crash_sites: Vec<ObservationCrashSite>,
    pub boundary_crash_sites: Vec<ObservationBoundaryCrashSite>,
    pub operation_crash_sites: Vec<ObservationOperationCrashSite>,
    pub external_event_sites: Vec<ObservationExternalEventSite>,
    pub terminal_external_sites: Vec<ObservationTerminalExternalSite>,
}

/// Mandatory root row binding the executable entry machine and its input/result comparison schemas.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObservationRootRow {
    pub entry: MachineId,
    pub inputs: Vec<ObservationInputSchema>,
    pub result: ObservationResultSchema,
}

/// Closed value-comparison rule carried by each scalar or structural schema.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ObservationComparisonRule {
    Exact,
}

/// Verifier-derived scalar comparison schema (Boolean, fixed-width integer, or IEEE interchange bits).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObservationScalarSchema {
    pub comparison: ObservationComparisonRule,
    pub scalar_type: ScalarType,
}

/// Whole-root structural comparison schema with canonical required qualifications and empty paths.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObservationStructuralSchema {
    pub comparison: ObservationComparisonRule,
    pub structural_type: StructuralTypeId,
    pub multiplicity: StructuralMultiplicity,
    pub access: StructuralAccess,
    pub qualifications: Vec<StructuralDomainId>,
}

/// Ordered argument or entry-parameter comparison schema.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObservationInputSchema {
    Scalar(ObservationScalarSchema),
    Structural(ObservationStructuralSchema),
}

/// Entry or ordinary external-event result comparison schema.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObservationResultSchema {
    Unit,
    Scalar(ObservationScalarSchema),
    Structural(ObservationStructuralSchema),
}

/// Canonical `(machine, block, edge)` site coordinate for edge-level observations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObservationEdgeSite {
    pub machine: MachineId,
    pub block: BlockId,
    pub edge: EdgeId,
}

/// Canonical `(machine, block, operation)` site coordinate for operation-level observations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObservationOperationSite {
    pub machine: MachineId,
    pub block: BlockId,
    pub operation: OperationId,
}

/// Group 3 row: explicit `Crash` terminator edge and closed cause.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObservationCrashSite {
    pub site: ObservationEdgeSite,
    pub cause: CrashCause,
}

/// Group 4 row: declared crash route on a `BoundaryCall` operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObservationBoundaryCrashSite {
    pub site: ObservationOperationSite,
    pub boundary: BoundaryMachineId,
    pub identity: String,
    pub route: CrashRouteBucket,
}

/// Closed failure denotation carried by a Group 5 trapping operation row.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObservationTrapDenotation {
    Integer {
        primitive: TrappingIntegerPrimitive,
        result: IntegerType,
        operand: IntegerType,
    },
    NonFiniteFloat(IeeeFloatFormat),
}

/// Group 5 row: operation-level trap site (`TrappingInteger` or trapping `FloatResultPolicy`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObservationOperationCrashSite {
    pub site: ObservationOperationSite,
    pub cause: CrashCause,
    pub denotation: ObservationTrapDenotation,
}

/// Closed ordinary external-event classification carried by Group 6 rows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObservationExternalEventKind {
    BoundaryCall {
        boundary: BoundaryMachineId,
        identity: String,
    },
    PortWrite {
        service: ServiceId,
        identity: String,
    },
}

/// Group 6 row: ordered ordinary external-event site (`BoundaryCall` or `PortWrite`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObservationExternalEventSite {
    pub site: ObservationOperationSite,
    pub kind: ObservationExternalEventKind,
    pub arguments: Vec<ObservationInputSchema>,
    pub result: ObservationResultSchema,
}

/// Group 7 row: non-crashing terminal-external transfer site (`ProcessExit`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObservationTerminalExternalSite {
    pub site: ObservationEdgeSite,
    pub requirement: BoundaryMachineId,
    pub identity: String,
    pub completion: ExternalCompletionKind,
    pub arguments: Vec<ObservationInputSchema>,
}

/// Specific row group or header field where a decoded profile disagreed with the module.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObservationProfileMismatch {
    Vocabulary,
    ModuleCommitment,
    RootRow,
    CrashSites,
    BoundaryCrashSites,
    OperationCrashSites,
    ExternalEventSites,
    TerminalExternalSites,
    CanonicalEncoding,
}

/// Structured failure from deriving, encoding, decoding, or verifying an observation profile.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ObservationProfileError {
    Codec(CodecError),
    EmptyProfile,
    InvalidDomainTag,
    UnsupportedSchemaVersion(u16),
    UnsupportedVocabularyMarker(u16),
    ZeroModuleCommitment,
    InvalidRootCount(u32),
    InvalidTag(&'static str, u8),
    UnexpectedRowTag {
        group: &'static str,
        expected: u8,
        actual: u8,
    },
    UnsupportedCauseInTrappingOperation(CrashCause),
    EmptyPublicIdentity(&'static str),
    NonZeroProjectedQualifications(u32),
    InvalidScalarSchema(&'static str),
    InvalidStructuralSchema(&'static str),
    InvalidPortWriteSchema,
    InvalidExternalCompletionSchema,
    NonCanonicalCrashRoute,
    NonCanonicalOrder(&'static str),
    DuplicateSite(&'static str),
    NonCanonicalEncoding,
    TrailingBytes(usize),
    UnsupportedModule(&'static str),
    UnsupportedOperation {
        kind: &'static str,
        machine: MachineId,
        block: BlockId,
        operation: OperationId,
    },
    MalformedModule(String),
    ExpectedCommitmentMismatch {
        expected: SemanticFingerprint,
        actual: SemanticFingerprint,
    },
    ProfileMismatch(ObservationProfileMismatch),
}

impl From<CodecError> for ObservationProfileError {
    fn from(error: CodecError) -> Self {
        Self::Codec(error)
    }
}

impl std::fmt::Display for ObservationProfileError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Codec(error) => write!(formatter, "observation profile wire error: {error}"),
            Self::EmptyProfile => formatter.write_str("observation profile is empty"),
            Self::InvalidDomainTag => {
                formatter.write_str("observation profile has an unrecognized domain tag")
            }
            Self::UnsupportedSchemaVersion(version) => write!(
                formatter,
                "observation profile schema version {version} is unsupported"
            ),
            Self::UnsupportedVocabularyMarker(marker) => write!(
                formatter,
                "observation profile vocabulary marker {marker} is unsupported"
            ),
            Self::ZeroModuleCommitment => {
                formatter.write_str("observation profile requires a nonzero module commitment")
            }
            Self::InvalidRootCount(count) => write!(
                formatter,
                "observation profile requires exactly one root row, found {count}"
            ),
            Self::InvalidTag(space, tag) => {
                write!(formatter, "unknown observation profile {space} tag {tag}")
            }
            Self::UnexpectedRowTag {
                group,
                expected,
                actual,
            } => write!(
                formatter,
                "observation profile {group} row expects tag {expected}, found {actual}"
            ),
            Self::UnsupportedCauseInTrappingOperation(cause) => write!(
                formatter,
                "trapping operation observation row requires Trap cause, found {cause:?}"
            ),
            Self::EmptyPublicIdentity(label) => {
                write!(formatter, "missing public observation identity for {label}")
            }
            Self::NonZeroProjectedQualifications(count) => write!(
                formatter,
                "observation of projected structural qualifications is unsupported (count {count})"
            ),
            Self::InvalidScalarSchema(reason) | Self::InvalidStructuralSchema(reason) => {
                formatter.write_str(reason)
            }
            Self::InvalidPortWriteSchema => {
                formatter.write_str("port-write observation row requires (u16, u8) -> Unit schema")
            }
            Self::InvalidExternalCompletionSchema => {
                formatter.write_str("external completion observation row requires i32 status")
            }
            Self::NonCanonicalCrashRoute => {
                formatter.write_str("boundary crash observation carries a non-canonical route")
            }
            Self::NonCanonicalOrder(group) => {
                write!(
                    formatter,
                    "observation profile {group} is not in canonical order"
                )
            }
            Self::DuplicateSite(group) => {
                write!(formatter, "duplicate observation site in {group}")
            }
            Self::NonCanonicalEncoding => {
                formatter.write_str("observation profile bytes are not in canonical form")
            }
            Self::TrailingBytes(count) => {
                write!(
                    formatter,
                    "observation profile has {count} trailing byte(s)"
                )
            }
            Self::UnsupportedModule(reason) => formatter.write_str(reason),
            Self::UnsupportedOperation {
                kind,
                machine,
                block,
                operation,
            } => write!(
                formatter,
                "unsupported {kind} observation at machine {}, block {}, operation {}",
                machine.get(),
                block.get(),
                operation.get()
            ),
            Self::MalformedModule(reason) => formatter.write_str(reason),
            Self::ExpectedCommitmentMismatch { expected, actual } => write!(
                formatter,
                "observation profile module commitment {actual} differs from expected {expected}"
            ),
            Self::ProfileMismatch(group) => write!(
                formatter,
                "observation profile differs from the canonical module observer ({group:?})"
            ),
        }
    }
}

impl std::error::Error for ObservationProfileError {}
