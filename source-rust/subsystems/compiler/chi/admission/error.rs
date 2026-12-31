//! Structured fail-closed diagnostics for external Chi admission.

use chi::ChiOrigin;
use std::fmt;

/// Exact validation rule violated during external Chi admission.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ChiAdmissionRule {
    MalformedStringPool,
    InvalidStringId,
    ParallelOriginLengthMismatch,
    InvalidRange,
    InvalidEntryMachine,
    InvalidTypeId,
    InvalidLocalNominalIndex,
    InvalidImportedNominalIndex,
    InvalidImportedMachineIndex,
    InvalidMachineIndex,
    InvalidTermId,
    InvalidPropId,
    InvalidExprId,
    InvalidStmtId,
    InvalidParameterIndex,
    InvalidLocalIndex,
    UndeclaredLocal,
    DuplicateLocalDeclaration,
    EmptyDeclarationName,
    DuplicateDeclarationName,
    DuplicateFieldOrCaseName,
    InvalidNominalBody,
    InvalidSimdVectorType,
    CyclicType,
    CyclicTerm,
    CyclicProposition,
    CyclicExpression,
    CyclicStatement,
    CyclicMachineNesting,
    MissingHostNominal,
    AmbiguousHostNominal,
    InaccessibleHostNominal,
    StaleHostNominal,
    InaccessibleHostField,
    MissingHostMachine,
    AmbiguousHostMachine,
    InaccessibleHostMachine,
    HostMachineKindMismatch,
    UnadmittedRequirementSlot,
    HostSignatureMismatch,
    UnapprovedReach,
    UncoveredCrashRoute,
    InvalidTermInPrecondition,
    InvalidTermInRanking,
    InvalidContractTermType,
    InvalidConstantLiteral,
    TypeMismatch,
    SecrecyMismatch,
    SecretControlFlowViolation,
    SecretIndexViolation,
    SecretTimingViolation,
    UnauthorizedDeclassification,
    MutabilityViolation,
    InvalidPlaceExpression,
    UseAfterMove,
    UnknownField,
    IncompleteRecordLiteral,
    UnknownSumCase,
    SumPayloadMismatch,
    CallArityMismatch,
    NestedMachineScopeViolation,
    InvalidSimdOperation,
    EmptyMatch,
    InvalidMatchPattern,
    ReturnTypeMismatch,
    TransitionReturnTypeMismatch,
    UnreachableAfterTerminator,
    UnrankedRecursion,
    MalformedReceivingEnvironment,
}

/// Fail-closed admission refusal carrying the violated rule, cold provenance
/// (`ChiOrigin`, preserving generator `guest_pc` and `op_index`), and subject index.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ChiAdmissionError {
    pub rule: ChiAdmissionRule,
    pub origin: ChiOrigin,
    pub subject_index: u32,
}

impl ChiAdmissionError {
    #[inline]
    pub const fn new(rule: ChiAdmissionRule, origin: ChiOrigin, subject_index: u32) -> Self {
        Self {
            rule,
            origin,
            subject_index,
        }
    }
}

impl fmt::Display for ChiAdmissionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "chi admission rejected {:?} at subject {}",
            self.rule, self.subject_index
        )?;
        match self.origin {
            ChiOrigin::None => Ok(()),
            ChiOrigin::SourceSpan {
                file_id,
                start_byte,
                byte_len,
            } => write!(
                formatter,
                " (source file {} bytes {}..{})",
                file_id,
                start_byte,
                start_byte.saturating_add(byte_len)
            ),
            ChiOrigin::GeneratorLocation {
                guest_pc,
                op_index,
                tag,
            } => write!(
                formatter,
                " (generator guest_pc=0x{:x} op_index={} tag_id={})",
                guest_pc,
                op_index,
                tag.raw()
            ),
        }
    }
}

impl std::error::Error for ChiAdmissionError {}
