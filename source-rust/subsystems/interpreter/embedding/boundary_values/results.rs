// Execution outcome, status, crash, and external-completion result types.

use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::values::{
    TerminalAggregateValue, TerminalScalarValue, TerminalStructuralValue,
};
use crate::storage::scalar_array::TerminalScalarArrayResult;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, CanonicalStructuralPathSegment, ClaimId, MachineId, OperationId,
    StructuralFieldId,
};
use terminal_psi::CrashCause;
use terminal_work::{WorkBudgetExhausted, WorkMeterError};

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum TerminalExecutionResult {
    Unit,
    Scalar(TerminalScalarValue),
    Structural(TerminalStructuralResult),
    ScalarCase(TerminalScalarCaseResult),
    ScalarArray(TerminalScalarArrayResult),
}

#[derive(Clone, record_storage::Record)]
pub struct TerminalStructuralResult {
    pub value: TerminalStructuralValue,
    pub claims: Vec<ClaimId>,
    // Returning a supplied value restores its host identity. Keep its local
    // storage location so later reads still inspect this instance.
    pub(crate) observation_home: Option<super::values::StructuralRuntimePlace>,
}

impl TerminalStructuralResult {
    pub fn new(value: TerminalStructuralValue, claims: Vec<ClaimId>) -> Self {
        Self {
            value,
            claims,
            observation_home: None,
        }
    }

    pub(crate) fn observation_value(&self) -> std::borrow::Cow<'_, TerminalStructuralValue> {
        match &self.observation_home {
            None => std::borrow::Cow::Borrowed(&self.value),
            Some(home) => {
                let mut value = self.value.clone();
                value.opaque_identity = home.opaque_identity;
                value.path.clone_from(&home.path);
                std::borrow::Cow::Owned(value)
            }
        }
    }
}

// Equality compares only the semantic value and claims, ignoring `observation_home`.
impl PartialEq for TerminalStructuralResult {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value && self.claims == other.claims
    }
}

impl Eq for TerminalStructuralResult {}

impl std::fmt::Debug for TerminalStructuralResult {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TerminalStructuralResult")
            .field("value", &self.value)
            .field("claims", &self.claims)
            .finish()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TerminalScalarCaseResult {
    storage: std::sync::Arc<ScalarCaseStorage>,
}

#[derive(record_storage::Record)]
struct ScalarCaseStorage {
    value: TerminalAggregateValue,
    #[record(skip)]
    _lease: Option<build_model::accounting::EvaluationStorageLease>, // Held until the last Arc clone drops.
}

impl TerminalScalarCaseResult {
    pub fn value(&self) -> &TerminalAggregateValue {
        &self.storage.value
    }

    pub(crate) fn collect(
        declaration: &terminal_psi::StructuralTypeDeclaration,
        case: semantic_vocabulary::StructuralCaseId,
        count: usize,
        fields: impl IntoIterator<
            Item = Result<(StructuralFieldId, TerminalScalarValue), TerminalInterpretError>,
        >,
        account: Option<&build_model::accounting::EvaluationInvocationAccount>,
    ) -> Result<Self, TerminalInterpretError> {
        let cells = u64::try_from(count).map_err(|_| crate::boundary::errors::malformed())?;
        let lease = account
            .map(|account| account.reserve_storage(cells, 0))
            .transpose()
            .map_err(TerminalInterpretError::Storage)?;
        let mut payload = Vec::new();
        let requested_bytes = count
            .checked_mul(std::mem::size_of::<crate::TerminalBoundaryStorageValue>())
            .ok_or(crate::boundary::errors::malformed())?;
        payload.try_reserve_exact(count).map_err(|reason| {
            TerminalInterpretError::StorageAllocationFailed {
                requested_bytes,
                reason: reason.to_string().into(),
            }
        })?;
        let mut fields = fields.into_iter();
        for _ in 0..count {
            let (field, scalar) = fields
                .next()
                .ok_or(crate::boundary::errors::malformed())??;
            payload.push(crate::TerminalBoundaryStorageValue {
                path: vec![CanonicalStructuralPathSegment::Field(field)],
                contents: super::values::scalar_contents(scalar),
            });
        }
        if fields.next().is_some() {
            return Err(crate::boundary::errors::malformed());
        }
        let mut value = TerminalAggregateValue {
            structural_type: declaration.id,
            result_case: Some(case),
            fields: payload,
        };
        value.set_declared_scalar_storage(declaration, |_| None)?;
        Ok(Self {
            storage: std::sync::Arc::new(ScalarCaseStorage {
                value,
                _lease: lease,
            }),
        })
    }
}

impl std::fmt::Debug for ScalarCaseStorage {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.value.fmt(formatter)
    }
}
impl PartialEq for ScalarCaseStorage {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}
impl Eq for ScalarCaseStorage {}

pub(crate) fn meter_status(
    error: WorkMeterError,
) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
    match error {
        WorkMeterError::Exhausted(exhaustion) => {
            Ok(TerminalExecutionStatus::SponsorExhausted(exhaustion))
        }
        other @ WorkMeterError::PaymentRefused { .. }
        | other @ WorkMeterError::ConditionalEdgeNotSelected
        | other @ WorkMeterError::EdgeNotOwnedByTerminator(_)
        | other @ WorkMeterError::AccountingOverflow(_)
        | other @ WorkMeterError::BudgetOverflow => Err(TerminalInterpretError::Work(other)),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminalExecutionStatus {
    Complete(TerminalExecutionResult),
    SponsorExhausted(WorkBudgetExhausted),
    AwaitingEffect(crate::TerminalSuspension),
    HostComputationPending(TerminalEffectWait),
    Crashed(TerminalCrash),
    ExternalCompletion(TerminalExternalCompletion),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalEffectWait {
    pub program: terminal_codec::TerminalExecutionIdentity,
    pub machine: MachineId,
    pub block: BlockId,
    pub operation: OperationId,
    pub boundary: BoundaryMachineId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalExternalCompletion {
    pub machine: MachineId,
    pub block: BlockId,
    pub edge: semantic_vocabulary::EdgeId,
    pub boundary: BoundaryMachineId,
    pub kind: semantic_vocabulary::ExternalCompletionKind,
    pub return_code: i32,
    pub frontier_lower_bound: Vec<ClaimId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalCrash {
    pub site: TerminalCrashSite,
    pub cause: CrashCause,
    pub site_guard: Vec<terminal_psi::CrashPredicateTerm>,
    pub frontier_lower_bound: Vec<ClaimId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TerminalCrashSite {
    Edge(semantic_vocabulary::EdgeId),
    Operation {
        machine: MachineId,
        block: BlockId,
        operation: OperationId,
    },
    BoundaryCall {
        machine: MachineId,
        block: BlockId,
        operation: OperationId,
        boundary: BoundaryMachineId,
    },
}
