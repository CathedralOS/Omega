// Leaf operation records shared by target operations: call origins, float result policies, installation calls, runtime-index selectors, and atomic storage width resolution.

use crate::{TargetStructuralArgument, TargetUnitScalarArgumentSource};
use calling_conventions::{CallPlan, ValueShape};
use operation_evidence::completion_claims::CompletionClaimSource;
use semantic_vocabulary::{
    BoundaryMachineId, ClosedScalarType, IntegerSign, IntegerType, MachineId, ScalarType,
};
use terminal_psi::{AtomicAccessEvent, CompletionReceipt, ProviderCandidateConformance};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NativeCallOrigin {
    Authored,
    ProgramEntry {
        boundary: BoundaryMachineId,
        entry: MachineId,
        source_signature: [u8; 32],
        completion_claim_sources: Vec<CompletionClaimSource>,
        completion_receipts: Vec<CompletionReceipt>,
    },
    InstalledProvider {
        boundary: BoundaryMachineId,
        provider: ProviderCandidateConformance,
        completion_claim_sources: Vec<CompletionClaimSource>,
        completion_receipts: Vec<CompletionReceipt>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetFloatResultPolicy {
    Trapping {
        raw_result: TargetUnitScalarArgumentSource,
    },
    Saturating {
        raw_result: TargetUnitScalarArgumentSource,
        eligible: TargetUnitScalarArgumentSource,
    },
}

impl TargetFloatResultPolicy {
    pub fn operands(self) -> impl Iterator<Item = TargetUnitScalarArgumentSource> {
        match self {
            Self::Trapping { raw_result } => [None, Some(raw_result)],
            Self::Saturating {
                eligible,
                raw_result,
            } => [Some(eligible), Some(raw_result)],
        }
        .into_iter()
        .flatten()
    }

    pub fn semantic_policy(self) -> terminal_psi::FloatResultPolicy {
        match self {
            Self::Trapping { raw_result } => terminal_psi::FloatResultPolicy::Trapping {
                raw_result: raw_result.source_value(),
            },
            Self::Saturating {
                eligible,
                raw_result,
            } => terminal_psi::FloatResultPolicy::Saturating {
                eligible: eligible.source_value(),
                raw_result: raw_result.source_value(),
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetInstallationCall {
    pub role: crate::InstallationCallRole,
    pub callee: MachineId,
    pub call_plan: CallPlan,
    pub arguments: Vec<TargetStructuralArgument>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetStructuralRuntimeIndex {
    pub operand: TargetUnitScalarArgumentSource,
    pub stride: u32,
    /// A fixed source collection bound, or None for a descriptor-carried bound.
    pub extent: Option<u64>,
    /// Together with the operation owner, identifies the admitted index proof.
    pub obligation: semantic_vocabulary::ObligationId,
}

pub fn atomic_storage_integer_type(
    event: AtomicAccessEvent,
    logical_type: ScalarType,
) -> Option<IntegerType> {
    atomic_storage_integer_type_closed(event, logical_type.try_into().ok()?)
        .map(semantic_vocabulary::ClosedIntegerType::as_checking)
}

pub fn atomic_storage_integer_type_closed(
    event: AtomicAccessEvent,
    logical_type: ClosedScalarType,
) -> Option<semantic_vocabulary::ClosedIntegerType> {
    if !event.ordering_is_legal() {
        return None;
    }
    // Artifact-backed consumers supply their retained closed descriptor;
    // independent metadata callers close once in the wrapper above.
    // Booleans live in an 8-bit unsigned slot and disallow arithmetic RMW;
    // 128-bit cells require explicit event support; address integers are excluded.
    match logical_type {
        ClosedScalarType::Boolean
            if !matches!(event, AtomicAccessEvent::ReadModifyWrite { .. }) =>
        {
            semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 8).ok()
        }
        ClosedScalarType::Integer(integer)
            if integer.bits() == 128
                && semantic_vocabulary::AtomicCellType::from_scalar(logical_type.as_checking())
                    .is_some_and(|cell| event.supports_cell(cell)) =>
        {
            Some(integer)
        }
        ClosedScalarType::Integer(integer)
            if !integer.is_address() && ValueShape::for_closed_integer(integer).is_some() =>
        {
            Some(integer)
        }
        ClosedScalarType::BooleanBits(_)
        | ClosedScalarType::Integer(_)
        | ClosedScalarType::IeeeFloat(_)
        | ClosedScalarType::Callable(_) => None,
    }
}

#[cfg(test)]
mod width_closure_tests;
