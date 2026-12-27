// Legalized scalar, runtime-index, call, foreign-call, and case-payload operand records shared across native forms.

pub use crate::TargetDescriptorOrigin as LegalizedDescriptorOrigin;
use calling_conventions::{CallPlan, ValuePlacement};
use operation_evidence::provenance::ValueDefinitionSite;
use semantic_vocabulary::{
    BoundaryMachineId, ClosedScalarType, ObligationId, StructuralFieldId, ValueId,
};
use terminal_psi::CrashRouteBucket;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LegalizedValueDefinition {
    pub value: ValueId,
    pub scalar_type: ClosedScalarType,
    pub definition_site: ValueDefinitionSite,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LegalizedRuntimeIndexOperand {
    pub operand: operation_operands::values::AbstractResult,
    pub stride: u32,                                   // Element stride in bytes.
    pub extent: Option<u64>, // Fixed collection bound, or `None` when descriptor-carried.
    pub obligation: semantic_vocabulary::ObligationId, // Admitted bounds-proof obligation id.
    pub accepted_fact: optimization_core::AcceptedObligationFactIdentity, // Fact identity tying this index to the checked proof.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedScalarCall {
    pub suspension_crossing: Option<semantic_vocabulary::SuspensionCrossingId>,
    pub descriptor_origins: std::sync::Arc<[LegalizedDescriptorOrigin]>, // Conservative backing union for returned descriptors.
    pub access_bindings: std::sync::Arc<[crate::TargetAccessCallBinding]>,
    pub source: crate::NativeCallOrigin,
    pub target: crate::NativeCallTarget,
    pub call_plan: CallPlan,
    pub arguments: std::sync::Arc<[LegalizedScalarArgument]>,
    pub result_placement: Option<ValuePlacement>,
    pub structural_result: Option<terminal_psi::StructuralOperationResult>,
    pub claim_transfers: std::sync::Arc<[terminal_psi::ClaimTransfer]>,
    pub requirement_obligations: std::sync::Arc<[ObligationId]>,
    pub crash_continuations: std::sync::Arc<[CrashRouteBucket]>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LegalizedScalarArgument {
    Scalar {
        source: operation_operands::values::AbstractResult,
        placement: ValuePlacement,
    },
    Structural {
        semantic: terminal_psi::StructuralArgument,
        target: crate::TargetStructuralArgument,
        indices: std::sync::Arc<[LegalizedRuntimeIndexOperand]>, // One joined row per `RuntimeIndex` segment in `semantic.path`, in path order.
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LegalizedNormalizedForeignCall {
    pub suspension_crossing: Option<semantic_vocabulary::SuspensionCrossingId>,
    pub boundary: BoundaryMachineId,
    pub provider_execution: crate::ExternalExecutionBinding,
    pub binding: crate::NormalizedForeignCallBinding,
    pub scalar_arguments: std::sync::Arc<[crate::NormalizedForeignScalarArgument]>,
    pub structural_arguments: std::sync::Arc<[crate::NormalizedForeignStructuralArgument]>,
    pub structural_indices: std::sync::Arc<[std::sync::Arc<[LegalizedRuntimeIndexOperand]>]>, // Exact bound operands, in structural argument order and then path order.
    pub result: crate::TargetBoundaryResult,
    pub callbacks: std::sync::Arc<[crate::TargetNativeCallbackArgument]>,
    pub descriptor_input: Option<crate::DescriptorInputGuard>, // Target producer's count guard for a descriptor-reading import.
}

impl LegalizedRuntimeIndexOperand {
    /// Compares the selector's semantic identity, geometry and proof key across
    /// the target handoff. The target operand's ABI location is checked by its
    /// own source-correspondence rules, not by this semantic comparison.
    pub fn matches_target(&self, target: &crate::TargetStructuralRuntimeIndex) -> bool {
        self.operand.value == target.operand.source_value()
            && self.operand.scalar_type == target.operand.scalar_type()
            && self.stride == target.stride
            && self.extent == target.extent
            && self.obligation == target.obligation
    }
}

impl From<&crate::TargetUnitScalarCallArgument> for LegalizedScalarArgument {
    fn from(argument: &crate::TargetUnitScalarCallArgument) -> Self {
        Self::Scalar {
            source: operation_operands::values::AbstractResult {
                value: argument.source_value(),
                scalar_type: argument.scalar_type(),
            },
            placement: argument.placement.clone(),
        }
    }
}

impl LegalizedScalarArgument {
    pub const fn scalar_source(&self) -> Option<ValueId> {
        match self {
            Self::Scalar { source, .. } => Some(source.value),
            Self::Structural { .. } => None,
        }
    }
    pub const fn placement(&self) -> &ValuePlacement {
        match self {
            Self::Scalar { placement, .. } => placement,
            Self::Structural { target, .. } => &target.destination,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LegalizedStructuralCasePayload {
    pub field: StructuralFieldId,
    pub field_byte_offset: u32,
    pub parameter: crate::LegalizedValueDefinition, // Target-block scalar arrival defined after observing the selected case payload.
}
