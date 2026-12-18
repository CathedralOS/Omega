// Pre-layout physical argument and result obligations for published internal calls.

use crate::{
    InternalUnitCallSource, InternalUnitScalarArgumentSourceRecord,
    InternalUnitStructuralArgumentSourceRecord, StructuralSourceLocation, UnitParameterHomeRecord,
    UnitParameterRecord,
};
use calling_conventions::{ValuePlacement, ValueShape};
use selected_instructions::SelectedInstructionId;
use semantic_vocabulary::{MachineId, PlaceId, StructuralTypeId};
use terminal_psi::{ClaimTransfer, StructuralAccess, StructuralPathSegment};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InternalCallPlanError {
    Mismatch(&'static str),
    Unsupported(&'static str),
    Overflow,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalInternalCallPlans {
    pub functions: Vec<PhysicalFunctionInternalCalls>, // Expected unique by `machine`; duplicates are rejected by `function()`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalFunctionInternalCalls {
    pub machine: MachineId,
    pub unpublished_calls: Vec<SelectedInstructionId>, // Call instructions intentionally excluded from publication.
    pub publication: Result<InternalCallPublication, InternalCallPlanError>, // Deferred per-function error until queried.
}

impl PhysicalInternalCallPlans {
    // Rejects missing or duplicate `MachineId` rows so publication cannot silently pick one of two plans.
    pub fn function(
        &self,
        machine: MachineId,
    ) -> Result<&PhysicalFunctionInternalCalls, InternalCallPlanError> {
        let mut rows = self.functions.iter().filter(|row| row.machine == machine);
        let row = rows.next().ok_or(InternalCallPlanError::Mismatch(
            "calls have no physical function",
        ))?;
        if rows.next().is_some() {
            return Err(InternalCallPlanError::Mismatch(
                "calls have duplicate physical functions",
            ));
        }
        Ok(row)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InternalCallPublication {
    pub parameters: Vec<UnitParameterRecord>,
    pub homes: Vec<UnitParameterHomeRecord>,
    pub calls: Vec<PhysicalInternalCall>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalInternalCall {
    pub instruction: SelectedInstructionId, // Byte position is resolved only after layout.
    pub source: InternalUnitCallSource,
    pub owner: target_vocabulary::CallSiteOwner,
    pub target: MachineId,
    pub semantic_result: Option<operation_operands::values::AbstractResult>,
    pub scalar_arguments: Vec<PhysicalScalarCallArgument>,
    pub arguments: Vec<PhysicalStructuralCallArgument>,
    pub claim_transfers: Vec<ClaimTransfer>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalScalarCallArgument {
    pub parameter_index: u32,
    pub source: InternalUnitScalarArgumentSourceRecord,
    pub destination: ValuePlacement,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PhysicalArgumentSpan {
    Call, // Argument is materialized inline at the call instruction itself.
    Copy {
        extent: Vec<SelectedInstructionId>, // Full span covering the structural argument setup.
        transfers: Vec<SelectedInstructionId>, // Concrete copy/store instructions within `extent`.
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalStructuralCallArgument {
    pub place: PlaceId,
    pub access: StructuralAccess,
    pub path: Vec<StructuralPathSegment>,
    pub root_structural_type: StructuralTypeId,
    pub structural_type: StructuralTypeId,
    pub shape: ValueShape,
    pub source_byte_offset: u32,
    pub source_location: StructuralSourceLocation,
    pub call_stack_bytes: u32,
    pub fixed_array_length: Option<u64>,
    pub element_stride: Option<u32>,
    pub source: InternalUnitStructuralArgumentSourceRecord,
    pub destination: ValuePlacement,
    pub span: PhysicalArgumentSpan,
}
