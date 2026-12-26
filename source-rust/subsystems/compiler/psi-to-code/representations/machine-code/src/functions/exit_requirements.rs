// Per-instruction return, trap, and effect obligations extracted during encoding
// so whole-function exit checking does not need source operands.

use crate::{WholeFunctionReturnValueEvidence, layout_requirements::EncodedAlternativeDeclaration};
use register_model::RegisterUnitId;
use selected_instructions::{
    MachineAlternativeFamily, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedTrapBehavior, SelectedBlockId, SelectedInstructionId,
};
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WholeFunctionExitContractError {
    RootMismatch,
    UnsupportedTargetPolicy,
    MissingArchitecturalView(&'static str),
    InvalidConvention,
    DuplicateInstruction(SelectedInstructionId),
    MissingInstruction(SelectedInstructionId),
    FunctionRosterMismatch(MachineId),
    FramePreservationMismatch(MachineId),
    BlockRosterMismatch(SelectedBlockId),
    InstructionRosterMismatch(SelectedInstructionId),
    CalleeSavedWrite {
        instruction: SelectedInstructionId,
        unit: RegisterUnitId,
    },
    LinkRegisterWrite(SelectedInstructionId),
    NonReturnStackEffect(SelectedInstructionId),
    NonReturnMemoryEffect(SelectedInstructionId),
    NonReturnControlEffect(SelectedInstructionId),
    ReturnOperandMismatch(SelectedInstructionId),
    ReturnEncodingMismatch(SelectedInstructionId),
    ReturnEffectsMismatch(SelectedInstructionId),
    ReturnPlacementMismatch(SelectedInstructionId),
    OffsetOverflow,
    ArtifactMismatch,
}

impl std::fmt::Display for WholeFunctionExitContractError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "invalid terminal whole-function exit contract: {self:?}"
        )
    }
}

impl std::error::Error for WholeFunctionExitContractError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExitUnitSpan {
    pub start: u32,
    pub len: u32,
}

impl ExitUnitSpan {
    pub const EMPTY: Self = Self { start: 0, len: 0 };
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedExitRequirements {
    pub encoding: ExitEncoding,
    pub abi: register_environment::TargetExitAbi,
    pub unit_pool: Vec<RegisterUnitId>, // Flat slab backing every `ExitRowRequirements::{unit_defs, unit_clobbers}`.
    pub functions: Vec<ExitFunctionRequirements>,
}
/// The exit checker compares final layout bytes and register effects with the
/// encoder's declarations. The byte and footprint arenas are immutable and shared.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExitEncoding {
    pub machine: post_allocation_machine::PostAllocationMachinePlanHandle,
    /// The encoding these requirements were read from; layouts name the same one.
    pub pre_layout: crate::SelectedFormEncodingHandle,
    pub frame: Option<std::sync::Arc<crate::TargetFrameLayoutPlan>>,
    pub decoded: std::sync::Arc<crate::SelectedFormEncodedRowStore>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExitInstructionDisposition {
    Retained,
    Elided,
    FusedBranch,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExitInstructionForm {
    Encoded,
    InternalCall(std::sync::Arc<crate::SelectedFormInternalMachineFixup>),
    ForeignCall(std::sync::Arc<crate::SelectedFormNormalizedForeignCallFixup>),
    DeferredControl,
    ImageAddress,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExitInstructionEncoding {
    pub alternative: selected_instructions::MachineAlternativeKey,
    pub disposition: ExitInstructionDisposition,
    pub form: ExitInstructionForm,
    pub address: crate::SelectedFormAddressHandle,
    pub code: crate::SelectedFormEncodedByteSpan,
    pub footprint: crate::SelectedFormDecodedFootprintHandle,
}

impl ExitInstructionEncoding {
    pub fn from_row(row: &crate::SelectedFormEncodingRow) -> Self {
        use crate::{
            SelectedFormEncodingState as State, SelectedFormMachineDisposition as Disposition,
        };
        let form = match &row.state {
            State::Encoded => ExitInstructionForm::Encoded,
            State::DeferredControl { .. } => ExitInstructionForm::DeferredControl,
            State::UnresolvedInternalMachineCall { fixup } => {
                ExitInstructionForm::InternalCall(fixup.clone())
            }
            State::UnresolvedNormalizedForeignCall { fixup } => {
                ExitInstructionForm::ForeignCall(fixup.clone())
            }
            State::UnresolvedImageAddress { .. } => ExitInstructionForm::ImageAddress,
        };
        let disposition = match row.machine_disposition {
            Disposition::RetainedV1 => ExitInstructionDisposition::Retained,
            Disposition::Aarch64ElidedCompareI64ZeroV1 { .. }
            | Disposition::Aarch64ElidedSameViewCopyI64V1 { .. } => {
                ExitInstructionDisposition::Elided
            }
            Disposition::Aarch64FusedBranchNonZeroToCbnzV1 { .. } => {
                ExitInstructionDisposition::FusedBranch
            }
        };
        Self {
            alternative: row.alternative,
            form,
            disposition,
            address: row.address,
            code: row.code,
            footprint: row.footprint,
        }
    }

    pub fn decoded<'a>(
        &self,
        store: &'a crate::SelectedFormEncodedRowStore,
    ) -> Option<(&'a [u8], &'a crate::SelectedFormDecodedFootprint)> {
        Some((store.bytes(self.code), store.footprint(self.footprint)?))
    }
}

impl EncodedExitRequirements {
    #[inline]
    pub fn units(&self, span: ExitUnitSpan) -> &[RegisterUnitId] {
        let start = span.start as usize;
        let end = start + span.len as usize;
        &self.unit_pool[start..end]
    }

    pub fn function(&self, machine: MachineId) -> Option<&ExitFunctionRequirements> {
        // :DenseMachineLookup
        if let Ok(index) = usize::try_from(machine.get().saturating_sub(1))
            && let Some(function) = self.functions.get(index)
            && function.machine == machine
        {
            return Some(function);
        }
        self.functions
            .iter()
            .find(|function| function.machine == machine)
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExitFunctionRequirements {
    pub machine: MachineId,
    pub blocks: Vec<ExitBlockRequirements>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExitBlockRequirements {
    pub block: SelectedBlockId,
    pub instructions: Vec<ExitRowRequirements>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExitRowRequirements {
    pub encoding: ExitInstructionEncoding,
    pub instruction: SelectedInstructionId,
    pub alternative: EncodedAlternativeDeclaration,
    pub unit_defs: ExitUnitSpan,
    pub unit_clobbers: ExitUnitSpan,
    pub source: ExitSourceRequirements,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExitSpecialSourceRequirements {
    pub comparison_branch: Option<MachineAlternativeFamily>,
    pub call: Option<selected_instructions::SelectedCallTarget>,
    pub foreign: Option<register_model::RegisterConstraintKey>,
    pub returned: Result<WholeFunctionReturnValueEvidence, WholeFunctionExitContractError>,
    pub trap: Result<TrapRequirements, WholeFunctionExitContractError>,
    pub process_exit: Result<ProcessExitRequirements, WholeFunctionExitContractError>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExitSourceRequirements {
    pub id: SelectedInstructionId,
    pub non_return: Result<NonReturnRequirements, WholeFunctionExitContractError>,
    pub special: Option<std::sync::Arc<ExitSpecialSourceRequirements>>, // Indirected so ordinary non-terminating instructions stay compact.
}
impl ExitSourceRequirements {
    pub fn comparison_branch(&self) -> Option<MachineAlternativeFamily> {
        self.special
            .as_deref()
            .and_then(|special| special.comparison_branch)
    }

    pub fn call(&self) -> Option<selected_instructions::SelectedCallTarget> {
        self.special.as_deref().and_then(|special| special.call)
    }

    pub fn foreign(&self) -> Option<register_model::RegisterConstraintKey> {
        self.special.as_deref().and_then(|special| special.foreign)
    }

    pub fn returned(
        &self,
    ) -> Result<&WholeFunctionReturnValueEvidence, WholeFunctionExitContractError> {
        match self.special.as_deref() {
            Some(special) => special.returned.as_ref().map_err(Clone::clone),
            None => Err(WholeFunctionExitContractError::NonReturnControlEffect(
                self.id,
            )),
        }
    }

    pub fn trap(&self) -> Result<&TrapRequirements, WholeFunctionExitContractError> {
        match self.special.as_deref() {
            Some(special) => special.trap.as_ref().map_err(Clone::clone),
            None => Err(WholeFunctionExitContractError::NonReturnControlEffect(
                self.id,
            )),
        }
    }

    pub fn process_exit(&self) -> Result<&ProcessExitRequirements, WholeFunctionExitContractError> {
        match self.special.as_deref() {
            Some(special) => special.process_exit.as_ref().map_err(Clone::clone),
            None => Err(WholeFunctionExitContractError::NonReturnControlEffect(
                self.id,
            )),
        }
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TrapRequirements {
    pub control: MachineEncodedControlEffect,
    pub trap: MachineEncodedTrapBehavior,
    pub counter_units: register_model::RegisterUnitList,
    pub clobbers: register_model::RegisterUnitList,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProcessExitRequirements {
    Hosted,
    Trap(TrapRequirements),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NonReturnExpectedEffects {
    SharedHandle(crate::SelectedFormDecodedFootprintHandle),
    SharedControl(std::sync::Arc<crate::EncodedControlAlternatives>),
    Inline(std::sync::Arc<MachineEncodedEffects>),
}
impl NonReturnExpectedEffects {
    pub fn encoded<'a>(
        &'a self,
        store: &'a crate::SelectedFormEncodedRowStore,
    ) -> Option<&'a MachineEncodedEffects> {
        match self {
            Self::SharedHandle(handle) => store.footprint(*handle).map(|row| &row.encoded),
            Self::SharedControl(alternatives) => Some(&alternatives.baseline.footprint.encoded),
            Self::Inline(effects) => Some(effects),
        }
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NonReturnRequirements {
    pub effects: NonReturnExpectedEffects,
    pub address: crate::SelectedFormAddressHandle,
}
