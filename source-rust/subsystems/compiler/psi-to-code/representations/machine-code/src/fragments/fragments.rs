/*
Unplaced function fragments (`FunctionFragmentEmissionPlan`, `FunctionFragment`), block/instruction
spans (`FunctionFragmentBlockSpan`, `FunctionFragmentInstructionSpan`), and function-relative
control/fixup records.

Each `FunctionFragment` holds the emitted bytes of one machine function in function-relative
coordinates before whole-text-section concatenation, along with its block/instruction spans,
resolved intra-function branch evidence (`FunctionFragmentBranchEvidence`), semantic successor
provenance (`FunctionFragmentControlProvenance`), and unresolved internal-machine, normalized-foreign,
and image-address fixups.
*/

pub mod origins;
pub mod placed_body;

use operation_evidence::provenance::WorkSettlement;
use operation_operands::values::ValueBinding;
use selected_instructions::{
    MachineAlternativeKey, SelectedBlockId, SelectedInstructionId, SelectedInstructionProvenance,
};
use semantic_vocabulary::{BlockId, BoundaryMachineId, EdgeId, MachineId, WorkScheduleIdentity};
use target::NativeTarget;
use target_vocabulary::TerminalPsiProvenance;
use terminal_psi::TerminalPsiIdentity;

use crate::layout::{
    ResolvedBranchEvidence, ResolvedConditionalBranchEvidence, ResolvedConditionalBranchPredicate,
};
use crate::{SelectedFormInternalMachineFixupKind, SelectedFormNormalizedForeignCallFixupKind};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFragmentEmissionPlan {
    pub psi: TerminalPsiIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub selected: selected_instructions::SelectedInstructionPlanHandle,
    pub target: NativeTarget,
    pub entry: MachineId,
    pub functions: Vec<FunctionFragment>,
}

impl FunctionFragmentEmissionPlan {
    pub fn function(&self, machine: MachineId) -> Option<&FunctionFragment> {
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

    pub fn blocks(&self) -> impl Iterator<Item = &FunctionFragmentBlockSpan> + '_ {
        self.functions.iter().flat_map(|function| &function.blocks)
    }

    pub fn instructions(&self) -> impl Iterator<Item = &FunctionFragmentInstructionSpan> + '_ {
        self.functions
            .iter()
            .flat_map(|function| function.instructions())
    }
}

pub mod control_flow;

pub mod fixups;

pub mod functions;

pub use control_flow::{
    FunctionFragmentBranchEvidence, FunctionFragmentConditionalBranchEvidence,
    FunctionFragmentConditionalBranchPredicate, FunctionFragmentControlProvenance,
    FunctionFragmentSuccessorProvenance,
};
pub use fixups::{
    FunctionFragmentCallbackMaterialization, FunctionFragmentCallbackMaterializationEncoding,
    FunctionFragmentInternalMachineFixup, FunctionFragmentInternalMachineFixupKind,
    FunctionFragmentInternalMachineFixupState, FunctionFragmentNormalizedForeignCallFixup,
    FunctionFragmentNormalizedForeignCallFixupKind,
    FunctionFragmentNormalizedForeignCallFixupState,
};
pub use functions::{FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentInstructionSpan};
