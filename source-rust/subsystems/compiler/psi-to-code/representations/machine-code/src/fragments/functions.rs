// Function, block, and instruction span records for unplaced machine fragments.

use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFragment {
    pub machine: MachineId,
    pub attachment: Option<semantic_vocabulary::StructuralTypeId>,
    pub provenance: TerminalPsiProvenance,
    pub byte_count: u64,
    pub bytes: Vec<u8>,
    pub blocks: Vec<FunctionFragmentBlockSpan>,
}

impl FunctionFragment {
    pub fn instructions(&self) -> impl Iterator<Item = &FunctionFragmentInstructionSpan> + '_ {
        self.blocks.iter().flat_map(|block| &block.instructions)
    }

    pub fn instruction_span(
        &self,
        instruction: SelectedInstructionId,
    ) -> Option<&FunctionFragmentInstructionSpan> {
        // Fast path for single-block functions where instruction IDs are dense 0-based indices.
        if self.blocks.len() == 1
            && let Some(span) = self.blocks[0].instructions.get(instruction.0 as usize)
            && span.instruction == instruction
        {
            return Some(span);
        }
        self.instructions()
            .find(|span| span.instruction == instruction)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFragmentBlockSpan {
    pub block: SelectedBlockId,
    pub offset: u64,
    pub byte_count: u64,
    pub instructions: Vec<FunctionFragmentInstructionSpan>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionFragmentInstructionSpan {
    pub instruction: SelectedInstructionId,
    pub alternative: MachineAlternativeKey,
    pub offset: u64,
    pub bytes: crate::InstructionBytes,
    pub branch: Option<std::sync::Arc<super::FunctionFragmentBranchEvidence>>,
    pub internal_machine_fixup: Option<std::sync::Arc<FunctionFragmentInternalMachineFixup>>,
    pub normalized_foreign_call_fixup:
        Option<std::sync::Arc<FunctionFragmentNormalizedForeignCallFixup>>,
    pub image_address_fixup: Option<std::sync::Arc<crate::FunctionFragmentImageAddressFixup>>,
    pub provenance: SelectedInstructionProvenance,
    pub control: FunctionFragmentControlProvenance,
}

impl FunctionFragmentInstructionSpan {
    pub fn internal_machine_fixup(&self) -> Option<FunctionFragmentInternalMachineFixup> {
        self.internal_machine_fixup.as_deref().copied()
    }

    pub fn normalized_foreign_call_fixup(
        &self,
    ) -> Option<&FunctionFragmentNormalizedForeignCallFixup> {
        self.normalized_foreign_call_fixup.as_deref()
    }

    pub fn image_address_fixup(&self) -> Option<crate::FunctionFragmentImageAddressFixup> {
        self.image_address_fixup.as_deref().copied()
    }
}
