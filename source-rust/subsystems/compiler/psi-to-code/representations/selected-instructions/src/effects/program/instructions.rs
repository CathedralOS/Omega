// Per-function, per-block, and per-instruction pre-allocation machine-effect records.

use crate::{
    MachineAlternative, MachineBarrier, MachineCallEffect, MachineCleanupEffect,
    MachineMemoryEffect, MachineTrapBehavior, SelectedBlockId, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance,
};
use register_model::{RegisterConstraintKey, RegisterUnitList};
use semantic_vocabulary::MachineId;
use std::sync::Arc;
impl FunctionMachineEffects {
    pub fn instructions(&self) -> impl Iterator<Item = &InstructionMachineEffects> + '_ {
        self.blocks.iter().flat_map(|block| &block.instructions)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionMachineEffects {
    pub machine: MachineId,
    pub blocks: Vec<BlockMachineEffects>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockMachineEffects {
    pub block: SelectedBlockId,
    pub instructions: Vec<InstructionMachineEffects>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstructionMachineEffects {
    pub instruction: SelectedInstructionId,
    pub kind: SelectedInstructionKind,
    pub constraint: RegisterConstraintKey,
    pub unit_uses: RegisterUnitList,
    pub unit_defs: RegisterUnitList,
    pub unit_clobbers: RegisterUnitList,
    pub memory: MachineMemoryEffect,
    pub trap: MachineTrapBehavior,
    pub barrier: MachineBarrier,
    pub call: MachineCallEffect,
    pub cleanup: MachineCleanupEffect,
    pub provenance: SelectedInstructionProvenance,
    pub alternatives: Arc<[Arc<MachineAlternative>]>, // Shared directly from the target `MachineEffectCatalog` declaration.
}
