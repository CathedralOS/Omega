// Declares the 3-byte `mfence` (`0f ae f0`) machine-effect entry for `MemoryFence`.

use register_model::RegisterConstraintKey;
use selected_instructions::MachineEffectDeclaration;

pub fn declaration(constraint: RegisterConstraintKey) -> MachineEffectDeclaration {
    MachineEffectDeclaration::memory_fence(constraint, 3)
}
