// Effect declaration for a single-word (4-byte) AArch64 catalog memory fence.

use register_model::RegisterConstraintKey;
use selected_instructions::MachineEffectDeclaration;

pub fn declaration(constraint: RegisterConstraintKey) -> MachineEffectDeclaration {
    MachineEffectDeclaration::memory_fence(constraint, 4)
}
