// Effect declaration for a single-word (4-byte) AArch64 atomic memory barrier.

use register_model::RegisterConstraintKey;
use selected_instructions::MachineEffectDeclaration;

pub fn declaration(constraint: RegisterConstraintKey) -> MachineEffectDeclaration {
    MachineEffectDeclaration::atomic_fence(constraint, 4)
}
