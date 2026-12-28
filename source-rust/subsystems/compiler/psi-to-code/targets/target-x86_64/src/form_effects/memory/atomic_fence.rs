// Declares the machine effect and exact 3-byte size (`mfence`, `0F AE F0`) for
// an x86-64 atomic memory fence.

use register_model::RegisterConstraintKey;
use selected_instructions::MachineEffectDeclaration;

pub fn declaration(constraint: RegisterConstraintKey) -> MachineEffectDeclaration {
    MachineEffectDeclaration::atomic_fence(constraint, 3)
}
