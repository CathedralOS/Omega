// Effect declaration for an explicit AArch64 crash trap (one 4-byte BRK word).

use register_model::RegisterInstructionConstraint;
use selected_instructions::MachineEffectDeclaration;

pub fn declaration(constraint: &RegisterInstructionConstraint) -> MachineEffectDeclaration {
    MachineEffectDeclaration::crash(constraint, 4)
}
