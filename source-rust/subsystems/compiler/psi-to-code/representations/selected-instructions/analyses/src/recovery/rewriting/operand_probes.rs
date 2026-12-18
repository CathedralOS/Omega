// Effect-catalog and operand-history probes for selected-instruction rewriting passes.

use register_model::RegisterOperandAccess;
use selected_instructions::{
    MachineBarrier, MachineCallEffect, MachineCleanupEffect, MachineEffectDeclaration,
    MachineMemoryEffect, MachineSemanticKind, MachineTrapBehavior, PreparedMachineEffectCatalog,
    SelectedInstruction, VirtualRegisterId,
};

// We require a unique `(semantic, constraint)` match and fail closed on ambiguity rather than
// picking an arbitrary first declaration from the catalog.
pub fn effect_declaration(
    catalog: &PreparedMachineEffectCatalog,
    semantic: MachineSemanticKind,
    constraint: register_model::RegisterConstraintKey,
) -> Option<&MachineEffectDeclaration> {
    let mut matches = catalog.catalog().declarations.iter().filter(|declaration| {
        declaration.semantic == semantic && declaration.constraint == constraint
    });
    let declaration = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(declaration)
}

// Scans backwards from `position`, treating any non-`Use` access (`Def` or `UseDef`) as a
// write so callers see the most recent defining instruction for `register`.
pub fn last_definition_before(
    instructions: &[SelectedInstruction],
    position: usize,
    register: VirtualRegisterId,
) -> Option<usize> {
    instructions[..position].iter().rposition(|instruction| {
        instruction.operands.iter().any(|operand| {
            operand.access != RegisterOperandAccess::Use && operand.virtual_register == register
        })
    })
}

// Rewrites may only move or drop an instruction when all five effect axes are clean.
pub fn isolated_declaration(declaration: &MachineEffectDeclaration) -> bool {
    declaration.memory == MachineMemoryEffect::NoneV1
        && declaration.trap == MachineTrapBehavior::NeverV1
        && declaration.barrier == MachineBarrier::None
        && declaration.call == MachineCallEffect::NoneV1
        && declaration.cleanup == MachineCleanupEffect::NoneV1
}
