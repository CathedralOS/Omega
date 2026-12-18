// Dispatches target architectures to their canonical ISA-owned `PreparedMachineEffectCatalog`.

use std::sync::Arc;

use register_model::PreparedRegisterConstraintCatalog;
use selected_instructions::{PreparedMachineEffectCatalog, canonical_machine_effect_catalog};
use target::NativeTarget;
use target_aarch64::aarch64_machine_effect_catalog;
use target_x86_64::x86_64_machine_effect_catalog;

use super::MachineEffectStageError;

pub(super) fn prepared_catalog(
    target: NativeTarget,
    constraints: &PreparedRegisterConstraintCatalog,
) -> Result<Arc<PreparedMachineEffectCatalog>, MachineEffectStageError> {
    // The ISA owner establishes its own output. Foreign-catalog validation is
    // a separate boundary, not a second construction during ordinary compilation.
    match target.architecture {
        target::Architecture::X86_64 => {
            canonical_machine_effect_catalog(target, constraints, x86_64_machine_effect_catalog)
                .map_err(MachineEffectStageError::X86_64Catalog)
        }
        target::Architecture::Aarch64 => {
            canonical_machine_effect_catalog(target, constraints, aarch64_machine_effect_catalog)
                .map_err(MachineEffectStageError::Aarch64Catalog)
        }
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => Err(
            MachineEffectStageError::UnsupportedTargetArchitecture(target.architecture),
        ),
    }
}
