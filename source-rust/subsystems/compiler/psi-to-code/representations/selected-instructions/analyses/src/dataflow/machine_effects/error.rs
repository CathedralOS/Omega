// Stage-level error type wrapping target catalog validation failures and per-instruction `MachineEffectError`s.

use crate::MachineEffectError;
use target_aarch64::Aarch64MachineEffectCatalogValidationError;
use target_x86_64::X86_64MachineEffectCatalogValidationError;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MachineEffectStageError {
    X86_64Catalog(X86_64MachineEffectCatalogValidationError),
    Aarch64Catalog(Aarch64MachineEffectCatalogValidationError),
    UnsupportedTargetArchitecture(target::Architecture),
    Analysis(MachineEffectError),
}

failed_display!(MachineEffectStageError, "machine-effect analysis failed");
