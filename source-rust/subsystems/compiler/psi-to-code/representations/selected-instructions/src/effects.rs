// Target machine-effect catalog vocabulary (`catalog`), compact encoded memory
// effects (`memory`), and per-program pre-allocation machine effects (`program`).
//
// We separate target-level machine-effect declarations (which describe what each
// `MachineSemanticKind` and its ISA encoding alternatives can read, write,
// clobber, trap, or branch to) from program-level `PreAllocationMachineEffectPlan`
// tables (which bind those declarations onto every selected instruction in a
// `SelectedInstructionPlan`).

// Target backends build and cache their own `MachineEffectCatalog` through
// `canonical_machine_effect_catalog` and validate separately supplied catalogs
// through `validate_isa_machine_effect_catalog`; this module owns the shared
// schema, canonical BLAKE3 identity encoding, and structural admission checks,
// not any target-specific ISA table.

#[path = "effects/catalog/catalog.rs"]
pub mod catalog;
mod memory;
#[path = "effects/program/program.rs"]
pub mod program;

pub use catalog::{
    ImplicitMachineState, IsaCatalogValidation, MachineAlternative,
    MachineAlternativeApplicability, MachineAlternativeFamily, MachineAlternativeKey,
    MachineBarrier, MachineCallEffect, MachineCleanupEffect, MachineEffectCatalog,
    MachineEffectCatalogIdentity, MachineEffectCatalogValidationError, MachineEffectDeclaration,
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, MachineIdentityBytes,
    MachineLatencyKnowledge, MachineMemoryEffect, MachineSemanticKind, MachineSizeKnowledge,
    MachineTrapBehavior, PreparedMachineEffectCatalog, alternative_family_tag,
    canonical_machine_effect_catalog, encode_machine_alternative_identity,
    encode_machine_alternative_key_identity, encode_machine_encoded_effects_identity,
    machine_effect_catalog_identity, saturating_family_tag, trapping_family_tag,
    validate_isa_machine_effect_catalog, validate_machine_effect_catalog,
};
pub use program::{
    BlockMachineEffects, FunctionMachineEffects, InstructionMachineEffects,
    PreAllocationMachineEffectPlan,
};
