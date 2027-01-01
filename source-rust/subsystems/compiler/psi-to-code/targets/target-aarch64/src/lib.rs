//! Register identities, ABI constraints and physical frame plans for aarch64.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We assemble the target-specific AArch64 contracts consumed by `psi-to-code`:
// the physical register model and constraint catalog (`register_model`,
// `constraint_keys`), AAPCS64/Darwin/Windows frame and callback geometry
// (`frame_protocol`, `preservation_storage`, `callback_geometry`, `import_thunk`),
// per-form and catalog-wide machine-effect declarations (`form_effects`,
// `machine_effects`, `saturating_forms`, `float_sizes`), and byte-level decoders
// that verify emitted words against those contracts (`generated_entry`,
// `inspection`, `memory_inspection`).

// This crate owns AArch64 target contracts, size bounds, and readback validators
// only; instruction encoding and emission live in `isa-aarch64`.

mod constraint_keys;
pub mod data_oblivious;
pub use data_oblivious::{
    Aarch64DitFlagsEffect, Aarch64DitViolation, check_aarch64_dit_instruction,
    verify_aarch64_dit_function,
};
#[path = "abi/frame_protocol.rs"]
pub mod frame_protocol;
#[path = "abi/import_thunk.rs"]
pub mod import_thunk;
#[path = "abi/preservation_storage.rs"]
mod preservation_storage;
pub mod register_model;
pub use constraint_keys::*;
pub use frame_protocol::{
    Aarch64FrameProtocolError, Aarch64FrameProtocolPlan, Aarch64FrameSlot, Aarch64StackProbe,
    plan_aapcs64_frame_protocol,
};
pub use preservation_storage::*;
pub use register_model::*;
#[path = "abi/callback_geometry.rs"]
pub mod callback_geometry;
pub mod inspection;
pub mod write_line;
pub const ORDINARY_RETURN_BYTES: [u8; 4] = 0xd65f_03c0_u32.to_le_bytes(); // `ret` (branch to x30)
mod generated_entry;
pub use generated_entry::decode_aarch64_generated_entry;
pub const ORDINARY_DIRECT_CALL_BYTES: [u8; 4] = 0x9400_0000_u32.to_le_bytes(); // `bl #0` (placeholder for relocation)
pub mod float_sizes;
pub mod form_effects;
#[path = "machine_effects/machine_effects.rs"]
pub mod machine_effects;
pub mod saturating_forms;
pub use machine_effects::{
    Aarch64MachineEffectCatalogValidationError, aarch64_machine_effect_catalog,
    aarch64_normalized_foreign_call_declaration, validate_aarch64_machine_effect_catalog,
};
pub mod memory_inspection;
