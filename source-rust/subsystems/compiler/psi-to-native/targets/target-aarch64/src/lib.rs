//! Register identities, ABI constraints and physical frame plans for aarch64.

mod constraint_keys;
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
pub const ORDINARY_RETURN_BYTES: [u8; 4] = 0xd65f_03c0_u32.to_le_bytes();
mod generated_entry;
pub use generated_entry::decode_aarch64_generated_entry;
pub const ORDINARY_DIRECT_CALL_BYTES: [u8; 4] = 0x9400_0000_u32.to_le_bytes();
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
