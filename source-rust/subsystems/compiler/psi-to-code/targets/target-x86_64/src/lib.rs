#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Target description and verification facts for x86-64 code generation.
//
// We expose the physical register model, System V AMD64 and Microsoft x64 ABI
// frame/callback/import-thunk geometry, selected-form register constraints, the
// machine-effect catalog (`x86_64_machine_effect_catalog`), and raw byte
// decoders (`instruction_bytes`, `inspection`, `generated_entry`) used to
// validate emitted instruction streams against their declared effects.

// Scope boundary: this crate describes x86-64 architectural contracts and
// verifies emitted bytes against them; instruction encoding lives in
// `isa-x86_64`, and register allocation/lowering live in the pipeline crates.

mod constraint_keys;
pub mod data_oblivious;
pub use data_oblivious::{
    X86DoitFlagsEffect, X86DoitViolation, check_x86_64_doit_instruction,
    verify_x86_64_doit_function, verify_x86_64_doit_function_with_evidence,
};
#[path = "abi/frame_protocol.rs"]
pub mod frame_protocol;
#[path = "abi/import_thunk.rs"]
pub mod import_thunk;
#[path = "abi/preservation_storage.rs"]
mod preservation_storage;
#[path = "register_model/register_model.rs"]
pub mod register_model;
pub use constraint_keys::*;
pub use frame_protocol::{
    X86_64FrameProtocolError, X86_64FrameProtocolPlan, X86_64FrameSlot, X86_64StackProbe,
    plan_system_v_amd64_frame_protocol,
};
pub use preservation_storage::*;
pub use register_model::*;
pub mod hosted_kernel;
pub use hosted_kernel::hosted_syscall_target;
#[path = "abi/callback_geometry.rs"]
pub mod callback_geometry;
pub mod inspection;
pub mod instruction_bytes;
mod model_specific_state;
pub mod write_line;
pub use model_specific_state::x86_64_model_specific_register_state;
// `cli; hlt; jmp $-1` — disables interrupts and halts in a tight loop.
pub const PRIVILEGED_STOP_BYTES: [u8; 4] = [0xfa, 0xf4, 0xeb, 0xfd];
mod generated_entry;
pub use generated_entry::decode_x86_64_generated_entry;
// 5-byte `call rel32` template with a zeroed displacement awaiting relocation.
pub const ORDINARY_DIRECT_CALL_BYTES: [u8; 5] = [0xe8, 0, 0, 0, 0];
pub mod float_sizes;
pub mod form_effects;
#[path = "machine_effects/machine_effects.rs"]
pub mod machine_effects;
pub fn encoder_resolved(
    minimum_bytes: u16,
    maximum_bytes: Option<u16>,
) -> selected_instructions::MachineSizeKnowledge {
    selected_instructions::MachineSizeKnowledge::EncoderResolved {
        minimum_bytes,
        maximum_bytes,
    }
}
pub use machine_effects::{
    X86_64MachineEffectCatalogValidationError, validate_x86_64_machine_effect_catalog,
    x86_64_machine_effect_catalog, x86_64_normalized_foreign_call_declaration,
};
