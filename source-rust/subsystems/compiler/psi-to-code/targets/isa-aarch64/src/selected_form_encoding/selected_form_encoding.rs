// Entry point and public facade for AArch64 selected-form encoding and
// byte-exact validation.
//
// We encode every selected instruction form across eight domain submodules
// (`core_encoding`, `control`, `calls`, `operations`, `float_forms`,
// `packed_neon`, `hosted`, `cpu_features`). Each encoder produces both the
// little-endian instruction words and the matching `Aarch64SelectedFormFootprint`
// (register reads/writes, NZCV flag behavior, and `MachineEncodedEffects`).
// Validation re-encodes the canonical form and checks exact byte equality,
// failing closed on any mutated bit or non-canonical operand.
//
// Provenance: golden-word and single-bit-flip validation tests live in sibling
// `tests.rs`.

mod calls;
mod control;
mod core_encoding;
pub(crate) mod cpu_features;
mod float_forms;
mod hosted;
mod operations;
mod packed_neon;

pub(crate) use calls::system_call;
use calls::{normalized_foreign_call, scalar_call, table_call};
use control::{branch_forms, jump};
pub(crate) use core_encoding::movn_materialization;
use core_encoding::{enc, encoding_types, plan_words, selected_forms};
use float_forms::{
    float_bits, float_result_policy, floating_control, ieee_float_arithmetic, scalar_float_reg,
};
pub(crate) use hosted::{hosted_exit_process, hosted_write_byte};
pub use operations::fixed_length::{Aarch64ByteLoopResult, specialize_aarch64_vector_byte_loop};
use operations::{atomic, byte_sequences, memory, register_access, trapping_forms};

pub use branch_forms::{
    AARCH64_CONDITIONAL_BRANCH_BYTE_REACH, Aarch64ConditionalBranchForm,
    encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form,
    encode_aarch64_selected_branch_if_zero_form, encode_aarch64_selected_conditional_branch_form,
    validate_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form,
    validate_aarch64_selected_branch_if_zero_form,
    validate_aarch64_selected_conditional_branch_form,
};
pub(crate) use encoding_types::Aarch64SelectedFormFootprint;
pub use encoding_types::{Aarch64SelectedFormEncodingError, ValidatedAarch64SelectedFormEncoding};
pub use floating_control::encode_aarch64_selected_floating_control_form;
pub use hosted_write_byte::{
    encode_aarch64_selected_hosted_write_byte_form,
    validate_aarch64_selected_hosted_write_byte_form,
};
pub use jump::{encode_aarch64_selected_jump_form, validate_aarch64_selected_jump_form};
pub use memory::{
    encode_aarch64_selected_frame_form, encode_aarch64_selected_memory_form,
    validate_aarch64_selected_frame_form, validate_aarch64_selected_memory_form,
};
pub use normalized_foreign_call::{
    Aarch64CallbackAddressMaterialization, Aarch64CallbackMaterializationDestination,
    Aarch64NormalizedForeignCallFixup, Aarch64NormalizedForeignCallFixupKind,
    Aarch64NormalizedForeignCallFixupState, Aarch64NormalizedForeignCallTemplateError,
    encode_aarch64_selected_normalized_foreign_call_template,
    validate_aarch64_selected_normalized_foreign_call_template,
};
pub use scalar_call::{
    Aarch64ScalarCallFixup, Aarch64ScalarCallFixupKind, Aarch64ScalarCallFixupState,
    Aarch64ScalarCallTemplateError, encode_aarch64_selected_dynamic_call_template,
    encode_aarch64_selected_scalar_call_template, validate_aarch64_selected_scalar_call_template,
};
pub use selected_forms::{
    AARCH64_BYTE_LITERAL_ADDRESS_PAGE_FIELD_OFFSET,
    AARCH64_BYTE_LITERAL_ADDRESS_PAGE_OFFSET_FIELD_OFFSET, encode_aarch64_selected_form,
    validate_aarch64_selected_form_encoding,
};
pub use table_call::{
    encode_aarch64_selected_table_call_form, validate_aarch64_selected_table_call_form,
};

fn nzcv_effects_encoding(
    physical: &register_model::ValidatedPhysicalRegisterModel,
    operands: &[register_model::RegisterViewId],
    bytes: Vec<u8>,
    read_count: usize,
    memory: selected_instructions::MachineEncodedMemoryEffect,
) -> Result<ValidatedAarch64SelectedFormEncoding, Aarch64SelectedFormEncodingError> {
    let nzcv = physical
        .model()
        .view_named("nzcv")
        .ok_or(Aarch64SelectedFormEncodingError::EncodedFormMismatch)?
        .units
        .clone();
    Ok(ValidatedAarch64SelectedFormEncoding {
        bytes,
        footprint: Aarch64SelectedFormFootprint {
            register_reads: operands[..read_count].to_vec(),
            register_writes: operands[read_count..].to_vec(),
            writes_nzcv: true,
            encoded: selected_instructions::MachineEncodedEffects {
                external_operand_reads: (0..read_count as u16).collect(),
                external_operand_writes: (read_count as u16..operands.len() as u16).collect(),
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: nzcv,
                memory,
                stack: selected_instructions::MachineEncodedStackEffect::UnchangedV1,
                trap: selected_instructions::MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                control: selected_instructions::MachineEncodedControlEffect::FallThroughV1,
            },
        },
    })
}

#[cfg(test)]
mod tests;
