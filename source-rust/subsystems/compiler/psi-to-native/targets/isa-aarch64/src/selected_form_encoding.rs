/*
We encode and validate all AArch64 selected instruction forms
(`encode_aarch64_selected_form`, `validate_aarch64_selected_form_encoding`),
conditional and unconditional branches, fused compare-and-branch forms, memory
and frame forms, scalar/dynamic/table/system/normalized-foreign call templates,
atomic operations, IEEE floating-point arithmetic, and hosted I/O leaves using
declarative AArch64 word constructors and canonical byte validation.
*/

mod enc;

mod encoding_types;

pub(crate) mod movn_materialization;

mod plan_words;

mod byte_sequences;

mod packed_neon;

mod float_bits;

pub(crate) mod atomic;

pub(crate) mod float_result_policy;

pub(crate) mod ieee_float_arithmetic;

pub(crate) mod trapping_forms;

pub(crate) mod register_access;

mod selected_forms;

mod branch_forms;

mod jump;

pub(crate) mod floating_control;

mod memory;

pub(crate) mod hosted_exit_process;

pub(crate) mod hosted_read_byte;

pub(crate) mod hosted_write_byte;

pub(crate) mod system_call;

pub(crate) mod table_call;

mod normalized_foreign_call;

mod scalar_call;

pub use branch_forms::{
    AARCH64_CONDITIONAL_BRANCH_BYTE_REACH, Aarch64ConditionalBranchForm,
    encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form,
    encode_aarch64_selected_conditional_branch_form,
    validate_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form,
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
    bytes: &[u8],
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
        bytes: bytes.to_vec(),
        footprint: Aarch64SelectedFormFootprint {
            register_reads: operands[..read_count].to_vec(),
            register_writes: operands[read_count..].to_vec(),
            writes_nzcv: true,
            encoded: selected_instructions::MachineEncodedEffects {
                external_operand_reads: (0..read_count as u16).collect(),
                external_operand_writes: (read_count as u16..operands.len() as u16).collect(),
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
