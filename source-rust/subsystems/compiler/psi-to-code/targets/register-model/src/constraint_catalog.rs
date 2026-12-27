// Instruction operand constraint catalogs (`RegisterConstraintCatalog`), the named
// target key roster (`TargetRegisterEnvironmentConstraintKeys`), and their structural validator.

use crate::identities;
use crate::identities::{PhysicalRegisterModelIdentity, RegisterConstraintCatalogIdentity};
use crate::{
    PhysicalRegisterModel, RegisterClassId, RegisterUnitId, RegisterUnitList, RegisterViewId,
    ValidatedPhysicalRegisterModel,
};
use target::Architecture;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegisterConstraintId(pub u16);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RegisterConstraintFamily {
    Call,
    Return,
    SystemCall,
    InlineAssembly,
    Instruction,
}

impl RegisterConstraintFamily {
    pub const fn tag(self) -> u8 {
        match self {
            Self::Call => 0,
            Self::Return => 1,
            Self::SystemCall => 2,
            Self::InlineAssembly => 3,
            Self::Instruction => 4,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RegisterConstraintKey {
    pub family: RegisterConstraintFamily,
    pub variant: u32,
}

impl RegisterConstraintKey {
    const fn of(family: RegisterConstraintFamily, variant: u32) -> Self {
        Self { family, variant }
    }

    pub const fn instruction(variant: u32) -> Self {
        Self::of(RegisterConstraintFamily::Instruction, variant)
    }

    pub const fn call(variant: u32) -> Self {
        Self::of(RegisterConstraintFamily::Call, variant)
    }

    pub const fn ret(variant: u32) -> Self {
        Self::of(RegisterConstraintFamily::Return, variant)
    }

    pub const fn system_call(variant: u32) -> Self {
        Self::of(RegisterConstraintFamily::SystemCall, variant)
    }

    pub const fn inline_assembly(variant: u32) -> Self {
        Self::of(RegisterConstraintFamily::InlineAssembly, variant)
    }
}

pub fn encode_constraint_key(bytes: &mut Vec<u8>, key: RegisterConstraintKey) {
    bytes.push(key.family.tag());
    crate::codec_bytes::push_encoded(bytes, key.variant.to_le_bytes());
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetRegisterEnvironmentConstraintKeys {
    pub access_read: Option<RegisterConstraintKey>,
    pub access_write: Option<RegisterConstraintKey>,
    pub port_write: Option<RegisterConstraintKey>,
    pub system_register_read: Option<RegisterConstraintKey>,
    pub system_register_write: Option<RegisterConstraintKey>,
    pub global_descriptor_table: Option<RegisterConstraintKey>,
    pub fx_state_save: Option<RegisterConstraintKey>,
    pub fx_state_restore: Option<RegisterConstraintKey>,
    pub privilege_interrupt_return: Option<RegisterConstraintKey>,
    pub privilege_interrupt_return_full_context: Option<RegisterConstraintKey>,
    pub privilege_system_return: Option<RegisterConstraintKey>,
    pub privilege_system_return_full_context: Option<RegisterConstraintKey>,
    pub task_register_activate: Option<RegisterConstraintKey>,
    pub task_register_read: Option<RegisterConstraintKey>,
    pub installed_interrupt_cpu_check: Option<RegisterConstraintKey>,
    pub installed_interrupt_task_commit: Option<RegisterConstraintKey>,
    pub installed_interrupt_table_publication: Option<RegisterConstraintKey>,
    pub code_segment_reload: Option<RegisterConstraintKey>,
    pub data_segment_reload: Option<RegisterConstraintKey>,
    pub segment_selector_read: Option<RegisterConstraintKey>,
    pub control_register_read: Option<RegisterConstraintKey>,
    pub control_register_write: Option<RegisterConstraintKey>,
    pub port_register_read: Option<RegisterConstraintKey>,
    pub port_register_write: Option<RegisterConstraintKey>,
    pub model_specific_read: Option<RegisterConstraintKey>,
    pub model_specific_write: Option<RegisterConstraintKey>,
    pub processor_halt: Option<RegisterConstraintKey>,
    pub swap_gs_base: Option<RegisterConstraintKey>,
    pub cpu_feature_probe: Option<RegisterConstraintKey>,
    pub time_stamp_counter_read: Option<RegisterConstraintKey>,
    pub software_interrupt: Option<RegisterConstraintKey>,
    pub interrupt_control: Option<RegisterConstraintKey>,
    pub prefetch_read: Option<RegisterConstraintKey>,
    pub cpu_pause: Option<RegisterConstraintKey>,
    pub memory_fence: Option<RegisterConstraintKey>,
    pub atomic_fence: Option<RegisterConstraintKey>,
    pub atomic_load: Option<RegisterConstraintKey>,
    pub atomic_store: Option<RegisterConstraintKey>,
    pub atomic_update: Option<RegisterConstraintKey>,
    pub atomic_compare_exchange: Option<RegisterConstraintKey>,
    pub atomic_compare_exchange_once: Option<RegisterConstraintKey>, // Single-attempt exchange returns observed resident and outcome tag.
    pub atomic_compare_exchange_wide: Option<RegisterConstraintKey>,
    pub atomic_bitwise_update: Option<RegisterConstraintKey>, // Bitwise RMW retry sequence with its own register contract.
    pub crash: RegisterConstraintKey,
    pub privileged_crash: Option<RegisterConstraintKey>,
    pub load64: Option<RegisterConstraintKey>,
    pub load_packed: Option<RegisterConstraintKey>,
    pub store_packed: Option<RegisterConstraintKey>,
    pub load8: Option<RegisterConstraintKey>,
    pub load16: Option<RegisterConstraintKey>,
    pub load32: Option<RegisterConstraintKey>,
    pub load8_indexed: Option<RegisterConstraintKey>,
    pub scaled_indexed_load: Option<RegisterConstraintKey>,
    pub packed_add_i16x8: Option<RegisterConstraintKey>,
    pub packed_sub_i16x8: Option<RegisterConstraintKey>,
    pub packed_shuffle_i16x8: Option<RegisterConstraintKey>,
    pub packed_shuffle_general_i16x8: Option<RegisterConstraintKey>,
    pub packed_shift_right_i16x8: Option<RegisterConstraintKey>,
    pub packed_widen_u8x8_to_i16x8: Option<RegisterConstraintKey>,
    pub packed_narrow_i16x8_to_u8x8_saturating: Option<RegisterConstraintKey>,
    pub packed_load_i16x4_zero_extend: Option<RegisterConstraintKey>,
    pub packed_widen_u8x4_to_i16x8: Option<RegisterConstraintKey>,
    pub packed_narrow_i16x8_to_u8x4_saturating: Option<RegisterConstraintKey>,
    pub packed_load_128: Option<RegisterConstraintKey>,
    pub packed_store_128: Option<RegisterConstraintKey>,
    pub packed_load_64_zero_extend: Option<RegisterConstraintKey>,
    pub packed_store_64: Option<RegisterConstraintKey>,
    pub packed_load_32_zero_extend: Option<RegisterConstraintKey>,
    pub packed_store_32: Option<RegisterConstraintKey>,
    pub packed_materialize_zero: Option<RegisterConstraintKey>,
    pub packed_from_gpr64_zero_extend: Option<RegisterConstraintKey>,
    pub packed_broadcast_gpr: Option<RegisterConstraintKey>,
    pub packed_to_gpr64: Option<RegisterConstraintKey>,
    pub packed_high_to_gpr64: Option<RegisterConstraintKey>,
    pub packed_movemask_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_movemask_u8x32_reg: Option<RegisterConstraintKey>,
    pub count_ones_u64: Option<RegisterConstraintKey>,
    pub count_ones_u32: Option<RegisterConstraintKey>,
    pub packed_movemask_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_movemask_u64x2_reg: Option<RegisterConstraintKey>,
    pub float64_to_vector128: Option<RegisterConstraintKey>,
    pub vector128_to_float64: Option<RegisterConstraintKey>,
    pub materialize_scalar_float_immediate: Option<RegisterConstraintKey>,
    pub packed_from_gpr64_pair: Option<RegisterConstraintKey>,
    pub packed_add_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_sub_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_shift_right_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_shuffle_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_widen_u8x8_to_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_widen_high_u8x16_to_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_narrow_i16x8_to_u8x8_saturating_reg: Option<RegisterConstraintKey>,
    pub packed_add_u8x16: Option<RegisterConstraintKey>,
    pub packed_min_i16x8: Option<RegisterConstraintKey>,
    pub packed_cmpgt_i16x8: Option<RegisterConstraintKey>,
    pub packed_bit_and_i16x8: Option<RegisterConstraintKey>,
    pub packed_bit_andnot_i16x8: Option<RegisterConstraintKey>,
    pub packed_abs_i16x8: Option<RegisterConstraintKey>,
    pub packed_sqrt_f32x4: Option<RegisterConstraintKey>,
    pub packed_sqrt_f64x2: Option<RegisterConstraintKey>,
    pub packed_convert_i32x4_to_f32x4: Option<RegisterConstraintKey>,
    pub packed_convert_f32x4_to_i32x4_saturating: Option<RegisterConstraintKey>,
    pub packed_shift_left_i16x8: Option<RegisterConstraintKey>,
    pub packed_shift_right_logical_i16x8: Option<RegisterConstraintKey>,
    pub packed_shift_left_u64x2: Option<RegisterConstraintKey>,
    pub packed_shift_right_logical_u64x2: Option<RegisterConstraintKey>,
    pub packed_add_u32x4: Option<RegisterConstraintKey>,
    pub packed_udot_u8x16_to_u32x4: Option<RegisterConstraintKey>,
    pub packed_bit_xor_u64x2: Option<RegisterConstraintKey>,
    pub packed_clmul_step_u64x2: Option<RegisterConstraintKey>,
    pub packed_aes_encrypt_round: Option<RegisterConstraintKey>,
    pub packed_aes_encrypt_last_round: Option<RegisterConstraintKey>,
    pub packed_aes_decrypt_round: Option<RegisterConstraintKey>,
    pub packed_aes_decrypt_last_round: Option<RegisterConstraintKey>,
    pub packed_sha256_message1: Option<RegisterConstraintKey>,
    pub packed_sha256_message2: Option<RegisterConstraintKey>,
    pub packed_sha256_rounds2: Option<RegisterConstraintKey>,
    pub packed_add_f32x4: Option<RegisterConstraintKey>,
    pub packed_add_f32x16: Option<RegisterConstraintKey>,
    pub packed_sub_f32x4: Option<RegisterConstraintKey>,
    pub packed_mul_f32x4: Option<RegisterConstraintKey>,
    pub packed_mul_f32x16: Option<RegisterConstraintKey>,
    pub packed_fma_f32x4: Option<RegisterConstraintKey>,
    pub packed_usdot_add_u8_i8x64_to_i32x16: Option<RegisterConstraintKey>,
    pub packed_fma_f32x16: Option<RegisterConstraintKey>,
    pub packed_abs_diff_i16x8: Option<RegisterConstraintKey>,
    pub packed_mul_i16x8: Option<RegisterConstraintKey>,
    pub packed_tbl_u8x16: Option<RegisterConstraintKey>,
    pub packed_align_right_bytes_u8x16: Option<RegisterConstraintKey>,
    pub packed_shuffle_u32x4: Option<RegisterConstraintKey>,
    pub packed_bit_or_u8x16: Option<RegisterConstraintKey>,
    pub packed_mul_i32x4: Option<RegisterConstraintKey>,
    pub packed_shift_right_i32x4: Option<RegisterConstraintKey>,
    pub packed_widen_i16x4_to_i32x4: Option<RegisterConstraintKey>,
    pub packed_narrow_i32x4_to_i16x4_saturating: Option<RegisterConstraintKey>,
    pub packed_sub_i32x4: Option<RegisterConstraintKey>,
    pub packed_pack_i32x4_pair_to_i16x8_saturating: Option<RegisterConstraintKey>,
    pub packed_deinterleave3_u8x16: Option<RegisterConstraintKey>,
    pub packed_interleave3_u8x16: Option<RegisterConstraintKey>,
    pub packed_concat_u8x8: Option<RegisterConstraintKey>,
    pub packed_deinterleave4_u8x16: Option<RegisterConstraintKey>,
    pub packed_narrow_pair_i16x8_to_u8x16_saturating: Option<RegisterConstraintKey>,
    pub packed_interleave4_u8x16: Option<RegisterConstraintKey>,
    pub packed_interleave4_u8x8: Option<RegisterConstraintKey>,
    pub packed_widen_dup_u8x4_to_i16x8: Option<RegisterConstraintKey>,
    pub packed_rounding_shift_right_i32x4: Option<RegisterConstraintKey>,
    pub packed_widen_low_i16x8_to_i32x4: Option<RegisterConstraintKey>,
    pub packed_widen_high_i16x8_to_i32x4: Option<RegisterConstraintKey>,
    pub packed_cmpeq_u8x16: Option<RegisterConstraintKey>,
    pub packed_cmpgt_i8x16: Option<RegisterConstraintKey>,
    pub packed_bit_and_u8x16: Option<RegisterConstraintKey>,
    pub packed_movemask_u8x16: Option<RegisterConstraintKey>,
    pub packed_movemask_u32x4: Option<RegisterConstraintKey>,
    pub packed_movemask_u64x2: Option<RegisterConstraintKey>,
    pub packed_shift_left_u32x4: Option<RegisterConstraintKey>,
    pub packed_shift_right_logical_u32x4: Option<RegisterConstraintKey>,
    pub packed_bit_and_u32x4: Option<RegisterConstraintKey>,
    pub packed_bit_andnot_u32x4: Option<RegisterConstraintKey>,
    pub packed_bit_xor_u32x4: Option<RegisterConstraintKey>,
    pub packed_bit_or_u32x4: Option<RegisterConstraintKey>,
    pub packed_sub_u8x16: Option<RegisterConstraintKey>,
    pub packed_min_u8x16: Option<RegisterConstraintKey>,
    pub packed_max_u8x16: Option<RegisterConstraintKey>,
    pub packed_cmpeq_u32x4: Option<RegisterConstraintKey>,
    pub packed_cmpgt_i32x4: Option<RegisterConstraintKey>,
    pub packed_div_f32x4: Option<RegisterConstraintKey>,
    pub packed_add_f64x2: Option<RegisterConstraintKey>,
    pub packed_sub_f64x2: Option<RegisterConstraintKey>,
    pub packed_mul_f64x2: Option<RegisterConstraintKey>,
    pub packed_div_f64x2: Option<RegisterConstraintKey>,
    pub packed_min_f32x4: Option<RegisterConstraintKey>,
    pub packed_max_f32x4: Option<RegisterConstraintKey>,
    pub packed_min_f64x2: Option<RegisterConstraintKey>,
    pub packed_max_f64x2: Option<RegisterConstraintKey>,
    pub packed_neg_f32x4: Option<RegisterConstraintKey>,
    pub packed_bit_select_f32x4: Option<RegisterConstraintKey>,
    pub packed_cmpeq_f32x4: Option<RegisterConstraintKey>,
    pub packed_cmplt_f32x4: Option<RegisterConstraintKey>,
    pub packed_cmple_f32x4: Option<RegisterConstraintKey>,
    pub packed_cmpeq_f64x2: Option<RegisterConstraintKey>,
    pub packed_cmplt_f64x2: Option<RegisterConstraintKey>,
    pub packed_cmple_f64x2: Option<RegisterConstraintKey>,
    pub packed_fma_f64x2: Option<RegisterConstraintKey>,
    pub packed_table_lookup_2_u8x16: Option<RegisterConstraintKey>,
    pub packed_abs_i8x16: Option<RegisterConstraintKey>,
    pub packed_abs_i32x4: Option<RegisterConstraintKey>,
    pub packed_shift_left_bytes_u8x16: Option<RegisterConstraintKey>,
    pub packed_shift_right_bytes_u8x16: Option<RegisterConstraintKey>,
    pub packed_mul_high_i16x8: Option<RegisterConstraintKey>,
    pub packed_mul_high_round_scale_i16x8: Option<RegisterConstraintKey>,
    pub packed_add_u64x2: Option<RegisterConstraintKey>,
    pub packed_sub_u64x2: Option<RegisterConstraintKey>,
    pub packed_max_i16x8: Option<RegisterConstraintKey>,
    pub packed_cmpeq_i16x8: Option<RegisterConstraintKey>,
    pub packed_saturating_add_u8x16: Option<RegisterConstraintKey>,
    pub packed_saturating_sub_u8x16: Option<RegisterConstraintKey>,
    pub packed_saturating_add_i8x16: Option<RegisterConstraintKey>,
    pub packed_saturating_sub_i8x16: Option<RegisterConstraintKey>,
    pub packed_saturating_add_i16x8: Option<RegisterConstraintKey>,
    pub packed_saturating_sub_i16x8: Option<RegisterConstraintKey>,
    pub packed_saturating_add_u16x8: Option<RegisterConstraintKey>,
    pub packed_saturating_sub_u16x8: Option<RegisterConstraintKey>,
    pub packed_min_i8x16: Option<RegisterConstraintKey>,
    pub packed_max_i8x16: Option<RegisterConstraintKey>,
    pub packed_min_u16x8: Option<RegisterConstraintKey>,
    pub packed_max_u16x8: Option<RegisterConstraintKey>,
    pub packed_min_i32x4: Option<RegisterConstraintKey>,
    pub packed_max_i32x4: Option<RegisterConstraintKey>,
    pub packed_min_u32x4: Option<RegisterConstraintKey>,
    pub packed_max_u32x4: Option<RegisterConstraintKey>,
    pub packed_avg_u8x16: Option<RegisterConstraintKey>,
    pub packed_avg_u16x8: Option<RegisterConstraintKey>,
    pub packed_mul_high_u16x8: Option<RegisterConstraintKey>,
    pub packed_mul_add_words_to_i32x4: Option<RegisterConstraintKey>,
    pub packed_cmpeq_u64x2: Option<RegisterConstraintKey>,
    pub packed_cmpgt_i64x2: Option<RegisterConstraintKey>,
    pub packed_add_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_min_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_cmpgt_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_bit_and_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_bit_andnot_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_abs_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_sqrt_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_sqrt_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_convert_i32x4_to_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_convert_f16x4_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_convert_f32x4_to_i32x4_saturating_reg: Option<RegisterConstraintKey>,
    pub packed_shift_left_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_shift_right_logical_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_shift_left_u64x2_reg: Option<RegisterConstraintKey>,
    pub packed_shift_right_logical_u64x2_reg: Option<RegisterConstraintKey>,
    pub packed_add_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_udot_u8x16_to_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_bit_xor_u64x2_reg: Option<RegisterConstraintKey>,
    pub packed_clmul_step_u64x2_reg: Option<RegisterConstraintKey>,
    pub packed_clmul_xor_u64x2_reg: Option<RegisterConstraintKey>,
    pub packed_add_f32x4_reg: Option<RegisterConstraintKey>,
    pub scalar_float_binary_reg: Option<RegisterConstraintKey>,
    pub scalar_float_unary_reg: Option<RegisterConstraintKey>,
    pub scalar_float_compare_reg: Option<RegisterConstraintKey>,
    pub scalar_float_compare_flags: Option<RegisterConstraintKey>,
    pub select_i64: Option<RegisterConstraintKey>,
    pub conditional_compare_i64: Option<RegisterConstraintKey>,
    pub conditional_compare_i64_immediate: Option<RegisterConstraintKey>,
    pub branch_if_zero: Option<RegisterConstraintKey>,
    pub load8_frame: Option<RegisterConstraintKey>,
    pub load16_frame: Option<RegisterConstraintKey>,
    pub load32_frame: Option<RegisterConstraintKey>,
    pub load64_frame: Option<RegisterConstraintKey>,
    pub store8_frame: Option<RegisterConstraintKey>,
    pub store16_frame: Option<RegisterConstraintKey>,
    pub store32_frame: Option<RegisterConstraintKey>,
    pub packed_load_256_frame: Option<RegisterConstraintKey>,
    pub packed_load_512_frame: Option<RegisterConstraintKey>,
    pub packed_load_128_frame: Option<RegisterConstraintKey>,
    pub packed_store_256_frame: Option<RegisterConstraintKey>,
    pub packed_store_512_frame: Option<RegisterConstraintKey>,
    pub packed_store_128_frame: Option<RegisterConstraintKey>,
    pub packed_load_128_frame_pair: Option<RegisterConstraintKey>,
    pub packed_store_128_frame_pair: Option<RegisterConstraintKey>,
    pub packed_dot_add_u8x16_to_u32x4: Option<RegisterConstraintKey>,
    pub packed_dot_add_u8x16_to_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_usdot_add_u8_i8x16_to_i32x4: Option<RegisterConstraintKey>,
    pub packed_usdot_add_u8_i8x16_to_i32x4_reg: Option<RegisterConstraintKey>,
    pub load_float64_frame: Option<RegisterConstraintKey>,
    pub store_float64_frame: Option<RegisterConstraintKey>,
    pub packed_load32_indexed: Option<RegisterConstraintKey>,
    pub packed_load64_zero_extend_indexed: Option<RegisterConstraintKey>,
    pub packed_store32_indexed: Option<RegisterConstraintKey>,
    pub packed_store64_indexed: Option<RegisterConstraintKey>,
    pub load64_pair: Option<RegisterConstraintKey>,
    pub store64_pair: Option<RegisterConstraintKey>,
    pub packed_load128_pair: Option<RegisterConstraintKey>,
    pub packed_store128_pair: Option<RegisterConstraintKey>,
    pub packed_store_128_streaming: Option<RegisterConstraintKey>,
    pub multiply_i64_immediate: Option<RegisterConstraintKey>,
    pub multiply_add_i64: Option<RegisterConstraintKey>,
    pub vzeroupper: Option<RegisterConstraintKey>,
    pub packed_load_512: Option<RegisterConstraintKey>,
    pub packed_load_256: Option<RegisterConstraintKey>,
    pub packed_store_512: Option<RegisterConstraintKey>,
    pub packed_store_256: Option<RegisterConstraintKey>,
    pub packed_load_256_indexed: Option<RegisterConstraintKey>,
    pub packed_store_256_indexed: Option<RegisterConstraintKey>,
    pub packed_materialize_zero_256: Option<RegisterConstraintKey>,
    pub packed_materialize_zero_512: Option<RegisterConstraintKey>,
    pub packed_copy_512_reg: Option<RegisterConstraintKey>,
    pub packed_insert_high_256_of_512_reg: Option<RegisterConstraintKey>,
    pub packed_extract_256_of_512_reg: Option<RegisterConstraintKey>,
    pub packed_widen_u8x32_to_i16x32_reg: Option<RegisterConstraintKey>,
    pub packed_copy_256_reg: Option<RegisterConstraintKey>,
    pub packed_splat_f32x8_reg: Option<RegisterConstraintKey>,
    pub packed_add_f32x8_reg: Option<RegisterConstraintKey>,
    pub packed_sub_f32x8_reg: Option<RegisterConstraintKey>,
    pub packed_mul_f32x8_reg: Option<RegisterConstraintKey>,
    pub packed_fma_f32x8_reg: Option<RegisterConstraintKey>,
    pub packed_sdot_add_i8x32_to_i32x8_reg: Option<RegisterConstraintKey>,
    pub packed_usdot_add_u8_i8x32_to_i32x8_reg: Option<RegisterConstraintKey>,
    pub packed_avx_vnni_dot_add_u8_i8x32_reg: Option<RegisterConstraintKey>,
    pub packed_convert_f16x8_to_f32x8_reg: Option<RegisterConstraintKey>,
    pub packed_convert_f32x8_to_f16x8_reg: Option<RegisterConstraintKey>,
    pub packed_hsum_f32x8_to_f32_reg: Option<RegisterConstraintKey>,
    pub packed_binary_256_clobber_ymm0_3_reg: Option<RegisterConstraintKey>,
    pub packed_unary_256_clobber_ymm0_3_reg: Option<RegisterConstraintKey>,
    pub packed_insert_high_128_of_256_reg: Option<RegisterConstraintKey>,
    pub packed_sub_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_mul_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_fma_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_mul_add_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_widen_mul_add_i16x4_to_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_widen_mul_add_high_u8x16_to_u16x8_reg: Option<RegisterConstraintKey>,
    pub packed_abs_diff_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_difference_reg: Option<RegisterConstraintKey>,
    pub packed_widen_mul_i16x4_to_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_widen_mul_high_u8x16_to_u16x8_reg: Option<RegisterConstraintKey>,
    pub packed_bit_select_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_mul_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_tbl_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_sanitize_tbl_indices_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_tbl_u8x16_raw_reg: Option<RegisterConstraintKey>,
    pub packed_align_right_bytes_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_shuffle_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_bit_or_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_mul_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_shift_right_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_widen_i16x4_to_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_narrow_i32x4_to_i16x4_saturating_reg: Option<RegisterConstraintKey>,
    pub packed_narrow_i32x4_to_i16x4_wrapping_reg: Option<RegisterConstraintKey>,
    pub packed_sub_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_pack_i32x4_pair_to_i16x8_saturating_reg: Option<RegisterConstraintKey>,
    pub packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_narrow_pair_i16x8_to_u8x16_saturating_reg: Option<RegisterConstraintKey>,
    pub packed_widen_dup_u8x4_to_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_rounding_shift_right_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_widen_low_i16x8_to_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_widen_high_i16x8_to_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_cmpeq_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_cmpgt_i8x16_reg: Option<RegisterConstraintKey>,
    pub packed_bit_and_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_shift_left_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_shift_right_logical_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_bit_and_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_bit_andnot_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_bit_xor_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_bit_or_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_sub_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_min_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_max_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_cmpeq_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_cmpgt_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_div_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_add_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_sub_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_mul_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_div_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_min_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_max_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_min_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_max_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_neg_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_bit_select_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_cmpeq_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_cmplt_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_cmple_f32x4_reg: Option<RegisterConstraintKey>,
    pub packed_cmpeq_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_cmplt_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_cmple_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_fma_f64x2_reg: Option<RegisterConstraintKey>,
    pub packed_table_lookup_2_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_abs_i8x16_reg: Option<RegisterConstraintKey>,
    pub packed_abs_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_shift_left_bytes_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_shift_right_bytes_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_mul_high_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_mul_high_round_scale_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_mul_high_round_scale_i16x16_reg: Option<RegisterConstraintKey>,
    pub packed_add_u64x2_reg: Option<RegisterConstraintKey>,
    pub packed_sub_u64x2_reg: Option<RegisterConstraintKey>,
    pub packed_max_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_cmpeq_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_saturating_add_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_saturating_sub_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_saturating_add_i8x16_reg: Option<RegisterConstraintKey>,
    pub packed_saturating_sub_i8x16_reg: Option<RegisterConstraintKey>,
    pub packed_saturating_add_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_saturating_sub_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_saturating_add_u16x8_reg: Option<RegisterConstraintKey>,
    pub packed_saturating_sub_u16x8_reg: Option<RegisterConstraintKey>,
    pub packed_min_i8x16_reg: Option<RegisterConstraintKey>,
    pub packed_max_i8x16_reg: Option<RegisterConstraintKey>,
    pub packed_min_u16x8_reg: Option<RegisterConstraintKey>,
    pub packed_max_u16x8_reg: Option<RegisterConstraintKey>,
    pub packed_min_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_max_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_min_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_max_u32x4_reg: Option<RegisterConstraintKey>,
    pub packed_avg_u8x16_reg: Option<RegisterConstraintKey>,
    pub packed_avg_u16x8_reg: Option<RegisterConstraintKey>,
    pub packed_mul_high_u16x8_reg: Option<RegisterConstraintKey>,
    pub packed_mul_add_words_to_i32x4_reg: Option<RegisterConstraintKey>,
    pub packed_cmpeq_u64x2_reg: Option<RegisterConstraintKey>,
    pub packed_cmpgt_i64x2_reg: Option<RegisterConstraintKey>,
    pub packed_copy_128_reg: Option<RegisterConstraintKey>,
    pub packed_reduce_int_reg: Option<RegisterConstraintKey>,
    pub packed_shift_lanes_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_binary_128_tied_left_reg: Option<RegisterConstraintKey>,
    pub packed_extract_128_of_256_reg: Option<RegisterConstraintKey>,
    pub packed_concat_u8x8_reg: Option<RegisterConstraintKey>,
    pub packed_shuffle_general_i16x8_reg: Option<RegisterConstraintKey>,
    pub packed_deinterleave3_u8x16_mem_to_regs: Option<RegisterConstraintKey>,
    pub packed_interleave3_u8x16_regs_to_mem: Option<RegisterConstraintKey>,
    pub packed_deinterleave4_u8x16_mem_to_regs: Option<RegisterConstraintKey>,
    pub packed_interleave4_u8x16_regs_to_mem: Option<RegisterConstraintKey>,
    pub packed_interleave4_u8x8_regs_to_mem: Option<RegisterConstraintKey>,
    pub streaming_copy: Option<RegisterConstraintKey>,
    pub copy_bytes: Option<RegisterConstraintKey>,
    pub vector_copy_bytes: Option<RegisterConstraintKey>,
    pub zero_bytes: Option<RegisterConstraintKey>, // Bulk zero fill: two preserved inputs and one early-clobber cursor scratch.
    pub vector_zero_bytes: Option<RegisterConstraintKey>,
    pub scan_byte_sequence: Option<RegisterConstraintKey>, // Byte-sequence predicate scan: two preserved inputs, two early-clobber scratch, one 0/1 result.
    pub load_encoded_scalar: Option<RegisterConstraintKey>, // Exact codec-selected read: preserved address/codec, four early-clobber homes.
    pub store_encoded_scalar: Option<RegisterConstraintKey>, // Exact codec-selected write: preserved address/codec/value, three early-clobber homes.
    pub compare_byte_sequences: Option<RegisterConstraintKey>, // Byte-sequence content compare: four preserved inputs, three early-clobber scratch, one 0/1 result.
    pub store: Option<RegisterConstraintKey>,
    pub load_indexed: Option<RegisterConstraintKey>,
    pub store_indexed: Option<RegisterConstraintKey>,
    pub compare_mem_i64: Option<RegisterConstraintKey>,
    pub compare_mem_i64_immediate: Option<RegisterConstraintKey>,
    pub add_mem_i64: Option<RegisterConstraintKey>,
    pub address_offset: Option<RegisterConstraintKey>,
    pub store64: Option<RegisterConstraintKey>,
    pub frame_address: Option<RegisterConstraintKey>,
    pub byte_literal_image_address: Option<RegisterConstraintKey>, // PC-relative byte-literal image address when supported.
    pub hosted_write_byte_i32: Option<RegisterConstraintKey>,
    pub save_floating_control: Option<RegisterConstraintKey>,
    pub restore_floating_control: Option<RegisterConstraintKey>,
    pub hosted_exit_process_i32: Option<RegisterConstraintKey>,
    pub call_unit: Vec<RegisterConstraintKey>, // Target-owned resultless call keys indexed by argument count.
    pub call_unit_mixed: Vec<RegisterConstraintKey>, // Canonical mixed integer/FP register call rows.
    pub call_scalar: Vec<RegisterConstraintKey>,     // Target-owned scalar register-call keys.
    pub call_aggregate: Vec<RegisterConstraintKey>, // Argument-count-major aggregate-result call rows.
    pub call_normalized_foreign: Vec<RegisterConstraintKey>, // Per-plan normalized foreign call rows.
    pub return_aggregate: Vec<RegisterConstraintKey>, // Direct returns indexed by fragment count minus one.
    pub materialize_i64: RegisterConstraintKey,
    pub materialize_boolean: RegisterConstraintKey,
    pub copy_i64: RegisterConstraintKey,
    pub copy_float64: Option<RegisterConstraintKey>,
    pub extend_integer_word: RegisterConstraintKey,
    pub float32_to_bits: Option<RegisterConstraintKey>,
    pub float64_to_bits: Option<RegisterConstraintKey>,
    pub bits_to_float32: Option<RegisterConstraintKey>,
    pub bits_to_float64: Option<RegisterConstraintKey>,
    pub ieee_float_arithmetic: Option<RegisterConstraintKey>, // Nearest-even IEEE arithmetic on general-register payloads.
    pub ieee_float_directed_binary: Option<RegisterConstraintKey>, // Explicit binary rounding with local control preservation.
    pub ieee_float_directed_ternary: Option<RegisterConstraintKey>,
    pub ieee_float_directed_unary: Option<RegisterConstraintKey>, // Explicit unary rounding with local control preservation.
    pub ieee_float_unary: Option<RegisterConstraintKey>, // Unary IEEE forms with one general-register input and one result.
    pub ieee_float_conversion_control: Option<RegisterConstraintKey>, // Unary IEEE integer conversions that clobber control state.
    pub ieee_float_ternary: Option<RegisterConstraintKey>,
    pub add_i64: RegisterConstraintKey,
    pub add_i64_immediate: RegisterConstraintKey,
    pub subtract_i64: RegisterConstraintKey,
    pub multiply_i64: RegisterConstraintKey,
    pub saturating_subtract_unsigned: RegisterConstraintKey,
    pub saturating_add_u64: RegisterConstraintKey,
    pub divide_u64: RegisterConstraintKey,
    pub remainder_u64: RegisterConstraintKey,
    pub remainder_i64: RegisterConstraintKey,
    pub divide_i64: RegisterConstraintKey,
    pub shift_i64: RegisterConstraintKey, // Two-source variable-count shift row.
    pub saturating_add_clamped: RegisterConstraintKey,
    pub saturating_subtract_clamped: RegisterConstraintKey,
    pub saturating_divide_signed: RegisterConstraintKey,
    pub saturating_multiply_clamped: RegisterConstraintKey, // Saturating multiplication of every carrier except u64.
    pub saturating_multiply_u64: RegisterConstraintKey, // Saturating u64 multiplication using high-half overflow check.
    pub trapping_binary: RegisterConstraintKey, // Trapping add, subtract, and non-x86-u64 multiply.
    pub trapping_fixed_pair: RegisterConstraintKey, // Trapping divide, remainder, and x86-64 u64 multiply.
    pub trapping_shift: RegisterConstraintKey, // Trapping shifts with target-constrained count operand.
    pub trapping_convert: RegisterConstraintKey, // Trapping conversion with representability scratch.
    pub float_result_trapping: Option<RegisterConstraintKey>, // Post-call trapping IEEE adapter.
    pub float_result_saturating: Option<RegisterConstraintKey>, // Post-call saturating IEEE adapter.
    pub subtract_i64_immediate: RegisterConstraintKey,
    pub compare_i64_zero: RegisterConstraintKey,
    pub compare_i64: RegisterConstraintKey,
    pub compare_i64_immediate: RegisterConstraintKey,
    pub conditional_branch: RegisterConstraintKey,
    pub jump: RegisterConstraintKey,
    pub return_i64: RegisterConstraintKey,
    pub return_float: Vec<RegisterConstraintKey>,
    pub return_unit: RegisterConstraintKey,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisterOperandAccess {
    Use,
    Def,
    UseDef,
}

impl RegisterOperandAccess {
    pub const fn reads(self) -> bool {
        match self {
            Self::Use | Self::UseDef => true,
            Self::Def => false,
        }
    }

    pub const fn writes(self) -> bool {
        match self {
            Self::Def | Self::UseDef => true,
            Self::Use => false,
        }
    }

    pub const fn access_tag(self) -> u8 {
        match self {
            Self::Use => 0,
            Self::Def => 1,
            Self::UseDef => 2,
        }
    }
}

pub fn views_with_access(
    views: &[RegisterViewId],
    accesses: &[RegisterOperandAccess],
    access: RegisterOperandAccess,
) -> Vec<RegisterViewId> {
    views
        .iter()
        .zip(accesses)
        .filter_map(|(view, actual)| (*actual == access).then_some(*view))
        .collect()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RegisterOperandConstraint {
    pub operand: u16,
    pub access: RegisterOperandAccess,
    pub class: RegisterClassId,
    pub fixed_view: Option<RegisterViewId>,
    pub tied_to: Option<u16>, // Canonical one-way tie to an earlier operand number.
    pub early_clobber: bool,  // Write happens before unrelated input operands have all been read.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterInstructionConstraint {
    pub id: RegisterConstraintId, // Sequential 0..N row index inside `RegisterConstraintCatalog::constraints`.
    pub key: RegisterConstraintKey,
    pub operands: Vec<RegisterOperandConstraint>, // Strictly sorted by `operand` ordinal.
    pub implicit_uses: Vec<RegisterUnitId>,       // Strictly sorted, valid physical unit IDs.
    pub implicit_defs: Vec<RegisterUnitId>, // Strictly sorted; must be disjoint from `clobbers`.
    pub clobbers: Vec<RegisterUnitId>, // Strictly sorted; must be disjoint from `implicit_defs`.
}

impl RegisterInstructionConstraint {
    pub fn operand(&self, operand: u16) -> Option<&RegisterOperandConstraint> {
        if let Some(row) = self
            .operands
            .get(usize::from(operand))
            .filter(|row| row.operand == operand)
        {
            return Some(row);
        }
        self.operands.iter().find(|row| row.operand == operand)
    }

    pub fn operand_reads(&self) -> Vec<u16> {
        self.operands
            .iter()
            .filter(|operand| operand.access.reads())
            .map(|operand| operand.operand)
            .collect()
    }

    pub fn operand_writes(&self) -> Vec<u16> {
        self.operands
            .iter()
            .filter(|operand| operand.access.writes())
            .map(|operand| operand.operand)
            .collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegisterConstraintCatalog {
    pub architecture: Architecture,
    pub required: Vec<RegisterConstraintKey>, // Strictly sorted; must match the keys of `constraints` 1:1.
    pub constraints: Vec<RegisterInstructionConstraint>, // Strictly sorted by `key`, with sequential `id`s.
}

impl RegisterConstraintCatalog {
    pub fn constraint(&self, key: RegisterConstraintKey) -> Option<&RegisterInstructionConstraint> {
        if self.required.len() == self.constraints.len()
            && let Ok(position) = self.required.binary_search(&key)
            && self.constraints[position].key == key
        {
            return Some(&self.constraints[position]);
        }
        find_register_constraint(&self.constraints, key)
    }

    pub fn row_matching(
        &self,
        keys: &[RegisterConstraintKey],
        views: &[RegisterViewId],
        accesses: &[RegisterOperandAccess],
    ) -> Option<&RegisterInstructionConstraint> {
        if views.len() != accesses.len() || keys.is_empty() {
            return None;
        }
        self.constraints
            .iter()
            .find(|row| keys.contains(&row.key) && row_matches_operands(row, views, accesses))
    }
}

fn row_matches_operands(
    row: &RegisterInstructionConstraint,
    views: &[RegisterViewId],
    accesses: &[RegisterOperandAccess],
) -> bool {
    row.operands.len() == views.len()
        && row.operands.len() == accesses.len()
        && row
            .operands
            .iter()
            .zip(views.iter().zip(accesses))
            .all(|(operand, (view, access))| {
                operand.fixed_view == Some(*view) && operand.access == *access
            })
}

/// Pre-interned register-unit lists matching a constraint row's
/// `implicit_uses`, `implicit_defs`, and `clobbers` in 1:1 row order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ConstraintUnitLists {
    pub implicit_uses: RegisterUnitList,
    pub implicit_defs: RegisterUnitList,
    pub clobbers: RegisterUnitList,
}

#[derive(Debug)]
struct ConstraintKeyIndex {
    slots: Box<[(u64, u32)]>,
    mask: usize,
}

impl ConstraintKeyIndex {
    #[inline]
    fn pack_key(key: RegisterConstraintKey) -> u64 {
        (u64::from(key.family.tag()) << 32) | u64::from(key.variant)
    }

    #[inline]
    fn hash_packed(packed: u64) -> usize {
        let mixed = packed.wrapping_mul(0x517c_c1b7_2722_0a95);
        (mixed ^ (mixed >> 32)) as usize
    }

    fn build(rows: &[RegisterInstructionConstraint]) -> Self {
        let slot_count = (rows.len().saturating_mul(2)).max(8).next_power_of_two();
        let mask = slot_count - 1;
        let mut slots = vec![(0u64, u32::MAX); slot_count];
        for (row_index, row) in rows.iter().enumerate() {
            let packed = Self::pack_key(row.key);
            let mut slot_index = Self::hash_packed(packed) & mask;
            loop {
                let (existing_key, existing_row) = slots[slot_index];
                if existing_row == u32::MAX {
                    slots[slot_index] = (packed, u32::try_from(row_index).expect("row fits u32"));
                    break;
                }
                if existing_key == packed {
                    // Preserve first-match semantics on duplicate keys.
                    break;
                }
                slot_index = (slot_index + 1) & mask;
            }
        }
        Self {
            slots: slots.into_boxed_slice(),
            mask,
        }
    }

    #[inline]
    fn find(&self, key: RegisterConstraintKey) -> Option<usize> {
        let packed = Self::pack_key(key);
        let mut slot_index = Self::hash_packed(packed) & self.mask;
        loop {
            let (existing_key, row_index) = self.slots[slot_index];
            if row_index == u32::MAX {
                return None;
            }
            if existing_key == packed {
                return Some(row_index as usize);
            }
            slot_index = (slot_index + 1) & self.mask;
        }
    }
}

/// Immutable constraints retained with their physical-model and catalog identities.
/// A trusted producer or a supplied-catalog validator establishes the table.
#[derive(Debug, Clone)]
pub struct PreparedRegisterConstraintCatalog {
    architecture: Architecture,
    catalog: std::sync::Arc<RegisterConstraintCatalog>,
    unit_lists: std::sync::Arc<[ConstraintUnitLists]>,
    key_index: std::sync::Arc<std::sync::OnceLock<ConstraintKeyIndex>>,
    physical: PhysicalRegisterModelIdentity,
    identity: RegisterConstraintCatalogIdentity,
}

impl Eq for PreparedRegisterConstraintCatalog {}

impl PartialEq for PreparedRegisterConstraintCatalog {
    fn eq(&self, other: &Self) -> bool {
        self.architecture == other.architecture
            && self.physical == other.physical
            && self.identity == other.identity
            && (std::sync::Arc::ptr_eq(&self.catalog, &other.catalog)
                || self.catalog == other.catalog)
            && (std::sync::Arc::ptr_eq(&self.unit_lists, &other.unit_lists)
                || self.unit_lists == other.unit_lists)
    }
}

impl PreparedRegisterConstraintCatalog {
    fn retain(catalog: RegisterConstraintCatalog, model: &ValidatedPhysicalRegisterModel) -> Self {
        let identity = identities::register_constraint_catalog_identity(model.identity(), &catalog);
        let unit_lists: std::sync::Arc<[ConstraintUnitLists]> = catalog
            .constraints
            .iter()
            .map(|row| ConstraintUnitLists {
                implicit_uses: RegisterUnitList::from_slice(&row.implicit_uses),
                implicit_defs: RegisterUnitList::from_slice(&row.implicit_defs),
                clobbers: RegisterUnitList::from_slice(&row.clobbers),
            })
            .collect();
        Self {
            architecture: catalog.architecture,
            catalog: std::sync::Arc::new(catalog),
            unit_lists,
            key_index: std::sync::Arc::new(std::sync::OnceLock::new()),
            physical: model.identity(),
            identity,
        }
    }

    #[inline]
    fn key_index(&self) -> &ConstraintKeyIndex {
        self.key_index
            .get_or_init(|| ConstraintKeyIndex::build(&self.catalog.constraints))
    }

    pub const fn architecture(&self) -> Architecture {
        self.architecture
    }

    pub fn catalog(&self) -> &RegisterConstraintCatalog {
        &self.catalog
    }

    pub fn unit_lists(&self) -> &[ConstraintUnitLists] {
        &self.unit_lists
    }

    #[inline]
    pub fn constraint(&self, key: RegisterConstraintKey) -> Option<&RegisterInstructionConstraint> {
        self.key_index()
            .find(key)
            .map(|position| &self.catalog.constraints[position])
    }

    #[inline]
    pub fn constraint_with_units(
        &self,
        key: RegisterConstraintKey,
    ) -> Option<(&RegisterInstructionConstraint, ConstraintUnitLists)> {
        self.key_index().find(key).map(|position| {
            (
                &self.catalog.constraints[position],
                self.unit_lists[position],
            )
        })
    }

    pub fn row_matching(
        &self,
        keys: &[RegisterConstraintKey],
        views: &[RegisterViewId],
        accesses: &[RegisterOperandAccess],
    ) -> Option<&RegisterInstructionConstraint> {
        if views.len() != accesses.len() || keys.is_empty() {
            return None;
        }
        let mut best_row_index: Option<usize> = None;
        for &key in keys {
            let Ok(row_index) = self
                .catalog
                .constraints
                .binary_search_by_key(&key, |row| row.key)
            else {
                continue;
            };
            if best_row_index.is_some_and(|best| row_index >= best) {
                continue;
            }
            if row_matches_operands(&self.catalog.constraints[row_index], views, accesses) {
                best_row_index = Some(row_index);
            }
        }
        best_row_index.map(|row_index| &self.catalog.constraints[row_index])
    }

    pub const fn identity(&self) -> RegisterConstraintCatalogIdentity {
        self.identity
    }

    pub const fn physical_identity(&self) -> PhysicalRegisterModelIdentity {
        self.physical
    }
}

/// Retains the trusted ISA builder's output without replaying or rebuilding it.
/// Supplied catalogs must instead use `validate_register_constraint_catalog`.
pub fn produce_register_constraint_catalog(
    model: &ValidatedPhysicalRegisterModel,
    build: impl FnOnce(&ValidatedPhysicalRegisterModel) -> RegisterConstraintCatalog,
) -> PreparedRegisterConstraintCatalog {
    PreparedRegisterConstraintCatalog::retain(build(model), model)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegisterConstraintCatalogValidationError {
    ArchitectureMismatch,
    NonCanonicalConstraintIds,
    NonCanonicalRequiredKeys,
    NonCanonicalConstraintKeys,
    MissingRequiredConstraint(RegisterConstraintKey),
    UnexpectedConstraint(RegisterConstraintKey),
    NonCanonicalOperands(RegisterConstraintId),
    UnknownClass {
        constraint: RegisterConstraintId,
        class: RegisterClassId,
    },
    UnknownFixedView {
        constraint: RegisterConstraintId,
        view: RegisterViewId,
    },
    FixedViewClassMismatch {
        constraint: RegisterConstraintId,
        operand: u16,
    },
    UnallocatableOperandClass {
        constraint: RegisterConstraintId,
        operand: u16,
    },
    InvalidOperandTie {
        constraint: RegisterConstraintId,
        operand: u16,
    },
    IncompatibleOperandTie {
        constraint: RegisterConstraintId,
        operand: u16,
        tied_to: u16,
    },
    InvalidEarlyClobber {
        constraint: RegisterConstraintId,
        operand: u16,
    },
    NonCanonicalImplicitUses(RegisterConstraintId),
    NonCanonicalImplicitDefs(RegisterConstraintId),
    NonCanonicalClobbers(RegisterConstraintId),
    UnknownUnit {
        constraint: RegisterConstraintId,
        unit: RegisterUnitId,
    },
    DefClobberOverlap {
        constraint: RegisterConstraintId,
        unit: RegisterUnitId,
    },
}

invalid_display!(
    RegisterConstraintCatalogValidationError,
    "invalid register constraint catalog"
);

impl std::error::Error for RegisterConstraintCatalogValidationError {}

pub fn validate_register_constraint_catalog(
    catalog: RegisterConstraintCatalog,
    model: &ValidatedPhysicalRegisterModel,
) -> Result<PreparedRegisterConstraintCatalog, RegisterConstraintCatalogValidationError> {
    let physical = model.model();
    if catalog.architecture != physical.architecture {
        return Err(RegisterConstraintCatalogValidationError::ArchitectureMismatch);
    }
    if catalog
        .constraints
        .iter()
        .enumerate()
        .any(|(expected, constraint)| usize::from(constraint.id.0) != expected)
    {
        return Err(RegisterConstraintCatalogValidationError::NonCanonicalConstraintIds);
    }
    if catalog.required.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(RegisterConstraintCatalogValidationError::NonCanonicalRequiredKeys);
    }
    if catalog
        .constraints
        .windows(2)
        .any(|pair| pair[0].key >= pair[1].key)
    {
        return Err(RegisterConstraintCatalogValidationError::NonCanonicalConstraintKeys);
    }

    validate_required_constraint_inventory(&catalog)?;

    for constraint in &catalog.constraints {
        if constraint
            .operands
            .windows(2)
            .any(|pair| pair[0].operand >= pair[1].operand)
        {
            return Err(
                RegisterConstraintCatalogValidationError::NonCanonicalOperands(constraint.id),
            );
        }

        for operand in &constraint.operands {
            let Some(class) = physical.class(operand.class) else {
                return Err(RegisterConstraintCatalogValidationError::UnknownClass {
                    constraint: constraint.id,
                    class: operand.class,
                });
            };
            if let Some(fixed_view) = operand.fixed_view {
                let Some(view) = physical.view(fixed_view) else {
                    return Err(RegisterConstraintCatalogValidationError::UnknownFixedView {
                        constraint: constraint.id,
                        view: fixed_view,
                    });
                };
                if view.class != operand.class {
                    return Err(
                        RegisterConstraintCatalogValidationError::FixedViewClassMismatch {
                            constraint: constraint.id,
                            operand: operand.operand,
                        },
                    );
                }
            } else if !class
                .views
                .iter()
                .any(|view| physical.view(*view).is_some_and(|view| view.allocatable))
            {
                return Err(
                    RegisterConstraintCatalogValidationError::UnallocatableOperandClass {
                        constraint: constraint.id,
                        operand: operand.operand,
                    },
                );
            }
            if operand.early_clobber && !operand.access.writes() {
                return Err(
                    RegisterConstraintCatalogValidationError::InvalidEarlyClobber {
                        constraint: constraint.id,
                        operand: operand.operand,
                    },
                );
            }
        }
        validate_operand_ties(constraint)?;

        validate_constraint_unit_set(
            constraint.id,
            &constraint.implicit_uses,
            physical,
            ConstraintUnitSetKind::ImplicitUses,
        )?;
        validate_constraint_unit_set(
            constraint.id,
            &constraint.implicit_defs,
            physical,
            ConstraintUnitSetKind::ImplicitDefs,
        )?;
        validate_constraint_unit_set(
            constraint.id,
            &constraint.clobbers,
            physical,
            ConstraintUnitSetKind::Clobbers,
        )?;
        if let Some(unit) = constraint
            .implicit_defs
            .iter()
            .find(|unit| constraint.clobbers.binary_search(unit).is_ok())
        {
            return Err(
                RegisterConstraintCatalogValidationError::DefClobberOverlap {
                    constraint: constraint.id,
                    unit: *unit,
                },
            );
        }
    }

    Ok(PreparedRegisterConstraintCatalog::retain(catalog, model))
}

fn validate_required_constraint_inventory(
    catalog: &RegisterConstraintCatalog,
) -> Result<(), RegisterConstraintCatalogValidationError> {
    let mut required = catalog.required.iter().copied().peekable();
    let mut actual = catalog
        .constraints
        .iter()
        .map(|constraint| constraint.key)
        .peekable();
    loop {
        match (required.peek().copied(), actual.peek().copied()) {
            (Some(expected), Some(found)) if expected == found => {
                required.next();
                actual.next();
            }
            (Some(expected), Some(found)) if expected < found => {
                return Err(
                    RegisterConstraintCatalogValidationError::MissingRequiredConstraint(expected),
                );
            }
            (Some(_), Some(found)) => {
                return Err(RegisterConstraintCatalogValidationError::UnexpectedConstraint(found));
            }
            (Some(expected), None) => {
                return Err(
                    RegisterConstraintCatalogValidationError::MissingRequiredConstraint(expected),
                );
            }
            (None, Some(found)) => {
                return Err(RegisterConstraintCatalogValidationError::UnexpectedConstraint(found));
            }
            (None, None) => return Ok(()),
        }
    }
}

// Ties must point strictly backward to an untied earlier operand of the same class,
// with compatible fixed views and at least one read and one write across the pair;
// this rules out tie chains, self-ties, and meaningless read-only or write-only ties.
fn validate_operand_ties(
    constraint: &RegisterInstructionConstraint,
) -> Result<(), RegisterConstraintCatalogValidationError> {
    for operand in &constraint.operands {
        let Some(tied_to) = operand.tied_to else {
            continue;
        };
        if tied_to >= operand.operand {
            return Err(
                RegisterConstraintCatalogValidationError::InvalidOperandTie {
                    constraint: constraint.id,
                    operand: operand.operand,
                },
            );
        }
        let Ok(tied_index) = constraint
            .operands
            .binary_search_by_key(&tied_to, |candidate| candidate.operand)
        else {
            return Err(
                RegisterConstraintCatalogValidationError::InvalidOperandTie {
                    constraint: constraint.id,
                    operand: operand.operand,
                },
            );
        };
        let tied = &constraint.operands[tied_index];
        if tied.tied_to.is_some() {
            return Err(
                RegisterConstraintCatalogValidationError::InvalidOperandTie {
                    constraint: constraint.id,
                    operand: operand.operand,
                },
            );
        }
        let fixed_views_compatible = match (operand.fixed_view, tied.fixed_view) {
            (Some(left), Some(right)) => left == right,
            (None, _) | (_, None) => true,
        };
        let pair_reads = operand.access.reads() || tied.access.reads();
        let pair_writes = operand.access.writes() || tied.access.writes();
        if operand.class != tied.class || !fixed_views_compatible || !pair_reads || !pair_writes {
            return Err(
                RegisterConstraintCatalogValidationError::IncompatibleOperandTie {
                    constraint: constraint.id,
                    operand: operand.operand,
                    tied_to,
                },
            );
        }
    }
    Ok(())
}

#[derive(Debug, Clone, Copy)]
enum ConstraintUnitSetKind {
    ImplicitUses,
    ImplicitDefs,
    Clobbers,
}

fn validate_constraint_unit_set(
    constraint: RegisterConstraintId,
    set: &[RegisterUnitId],
    model: &PhysicalRegisterModel,
    kind: ConstraintUnitSetKind,
) -> Result<(), RegisterConstraintCatalogValidationError> {
    if set.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(match kind {
            ConstraintUnitSetKind::ImplicitUses => {
                RegisterConstraintCatalogValidationError::NonCanonicalImplicitUses(constraint)
            }
            ConstraintUnitSetKind::ImplicitDefs => {
                RegisterConstraintCatalogValidationError::NonCanonicalImplicitDefs(constraint)
            }
            ConstraintUnitSetKind::Clobbers => {
                RegisterConstraintCatalogValidationError::NonCanonicalClobbers(constraint)
            }
        });
    }
    if let Some(unit) = set.iter().find(|unit| model.unit(**unit).is_none()) {
        return Err(RegisterConstraintCatalogValidationError::UnknownUnit {
            constraint,
            unit: *unit,
        });
    }
    Ok(())
}

pub fn call_constraint_keys(variants: std::ops::Range<u16>) -> Vec<RegisterConstraintKey> {
    variants
        .map(|variant| RegisterConstraintKey::call(u32::from(variant)))
        .collect()
}

pub fn find_register_constraint(
    rows: &[RegisterInstructionConstraint],
    key: RegisterConstraintKey,
) -> Option<&RegisterInstructionConstraint> {
    rows.iter().find(|row| row.key == key)
}

pub fn find_register_constraint_mut(
    rows: &mut [RegisterInstructionConstraint],
    key: RegisterConstraintKey,
) -> Option<&mut RegisterInstructionConstraint> {
    rows.iter_mut().find(|row| row.key == key)
}
