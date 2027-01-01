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

macro_rules! define_environment_constraint_keys {
    (
        required: [ $($req:ident),+ $(,)? ],
        lists: [ $($list:ident),+ $(,)? ],
        optional: [ $($opt:ident),+ $(,)? ],
    ) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub struct RequiredEnvironmentConstraintKeys {
            $(pub $req: RegisterConstraintKey,)+
        }

        #[derive(Debug, Clone, PartialEq, Eq)]
        pub struct TargetRegisterEnvironmentConstraintKeys {
            $(pub $opt: Option<RegisterConstraintKey>,)+
            $(pub $list: Vec<RegisterConstraintKey>,)+
            $(pub $req: RegisterConstraintKey,)+
        }

        impl TargetRegisterEnvironmentConstraintKeys {
            pub fn from_required(required: RequiredEnvironmentConstraintKeys) -> Self {
                Self {
                    $($opt: None,)+
                    $($list: Vec::new(),)+
                    $($req: required.$req,)+
                }
            }
        }
    };
}

define_environment_constraint_keys! {
    required: [
        crash,
        materialize_i64,
        materialize_boolean,
        copy_i64,
        extend_integer_word,
        add_i64,
        add_i64_immediate,
        subtract_i64,
        multiply_i64,
        saturating_subtract_unsigned,
        saturating_add_u64,
        divide_u64,
        remainder_u64,
        remainder_i64,
        divide_i64,
        shift_i64, // Two-source variable-count shift row.
        saturating_add_clamped,
        saturating_subtract_clamped,
        saturating_divide_signed,
        saturating_multiply_clamped, // Saturating multiplication of every carrier except u64.
        saturating_multiply_u64, // Saturating u64 multiplication using high-half overflow check.
        trapping_binary, // Trapping add, subtract, and non-x86-u64 multiply.
        trapping_fixed_pair, // Trapping divide, remainder, and x86-64 u64 multiply.
        trapping_shift, // Trapping shifts with target-constrained count operand.
        trapping_convert, // Trapping conversion with representability scratch.
        subtract_i64_immediate,
        compare_i64_zero,
        compare_i64,
        compare_i64_immediate,
        conditional_branch,
        jump,
        return_i64,
        return_unit,
    ],
    lists: [
        call_unit, // Target-owned resultless call keys indexed by argument count.
        call_unit_mixed, // Canonical mixed integer/FP register call rows.
        call_scalar,     // Target-owned scalar register-call keys.
        call_aggregate, // Argument-count-major aggregate-result call rows.
        call_normalized_foreign, // Per-plan normalized foreign call rows.
        return_aggregate, // Direct returns indexed by fragment count minus one.
        return_float,
    ],
    optional: [
        access_read,
        access_write,
        port_write,
        system_register_read,
        system_register_write,
        global_descriptor_table,
        fx_state_save,
        fx_state_restore,
        privilege_interrupt_return,
        privilege_interrupt_return_full_context,
        privilege_system_return,
        privilege_system_return_full_context,
        task_register_activate,
        task_register_read,
        installed_interrupt_cpu_check,
        installed_interrupt_task_commit,
        installed_interrupt_table_publication,
        code_segment_reload,
        data_segment_reload,
        segment_selector_read,
        control_register_read,
        control_register_write,
        port_register_read,
        port_register_write,
        model_specific_read,
        model_specific_write,
        processor_halt,
        swap_gs_base,
        cpu_feature_probe,
        time_stamp_counter_read,
        software_interrupt,
        interrupt_control,
        prefetch_read,
        cpu_pause,
        cpu_nop,
        memory_fence,
        atomic_fence,
        atomic_load,
        atomic_store,
        atomic_update,
        atomic_compare_exchange,
        atomic_compare_exchange_once, // Single-attempt exchange returns observed resident and outcome tag.
        atomic_compare_exchange_wide,
        atomic_bitwise_update, // Bitwise RMW retry sequence with its own register contract.
        privileged_crash,
        load64,
        load_packed,
        store_packed,
        load8,
        load16,
        load32,
        load8_indexed,
        scaled_indexed_load,
        packed_add_i16x8,
        packed_sub_i16x8,
        packed_shuffle_i16x8,
        packed_shuffle_general_i16x8,
        packed_shift_right_i16x8,
        packed_widen_u8x8_to_i16x8,
        packed_narrow_i16x8_to_u8x8_saturating,
        packed_load_i16x4_zero_extend,
        packed_widen_u8x4_to_i16x8,
        packed_narrow_i16x8_to_u8x4_saturating,
        packed_load_128,
        packed_store_128,
        packed_load_64_zero_extend,
        packed_store_64,
        packed_load_32_zero_extend,
        packed_store_32,
        packed_materialize_zero,
        packed_from_gpr64_zero_extend,
        packed_broadcast_gpr,
        packed_to_gpr64,
        packed_high_to_gpr64,
        packed_movemask_u8x16_reg,
        packed_movemask_u8x32_reg,
        count_ones_u64,
        count_ones_u32,
        packed_movemask_u32x4_reg,
        packed_movemask_u64x2_reg,
        float64_to_vector128,
        vector128_to_float64,
        materialize_scalar_float_immediate,
        packed_from_gpr64_pair,
        packed_add_i16x8_reg,
        packed_sub_i16x8_reg,
        packed_shift_right_i16x8_reg,
        packed_shuffle_i16x8_reg,
        packed_widen_u8x8_to_i16x8_reg,
        packed_widen_high_u8x16_to_i16x8_reg,
        packed_narrow_i16x8_to_u8x8_saturating_reg,
        packed_add_u8x16,
        packed_min_i16x8,
        packed_cmpgt_i16x8,
        packed_bit_and_i16x8,
        packed_bit_andnot_i16x8,
        packed_abs_i16x8,
        packed_sqrt_f32x4,
        packed_sqrt_f64x2,
        packed_convert_i32x4_to_f32x4,
        packed_convert_f32x4_to_i32x4_saturating,
        packed_shift_left_i16x8,
        packed_shift_right_logical_i16x8,
        packed_shift_left_u64x2,
        packed_shift_right_logical_u64x2,
        packed_add_u32x4,
        packed_udot_u8x16_to_u32x4,
        packed_bit_xor_u64x2,
        packed_clmul_step_u64x2,
        packed_aes_encrypt_round,
        packed_aes_encrypt_last_round,
        packed_aes_decrypt_round,
        packed_aes_decrypt_last_round,
        packed_sha256_message1,
        packed_sha256_message2,
        packed_sha256_rounds2,
        packed_add_f32x4,
        packed_add_f32x16,
        packed_sub_f32x4,
        packed_mul_f32x4,
        packed_mul_f32x16,
        packed_fma_f32x4,
        packed_usdot_add_u8_i8x64_to_i32x16,
        packed_fma_f32x16,
        packed_abs_diff_i16x8,
        packed_mul_i16x8,
        packed_tbl_u8x16,
        packed_align_right_bytes_u8x16,
        packed_shuffle_u32x4,
        packed_bit_or_u8x16,
        packed_mul_i32x4,
        packed_shift_right_i32x4,
        packed_widen_i16x4_to_i32x4,
        packed_narrow_i32x4_to_i16x4_saturating,
        packed_sub_i32x4,
        packed_pack_i32x4_pair_to_i16x8_saturating,
        packed_deinterleave3_u8x16,
        packed_interleave3_u8x16,
        packed_concat_u8x8,
        packed_deinterleave4_u8x16,
        packed_narrow_pair_i16x8_to_u8x16_saturating,
        packed_interleave4_u8x16,
        packed_interleave4_u8x8,
        packed_widen_dup_u8x4_to_i16x8,
        packed_rounding_shift_right_i32x4,
        packed_widen_low_i16x8_to_i32x4,
        packed_widen_high_i16x8_to_i32x4,
        packed_cmpeq_u8x16,
        packed_cmpgt_i8x16,
        packed_bit_and_u8x16,
        packed_movemask_u8x16,
        packed_movemask_u32x4,
        packed_movemask_u64x2,
        packed_shift_left_u32x4,
        packed_shift_right_logical_u32x4,
        packed_bit_and_u32x4,
        packed_bit_andnot_u32x4,
        packed_bit_xor_u32x4,
        packed_bit_or_u32x4,
        packed_sub_u8x16,
        packed_min_u8x16,
        packed_max_u8x16,
        packed_cmpeq_u32x4,
        packed_cmpgt_i32x4,
        packed_div_f32x4,
        packed_add_f64x2,
        packed_sub_f64x2,
        packed_mul_f64x2,
        packed_div_f64x2,
        packed_min_f32x4,
        packed_max_f32x4,
        packed_min_f64x2,
        packed_max_f64x2,
        packed_neg_f32x4,
        packed_bit_select_f32x4,
        packed_cmpeq_f32x4,
        packed_cmplt_f32x4,
        packed_cmple_f32x4,
        packed_cmpeq_f64x2,
        packed_cmplt_f64x2,
        packed_cmple_f64x2,
        packed_fma_f64x2,
        packed_table_lookup_2_u8x16,
        packed_abs_i8x16,
        packed_abs_i32x4,
        packed_shift_left_bytes_u8x16,
        packed_shift_right_bytes_u8x16,
        packed_mul_high_i16x8,
        packed_mul_high_round_scale_i16x8,
        packed_add_u64x2,
        packed_sub_u64x2,
        packed_max_i16x8,
        packed_cmpeq_i16x8,
        packed_saturating_add_u8x16,
        packed_saturating_sub_u8x16,
        packed_saturating_add_i8x16,
        packed_saturating_sub_i8x16,
        packed_saturating_add_i16x8,
        packed_saturating_sub_i16x8,
        packed_saturating_add_u16x8,
        packed_saturating_sub_u16x8,
        packed_min_i8x16,
        packed_max_i8x16,
        packed_min_u16x8,
        packed_max_u16x8,
        packed_min_i32x4,
        packed_max_i32x4,
        packed_min_u32x4,
        packed_max_u32x4,
        packed_avg_u8x16,
        packed_avg_u16x8,
        packed_mul_high_u16x8,
        packed_mul_add_words_to_i32x4,
        packed_cmpeq_u64x2,
        packed_cmpgt_i64x2,
        packed_add_u8x16_reg,
        packed_min_i16x8_reg,
        packed_cmpgt_i16x8_reg,
        packed_bit_and_i16x8_reg,
        packed_bit_andnot_i16x8_reg,
        packed_abs_i16x8_reg,
        packed_sqrt_f32x4_reg,
        packed_sqrt_f64x2_reg,
        packed_convert_i32x4_to_f32x4_reg,
        packed_convert_f16x4_f32x4_reg,
        packed_convert_f32x4_to_i32x4_saturating_reg,
        packed_shift_left_i16x8_reg,
        packed_shift_right_logical_i16x8_reg,
        packed_shift_left_u64x2_reg,
        packed_shift_right_logical_u64x2_reg,
        packed_add_u32x4_reg,
        packed_udot_u8x16_to_u32x4_reg,
        packed_bit_xor_u64x2_reg,
        packed_clmul_step_u64x2_reg,
        packed_clmul_product_u64x2_reg,
        packed_unary_round_reg,
        packed_binary_round_reg,
        packed_ternary_round_reg,
        packed_clmul_xor_u64x2_reg,
        packed_add_f32x4_reg,
        scalar_float_binary_reg,
        scalar_float_unary_reg,
        scalar_float_compare_reg,
        scalar_float_compare_flags,
        select_i64,
        conditional_compare_i64,
        conditional_compare_i64_immediate,
        branch_if_zero,
        load8_frame,
        load16_frame,
        load32_frame,
        load64_frame,
        store8_frame,
        store16_frame,
        store32_frame,
        packed_load_256_frame,
        packed_load_512_frame,
        packed_load_128_frame,
        packed_store_256_frame,
        packed_store_512_frame,
        packed_store_128_frame,
        packed_load_128_frame_pair,
        packed_store_128_frame_pair,
        packed_dot_add_u8x16_to_u32x4,
        packed_dot_add_u8x16_to_u32x4_reg,
        packed_usdot_add_u8_i8x16_to_i32x4,
        packed_usdot_add_u8_i8x16_to_i32x4_reg,
        load_float64_frame,
        store_float64_frame,
        packed_load32_indexed,
        packed_load64_zero_extend_indexed,
        packed_store32_indexed,
        packed_store64_indexed,
        load64_pair,
        store64_pair,
        packed_load128_pair,
        packed_store128_pair,
        packed_store_128_streaming,
        multiply_i64_immediate,
        multiply_add_i64,
        vzeroupper,
        packed_load_512,
        packed_load_256,
        packed_store_512,
        packed_store_256,
        packed_load_256_indexed,
        packed_store_256_indexed,
        packed_materialize_zero_256,
        packed_materialize_zero_512,
        packed_copy_512_reg,
        packed_insert_high_256_of_512_reg,
        packed_extract_256_of_512_reg,
        packed_widen_u8x32_to_i16x32_reg,
        packed_copy_256_reg,
        packed_splat_f32x8_reg,
        packed_add_f32x8_reg,
        packed_sub_f32x8_reg,
        packed_mul_f32x8_reg,
        packed_fma_f32x8_reg,
        packed_sdot_add_i8x32_to_i32x8_reg,
        packed_usdot_add_u8_i8x32_to_i32x8_reg,
        packed_avx_vnni_dot_add_u8_i8x32_reg,
        packed_convert_f16x8_to_f32x8_reg,
        packed_convert_f32x8_to_f16x8_reg,
        packed_hsum_f32x8_to_f32_reg,
        packed_binary_256_clobber_ymm0_3_reg,
        packed_unary_256_clobber_ymm0_3_reg,
        packed_insert_high_128_of_256_reg,
        packed_sub_f32x4_reg,
        packed_mul_f32x4_reg,
        packed_fma_f32x4_reg,
        packed_mul_add_i16x8_reg,
        packed_widen_mul_add_i16x4_to_i32x4_reg,
        packed_widen_mul_add_high_u8x16_to_u16x8_reg,
        packed_abs_diff_i16x8_reg,
        packed_difference_reg,
        packed_widen_mul_i16x4_to_i32x4_reg,
        packed_widen_mul_high_u8x16_to_u16x8_reg,
        packed_bit_select_i16x8_reg,
        packed_mul_i16x8_reg,
        packed_tbl_u8x16_reg,
        packed_sanitize_tbl_indices_u8x16_reg,
        packed_tbl_u8x16_raw_reg,
        packed_align_right_bytes_u8x16_reg,
        packed_shuffle_u32x4_reg,
        packed_bit_or_u8x16_reg,
        packed_mul_i32x4_reg,
        packed_shift_right_i32x4_reg,
        packed_widen_i16x4_to_i32x4_reg,
        packed_narrow_i32x4_to_i16x4_saturating_reg,
        packed_narrow_i32x4_to_i16x4_wrapping_reg,
        packed_sub_i32x4_reg,
        packed_pack_i32x4_pair_to_i16x8_saturating_reg,
        packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg,
        packed_narrow_pair_i16x8_to_u8x16_saturating_reg,
        packed_widen_dup_u8x4_to_i16x8_reg,
        packed_rounding_shift_right_i32x4_reg,
        packed_widen_low_i16x8_to_i32x4_reg,
        packed_widen_high_i16x8_to_i32x4_reg,
        packed_cmpeq_u8x16_reg,
        packed_cmpgt_i8x16_reg,
        packed_bit_and_u8x16_reg,
        packed_shift_left_u32x4_reg,
        packed_shift_right_logical_u32x4_reg,
        packed_bit_and_u32x4_reg,
        packed_bit_andnot_u32x4_reg,
        packed_bit_xor_u32x4_reg,
        packed_bit_or_u32x4_reg,
        packed_sub_u8x16_reg,
        packed_min_u8x16_reg,
        packed_max_u8x16_reg,
        packed_cmpeq_u32x4_reg,
        packed_cmpgt_i32x4_reg,
        packed_div_f32x4_reg,
        packed_add_f64x2_reg,
        packed_sub_f64x2_reg,
        packed_mul_f64x2_reg,
        packed_div_f64x2_reg,
        packed_min_f32x4_reg,
        packed_max_f32x4_reg,
        packed_min_f64x2_reg,
        packed_max_f64x2_reg,
        packed_neg_f32x4_reg,
        packed_bit_select_f32x4_reg,
        packed_cmpeq_f32x4_reg,
        packed_cmplt_f32x4_reg,
        packed_cmple_f32x4_reg,
        packed_cmpeq_f64x2_reg,
        packed_cmplt_f64x2_reg,
        packed_cmple_f64x2_reg,
        packed_fma_f64x2_reg,
        packed_table_lookup_2_u8x16_reg,
        packed_abs_i8x16_reg,
        packed_abs_i32x4_reg,
        packed_shift_left_bytes_u8x16_reg,
        packed_shift_right_bytes_u8x16_reg,
        packed_mul_high_i16x8_reg,
        packed_mul_high_round_scale_i16x8_reg,
        packed_mul_high_round_scale_i16x16_reg,
        packed_add_u64x2_reg,
        packed_sub_u64x2_reg,
        packed_max_i16x8_reg,
        packed_cmpeq_i16x8_reg,
        packed_saturating_add_u8x16_reg,
        packed_saturating_sub_u8x16_reg,
        packed_saturating_add_i8x16_reg,
        packed_saturating_sub_i8x16_reg,
        packed_saturating_add_i16x8_reg,
        packed_saturating_sub_i16x8_reg,
        packed_saturating_add_u16x8_reg,
        packed_saturating_sub_u16x8_reg,
        packed_min_i8x16_reg,
        packed_max_i8x16_reg,
        packed_min_u16x8_reg,
        packed_max_u16x8_reg,
        packed_min_i32x4_reg,
        packed_max_i32x4_reg,
        packed_min_u32x4_reg,
        packed_max_u32x4_reg,
        packed_avg_u8x16_reg,
        packed_avg_u16x8_reg,
        packed_mul_high_u16x8_reg,
        packed_mul_add_words_to_i32x4_reg,
        packed_cmpeq_u64x2_reg,
        packed_cmpgt_i64x2_reg,
        packed_copy_128_reg,
        packed_reduce_int_reg,
        packed_shift_lanes_i16x8_reg,
        packed_binary_128_tied_left_reg,
        packed_extract_128_of_256_reg,
        packed_concat_u8x8_reg,
        packed_shuffle_general_i16x8_reg,
        packed_deinterleave3_u8x16_mem_to_regs,
        packed_interleave3_u8x16_regs_to_mem,
        packed_deinterleave4_u8x16_mem_to_regs,
        packed_interleave4_u8x16_regs_to_mem,
        packed_interleave4_u8x8_regs_to_mem,
        streaming_copy,
        copy_bytes,
        vector_copy_bytes,
        zero_bytes, // Bulk zero fill: two preserved inputs and one early-clobber cursor scratch.
        vector_zero_bytes,
        scan_byte_sequence, // Byte-sequence predicate scan: two preserved inputs, two early-clobber scratch, one 0/1 result.
        load_encoded_scalar, // Exact codec-selected read: preserved address/codec, four early-clobber homes.
        store_encoded_scalar, // Exact codec-selected write: preserved address/codec/value, three early-clobber homes.
        compare_byte_sequences, // Byte-sequence content compare: four preserved inputs, three early-clobber scratch, one 0/1 result.
        store,
        load_indexed,
        store_indexed,
        compare_mem_i64,
        compare_mem_i64_immediate,
        add_mem_i64,
        address_offset,
        store64,
        frame_address,
        byte_literal_image_address, // PC-relative byte-literal image address when supported.
        hosted_write_byte_i32,
        save_floating_control,
        restore_floating_control,
        hosted_exit_process_i32,
        copy_float64,
        float32_to_bits,
        float64_to_bits,
        bits_to_float32,
        bits_to_float64,
        ieee_float_arithmetic, // Nearest-even IEEE arithmetic on general-register payloads.
        ieee_float_directed_binary, // Explicit binary rounding with local control preservation.
        ieee_float_directed_ternary,
        ieee_float_directed_unary, // Explicit unary rounding with local control preservation.
        ieee_float_unary, // Unary IEEE forms with one general-register input and one result.
        ieee_float_conversion_control, // Unary IEEE integer conversions that clobber control state.
        ieee_float_ternary,
        float_result_trapping, // Post-call trapping IEEE adapter.
        float_result_saturating, // Post-call saturating IEEE adapter.
    ],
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
        self.operands
            .binary_search_by_key(&operand, |row| row.operand)
            .ok()
            .map(|index| &self.operands[index])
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

/// Indexed view and unit lookup helper shared by target register-constraint
/// catalog builders.
pub struct ConstraintCatalogBuilder<'model> {
    physical: &'model PhysicalRegisterModel,
    view_index: Vec<(&'model str, usize)>,
}

impl<'model> ConstraintCatalogBuilder<'model> {
    pub fn new(physical: &'model PhysicalRegisterModel) -> Self {
        let mut view_index: Vec<(&'model str, usize)> = physical
            .views
            .iter()
            .enumerate()
            .map(|(index, entry)| (entry.name.as_ref(), index))
            .collect();
        if !view_index.is_sorted_by_key(|&(name, _)| name) {
            view_index.sort_unstable_by_key(|&(name, _)| name);
        }
        Self {
            physical,
            view_index,
        }
    }

    pub fn view(&self, name: &str) -> &'model crate::RegisterView {
        let position = self
            .view_index
            .binary_search_by_key(&name, |&(entry_name, _)| entry_name)
            .unwrap_or_else(|_| {
                panic!(
                    "validated {:?} model must define {name}",
                    self.physical.architecture
                )
            });
        &self.physical.views[self.view_index[position].1]
    }

    pub fn units(&self, names: &[&str]) -> Vec<RegisterUnitId> {
        crate::sorted_units(
            names
                .iter()
                .flat_map(|name| self.view(name).units.iter().copied()),
        )
    }

    pub fn fixed(
        &self,
        operand: u16,
        access: RegisterOperandAccess,
        name: &str,
    ) -> RegisterOperandConstraint {
        RegisterOperandConstraint::fixed(operand, access, self.view(name))
    }

    pub fn fixed_list(&self, uses: &[&str], defs: &[&str]) -> Vec<RegisterOperandConstraint> {
        uses.iter()
            .enumerate()
            .map(|(index, name)| self.fixed(index as u16, RegisterOperandAccess::Use, name))
            .chain(defs.iter().enumerate().map(|(index, name)| {
                self.fixed(
                    (uses.len() + index) as u16,
                    RegisterOperandAccess::Def,
                    name,
                )
            }))
            .collect()
    }

    pub fn convention(&self, name: &str) -> &'model crate::PreservationConvention {
        self.physical.convention_named(name).unwrap_or_else(|| {
            panic!(
                "validated {:?} model must define {name}",
                self.physical.architecture
            )
        })
    }

    // Excludes implicit control defs and explicit `Def` return-register write units
    // from `caller_saved` so catalog validation never sees a unit both defined and clobbered.
    pub fn call_clobbers(
        &self,
        convention: &crate::PreservationConvention,
        control_defs: &[RegisterUnitId],
        defs: &[&str],
    ) -> Vec<RegisterUnitId> {
        let def_write_units: Vec<&[RegisterUnitId]> = defs
            .iter()
            .map(|name| self.view(name).write_units.as_slice())
            .collect();
        convention
            .caller_saved
            .iter()
            .copied()
            .filter(|unit| {
                !control_defs.contains(unit)
                    && !def_write_units
                        .iter()
                        .any(|write_units| write_units.contains(unit))
            })
            .collect()
    }

    pub fn row(
        key: RegisterConstraintKey,
        operands: Vec<RegisterOperandConstraint>,
        implicit_uses: Vec<RegisterUnitId>,
        implicit_defs: Vec<RegisterUnitId>,
        clobbers: Vec<RegisterUnitId>,
    ) -> RegisterInstructionConstraint {
        RegisterInstructionConstraint {
            id: RegisterConstraintId(0),
            key,
            operands,
            implicit_uses,
            implicit_defs,
            clobbers,
        }
    }
}

pub fn finalize_register_constraints(constraints: &mut [RegisterInstructionConstraint]) {
    if !constraints.is_sorted_by_key(|constraint| constraint.key) {
        constraints.sort_by_key(|constraint| constraint.key);
    }
    for (index, constraint) in constraints.iter_mut().enumerate() {
        constraint.id =
            RegisterConstraintId(u16::try_from(index).expect("constraint roster fits u16"));
    }
}

/// Resumes scanning `constraints` from `*cursor` before wrapping to the prefix,
/// keeping ordered batch lookups linear without allocating a lookup map.
pub fn find_constraint_index_cursor(
    constraints: &[RegisterInstructionConstraint],
    cursor: &mut usize,
    key: RegisterConstraintKey,
) -> Option<usize> {
    let position = constraints[*cursor..]
        .iter()
        .position(|row| row.key == key)
        .map(|offset| *cursor + offset)
        .or_else(|| constraints[..*cursor].iter().position(|row| row.key == key))?;
    *cursor = position + 1;
    Some(position)
}

pub fn find_constraint_indices_cursor(
    constraints: &[RegisterInstructionConstraint],
    keys: &[RegisterConstraintKey],
) -> Option<Vec<usize>> {
    let mut indices = Vec::with_capacity(keys.len());
    let mut cursor = 0usize;
    for &key in keys {
        indices.push(find_constraint_index_cursor(constraints, &mut cursor, key)?);
    }
    Some(indices)
}

#[macro_export]
macro_rules! isa_instruction_keys {
    (@assign $rows:ident, $name:ident) => {};
    (@assign $rows:ident, $name:ident => $field:ident) => {
        $rows.$field = Some($name);
    };
    (@assign $rows:ident, $name:ident => [$($field:ident),+ $(,)?]) => {
        $($rows.$field = Some($name);)+
    };
    (
        roster: $roster:ident,
        apply_optional: $apply_optional:ident,
        external: [ $($external:ident),+ $(,)? ],
        instructions: {
            $($name:ident = $id:literal $(=> $mapping:tt)?),+ $(,)?
        }
    ) => {
        $(pub const $name: $crate::RegisterConstraintKey =
            $crate::RegisterConstraintKey::instruction($id);)+

        pub const $roster: [$crate::RegisterConstraintKey;
            [ $($external,)+ $($name,)+ ].len()
        ] = [ $($external,)+ $($name,)+ ];

        pub(crate) fn $apply_optional(
            rows: &mut $crate::TargetRegisterEnvironmentConstraintKeys,
        ) {
            $($crate::isa_instruction_keys!(@assign rows, $name $(=> $mapping)?);)+
        }
    };
}

#[macro_export]
macro_rules! isa_register_constraint_catalog_plumbing {
    (
        error: $error:ident,
        semantic_variant: $semantic_variant:ident,
        label: $label:literal,
        architecture: $architecture:expr,
        validated_model: $validated_model:path,
        canonical_identity: $canonical_identity:path,
        build: $build:path,
        prepare: $prepare:ident,
        canonical: $canonical:ident,
        validate: $validate:ident,
        catalog_for: $catalog_for:ident $(,)?
    ) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub enum $error {
            PhysicalModelArchitectureMismatch,
            NonCanonicalPhysicalModel,
            Structural($crate::RegisterConstraintCatalogValidationError),
            $semantic_variant($crate::RegisterConstraintKey),
        }

        impl std::fmt::Display for $error {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(
                    formatter,
                    "invalid {} register constraint catalog: {:?}",
                    $label, self
                )
            }
        }

        impl std::error::Error for $error {}

        fn check_canonical_catalog_model(
            model: &$crate::ValidatedPhysicalRegisterModel,
        ) -> Result<(), $error> {
            if model.model().architecture != $architecture {
                return Err($error::PhysicalModelArchitectureMismatch);
            }
            if model.identity() != $canonical_identity() {
                return Err($error::NonCanonicalPhysicalModel);
            }
            Ok(())
        }

        pub fn $prepare(
            model: &$crate::ValidatedPhysicalRegisterModel,
        ) -> Result<$crate::PreparedRegisterConstraintCatalog, $error> {
            check_canonical_catalog_model(model)?;
            Ok($canonical().clone())
        }

        pub(crate) fn $canonical() -> &'static $crate::PreparedRegisterConstraintCatalog {
            static CANONICAL: std::sync::OnceLock<$crate::PreparedRegisterConstraintCatalog> =
                std::sync::OnceLock::new();
            CANONICAL.get_or_init(|| {
                $crate::produce_register_constraint_catalog($validated_model(), $build)
            })
        }

        pub fn $validate(
            catalog: $crate::RegisterConstraintCatalog,
            model: &$crate::ValidatedPhysicalRegisterModel,
        ) -> Result<$crate::PreparedRegisterConstraintCatalog, $error> {
            check_canonical_catalog_model(model)?;
            let validated = $crate::validate_register_constraint_catalog(catalog, model)
                .map_err($error::Structural)?;
            let canonical = $catalog_for(model);
            if let Some(key) = $crate::canonical_row_mismatch(validated.catalog(), &canonical) {
                return Err($error::$semantic_variant(key));
            }
            Ok(validated)
        }

        pub fn $catalog_for(
            model: &$crate::ValidatedPhysicalRegisterModel,
        ) -> std::borrow::Cow<'static, $crate::RegisterConstraintCatalog> {
            if model.identity() == $canonical_identity() {
                std::borrow::Cow::Borrowed($canonical().catalog())
            } else {
                std::borrow::Cow::Owned($build(model))
            }
        }
    };
}

#[macro_export]
macro_rules! push_constraint_row_groups {
    (@keys [$($key:expr),+ $(,)?]) => { &[$($key),+] };
    (@keys $keys:expr) => { $keys };
    (@opt_units $builder:expr,) => { Vec::new() };
    (@opt_units $builder:expr, [$($unit:literal),* $(,)?]) => { $builder.units(&[$($unit),*]) };
    (@opt_units $builder:expr, $units:expr) => { $builder.units($units) };
    (
        $out:expr, $builder:expr, $role_operands:path;
        $(
            $keys:tt => $roles:tt
            $(, uses $uses:tt)?
            $(, defs $defs:tt)?
            $(, clobbers $clobbers:tt)?
            ;
        )+
    ) => {{
        $(
            let keys: &[$crate::RegisterConstraintKey] =
                $crate::push_constraint_row_groups!(@keys $keys);
            let operands = $role_operands(&$roles);
            let implicit_uses =
                $crate::push_constraint_row_groups!(@opt_units $builder, $($uses)?);
            let implicit_defs =
                $crate::push_constraint_row_groups!(@opt_units $builder, $($defs)?);
            let clobbers =
                $crate::push_constraint_row_groups!(@opt_units $builder, $($clobbers)?);
            for &key in keys {
                $out.push($crate::ConstraintCatalogBuilder::row(
                    key,
                    operands.clone(),
                    implicit_uses.clone(),
                    implicit_defs.clone(),
                    clobbers.clone(),
                ));
            }
        )+
    }};
}
