// Maps an x86-64 `NativeTarget` to its ABI and caches the full
// `SelectedConstraintKeys` table used by instruction selection.

use crate::register_model::*;
use register_model::TargetRegisterEnvironmentConstraintKeys;
use selected_instructions::SelectedConstraintKeys;
use target::{Architecture, NativeTarget, ObjectFormat};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86_64SelectedAbi {
    SystemV,
    Microsoft,
}

pub fn x86_64_selected_abi(target: NativeTarget) -> Option<X86_64SelectedAbi> {
    match (target.architecture, target.object_format) {
        (Architecture::X86_64, ObjectFormat::Elf | ObjectFormat::MachO) => {
            Some(X86_64SelectedAbi::SystemV)
        }
        (Architecture::X86_64, ObjectFormat::Coff) => Some(X86_64SelectedAbi::Microsoft),
        (Architecture::Aarch64, _)
        | (_, ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape)
        | (
            Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha
            | Architecture::Riscv64,
            _,
        ) => None,
    }
}

/// A call must search just one ABI bank, even when two rows have the same
/// fixed operands (e.g. no arguments) but different clobbers.
pub fn x86_64_call_bank(abi: X86_64SelectedAbi) -> &'static SelectedConstraintKeys {
    static BANKS: [std::sync::OnceLock<SelectedConstraintKeys>; 2] =
        [const { std::sync::OnceLock::new() }; 2];
    BANKS[usize::from(abi == X86_64SelectedAbi::Microsoft)]
        .get_or_init(|| build_x86_64_selected_constraint_keys(abi, false, false))
}

pub fn x86_64_selected_constraint_keys(target: NativeTarget) -> Option<SelectedConstraintKeys> {
    let abi = x86_64_selected_abi(target)?;
    let is_elf = target.object_format == ObjectFormat::Elf;
    let is_hosted = crate::hosted_syscall_target(target);
    // Cache all 8 combinations of `(microsoft_abi, is_elf, is_hosted)` once per
    // process so instruction selection avoids rebuilding this table per compile.
    let slot = (usize::from(abi == X86_64SelectedAbi::Microsoft) << 2)
        | (usize::from(is_elf) << 1)
        | usize::from(is_hosted);
    static CACHE: [std::sync::OnceLock<SelectedConstraintKeys>; 8] =
        [const { std::sync::OnceLock::new() }; 8];
    Some(
        CACHE[slot]
            .get_or_init(|| {
                let mut keys = build_x86_64_selected_constraint_keys(abi, is_elf, is_hosted);
                if abi == X86_64SelectedAbi::Microsoft {
                    // The effect catalog must cover both sets of ordinary calls.
                    // Foreign calls and process entry only use the native bank.
                    let private = x86_64_call_bank(X86_64SelectedAbi::SystemV);
                    keys.call_unit.extend_from_slice(&private.call_unit);
                    keys.call_unit_mixed
                        .extend_from_slice(&private.call_unit_mixed);
                    keys.call_scalar.extend_from_slice(&private.call_scalar);
                    keys.call_aggregate
                        .extend_from_slice(&private.call_aggregate);
                    keys.return_aggregate
                        .extend_from_slice(&private.return_aggregate);
                    keys.invoke_no_normal = keys.ordinary_call_constraints();
                }
                keys
            })
            .clone(),
    )
}

fn build_x86_64_selected_constraint_keys(
    abi: X86_64SelectedAbi,
    is_elf: bool,
    is_hosted: bool,
) -> SelectedConstraintKeys {
    let microsoft = abi == X86_64SelectedAbi::Microsoft;
    let return_i64 = match abi {
        X86_64SelectedAbi::SystemV => X86_64_SYSTEM_V_RETURN,
        X86_64SelectedAbi::Microsoft => X86_64_MICROSOFT_RETURN,
    };
    let return_unit = match abi {
        X86_64SelectedAbi::SystemV => X86_64_SYSTEM_V_RETURN_UNIT,
        X86_64SelectedAbi::Microsoft => X86_64_MICROSOFT_RETURN_UNIT,
    };
    {
        let rows = TargetRegisterEnvironmentConstraintKeys {
            port_write: Some(crate::X86_64_PORT_WRITE),
            system_register_read: Some(crate::X86_64_FLAGS_SNAPSHOT),
            system_register_write: Some(crate::X86_64_FLAGS_RESTORE),
            global_descriptor_table: Some(crate::X86_64_GLOBAL_DESCRIPTOR_TABLE),
            fx_state_save: Some(crate::X86_64_FX_STATE_SAVE),
            fx_state_restore: Some(crate::X86_64_FX_STATE_RESTORE),
            privilege_interrupt_return: Some(crate::X86_64_PRIVILEGE_INTERRUPT_RETURN),
            privilege_interrupt_return_full_context: Some(
                crate::X86_64_PRIVILEGE_INTERRUPT_RETURN_FULL_CONTEXT,
            ),
            privilege_system_return: Some(crate::X86_64_PRIVILEGE_SYSTEM_RETURN),
            privilege_system_return_full_context: Some(
                crate::X86_64_PRIVILEGE_SYSTEM_RETURN_FULL_CONTEXT,
            ),
            task_register_activate: Some(crate::X86_64_TASK_REGISTER_ACTIVATE),
            task_register_read: Some(crate::X86_64_TASK_REGISTER_READ),
            installed_interrupt_cpu_check: Some(crate::X86_64_INSTALLED_INTERRUPT_CPU_CHECK),
            installed_interrupt_task_commit: Some(crate::X86_64_INSTALLED_INTERRUPT_TASK_COMMIT),
            installed_interrupt_table_publication: Some(
                crate::X86_64_INSTALLED_INTERRUPT_TABLE_PUBLICATION,
            ),
            code_segment_reload: Some(crate::X86_64_CODE_SEGMENT_RELOAD),
            data_segment_reload: Some(crate::X86_64_DATA_SEGMENT_RELOAD),
            segment_selector_read: Some(crate::X86_64_SEGMENT_SELECTOR_READ),
            control_register_read: Some(crate::X86_64_CONTROL_REGISTER_READ),
            control_register_write: Some(crate::X86_64_CONTROL_REGISTER_WRITE),
            port_register_read: Some(crate::X86_64_PORT_REGISTER_READ),
            port_register_write: Some(crate::X86_64_PORT_REGISTER_WRITE),
            model_specific_read: Some(crate::X86_64_MODEL_SPECIFIC_READ),
            model_specific_write: Some(crate::X86_64_MODEL_SPECIFIC_WRITE),
            processor_halt: Some(crate::X86_64_PROCESSOR_HALT),
            swap_gs_base: Some(crate::X86_64_SWAP_GS_BASE),
            cpu_feature_probe: Some(crate::X86_64_CPU_FEATURE_PROBE),
            time_stamp_counter_read: Some(crate::X86_64_TIME_STAMP_COUNTER_READ),
            software_interrupt: Some(crate::X86_64_SOFTWARE_INTERRUPT),
            interrupt_control: Some(crate::X86_64_INTERRUPT_CONTROL),
            prefetch_read: Some(crate::X86_64_PREFETCH_READ),
            cpu_pause: Some(crate::X86_64_CPU_PAUSE),
            memory_fence: Some(crate::X86_64_MEMORY_FENCE),
            atomic_fence: Some(crate::X86_64_ATOMIC_FENCE),
            access_read: Some(crate::X86_64_ACCESSOR_READ),
            access_write: Some(crate::X86_64_ACCESSOR_WRITE),
            atomic_load: Some(crate::X86_64_ATOMIC_LOAD),
            atomic_store: Some(crate::X86_64_ATOMIC_STORE),
            atomic_update: Some(crate::X86_64_ATOMIC_UPDATE),
            atomic_bitwise_update: Some(crate::X86_64_ATOMIC_BITWISE_UPDATE),
            atomic_compare_exchange: Some(crate::X86_64_ATOMIC_COMPARE_EXCHANGE),
            atomic_compare_exchange_once: Some(crate::X86_64_ATOMIC_COMPARE_EXCHANGE_ONCE),
            atomic_compare_exchange_wide: Some(crate::X86_64_ATOMIC_COMPARE_EXCHANGE_WIDE),
            crash: crate::X86_64_CRASH,
            privileged_crash: Some(crate::X86_64_PRIVILEGED_CRASH),
            load_packed: Some(crate::X86_64_LOAD_PACKED),
            store_packed: Some(crate::X86_64_STORE_PACKED),
            call_aggregate: match abi {
                X86_64SelectedAbi::SystemV => {
                    crate::register_model::x86_64_system_v_aggregate_call_keys()
                        .into_iter()
                        .chain(crate::x86_64_system_v_mixed_aggregate_call_keys())
                        .chain(crate::x86_64_indirect_aggregate_call_keys(false))
                        .chain(crate::x86_64_system_v_vector128_aggregate_call_keys())
                        .collect()
                }
                X86_64SelectedAbi::Microsoft => {
                    crate::register_model::x86_64_microsoft_aggregate_call_keys()
                        .into_iter()
                        .chain(crate::x86_64_microsoft_mixed_aggregate_call_keys())
                        .chain(crate::x86_64_indirect_aggregate_call_keys(true))
                        .collect()
                }
            },
            return_aggregate: match abi {
                X86_64SelectedAbi::SystemV => {
                    crate::register_model::x86_64_system_v_aggregate_return_keys()
                        .into_iter()
                        .chain(std::iter::once(
                            crate::x86_64_system_v_vector128_return_key(),
                        ))
                        .collect()
                }
                X86_64SelectedAbi::Microsoft => {
                    crate::register_model::x86_64_microsoft_aggregate_return_keys()
                }
            },
            hosted_exit_process_i32: is_hosted.then_some(crate::X86_64_HOSTED_EXIT_PROCESS_I32),
            hosted_write_byte_i32: is_hosted.then_some(crate::X86_64_HOSTED_WRITE_BYTE_I32),
            load64: Some(crate::X86_64_LOAD64),
            load8: Some(crate::X86_64_LOAD8),
            load16: Some(crate::X86_64_LOAD16),
            load32: Some(crate::X86_64_LOAD32),
            load8_indexed: Some(crate::X86_64_LOAD8_INDEXED),
            scaled_indexed_load: Some(crate::X86_64_SCALED_INDEXED_LOAD),
            packed_add_i16x8: Some(crate::X86_64_PACKED_ADD_I16X8),
            packed_sub_i16x8: Some(crate::X86_64_PACKED_SUB_I16X8),
            packed_shuffle_i16x8: Some(crate::X86_64_PACKED_SHUFFLE_I16X8),
            packed_shuffle_general_i16x8: Some(crate::X86_64_PACKED_SHUFFLE_GENERAL_I16X8),
            packed_shift_right_i16x8: Some(crate::X86_64_PACKED_SHIFT_RIGHT_I16X8),
            packed_widen_u8x8_to_i16x8: Some(crate::X86_64_PACKED_WIDEN_U8X8_TO_I16X8),
            packed_narrow_i16x8_to_u8x8_saturating: Some(
                crate::X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
            ),
            packed_load_i16x4_zero_extend: Some(crate::X86_64_PACKED_LOAD_I16X4_ZERO_EXTEND),
            packed_widen_u8x4_to_i16x8: Some(crate::X86_64_PACKED_WIDEN_U8X4_TO_I16X8),
            packed_narrow_i16x8_to_u8x4_saturating: Some(
                crate::X86_64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING,
            ),
            packed_load_128: Some(crate::X86_64_PACKED_LOAD_128),
            packed_store_128: Some(crate::X86_64_PACKED_STORE_128),
            packed_load_64_zero_extend: Some(crate::X86_64_PACKED_LOAD_64_ZERO_EXTEND),
            packed_store_64: Some(crate::X86_64_PACKED_STORE_64),
            packed_load_32_zero_extend: Some(crate::X86_64_PACKED_LOAD_32_ZERO_EXTEND),
            packed_store_32: Some(crate::X86_64_PACKED_STORE_32),
            packed_materialize_zero: Some(crate::X86_64_PACKED_MATERIALIZE_ZERO),
            packed_from_gpr64_zero_extend: Some(crate::X86_64_PACKED_FROM_GPR64_ZERO_EXTEND),
            packed_broadcast_gpr: Some(crate::X86_64_PACKED_BROADCAST_GPR),
            packed_to_gpr64: Some(crate::X86_64_PACKED_TO_GPR64),
            packed_high_to_gpr64: Some(crate::X86_64_PACKED_HIGH_TO_GPR64),
            packed_movemask_u8x16_reg: Some(crate::X86_64_PACKED_MOVEMASK_U8X16_REG),
            packed_movemask_u8x32_reg: Some(crate::X86_64_PACKED_MOVEMASK_U8X32_REG),
            count_ones_u64: Some(crate::X86_64_COUNT_ONES_U64),
            count_ones_u32: Some(crate::X86_64_COUNT_ONES_U32),
            packed_movemask_u32x4_reg: Some(crate::X86_64_PACKED_MOVEMASK_U32X4_REG),
            packed_movemask_u64x2_reg: Some(crate::X86_64_PACKED_MOVEMASK_U64X2_REG),
            float64_to_vector128: None,
            vector128_to_float64: None,
            materialize_scalar_float_immediate: Some(
                crate::X86_64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE,
            ),
            packed_from_gpr64_pair: Some(crate::X86_64_PACKED_FROM_GPR64_PAIR),
            packed_add_i16x8_reg: Some(crate::X86_64_PACKED_ADD_I16X8_REG),
            packed_sub_i16x8_reg: Some(crate::X86_64_PACKED_SUB_I16X8_REG),
            packed_shift_right_i16x8_reg: Some(crate::X86_64_PACKED_SHIFT_RIGHT_I16X8_REG),
            packed_shuffle_i16x8_reg: Some(crate::X86_64_PACKED_SHUFFLE_I16X8_REG),
            packed_widen_u8x8_to_i16x8_reg: Some(crate::X86_64_PACKED_WIDEN_U8X8_TO_I16X8_REG),
            packed_widen_high_u8x16_to_i16x8_reg: None,
            packed_narrow_i16x8_to_u8x8_saturating_reg: Some(
                crate::X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
            ),
            packed_add_u8x16: Some(crate::X86_64_PACKED_ADD_U8X16),
            packed_min_i16x8: Some(crate::X86_64_PACKED_MIN_I16X8),
            packed_cmpgt_i16x8: Some(crate::X86_64_PACKED_CMPGT_I16X8),
            packed_bit_and_i16x8: Some(crate::X86_64_PACKED_BIT_AND_I16X8),
            packed_bit_andnot_i16x8: Some(crate::X86_64_PACKED_BIT_ANDNOT_I16X8),
            packed_abs_i16x8: Some(crate::X86_64_PACKED_ABS_I16X8),
            packed_abs_i8x16: Some(crate::X86_64_PACKED_ABS_I8X16),
            packed_abs_i32x4: Some(crate::X86_64_PACKED_ABS_I32X4),
            packed_sqrt_f32x4: Some(crate::X86_64_PACKED_SQRT_F32X4),
            packed_sqrt_f64x2: Some(crate::X86_64_PACKED_SQRT_F64X2),
            packed_convert_i32x4_to_f32x4: Some(crate::X86_64_PACKED_CONVERT_I32X4_TO_F32X4),
            packed_convert_f32x4_to_i32x4_saturating: Some(
                crate::X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING,
            ),
            packed_shift_left_i16x8: Some(crate::X86_64_PACKED_SHIFT_LEFT_I16X8),
            packed_shift_right_logical_i16x8: Some(crate::X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8),
            packed_shift_left_u64x2: Some(crate::X86_64_PACKED_SHIFT_LEFT_U64X2),
            packed_shift_right_logical_u64x2: Some(crate::X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2),
            packed_shift_left_bytes_u8x16: Some(crate::X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16),
            packed_shift_right_bytes_u8x16: Some(crate::X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16),
            packed_shuffle_u32x4: Some(crate::X86_64_PACKED_SHUFFLE_U32X4),
            packed_add_u32x4: Some(crate::X86_64_PACKED_ADD_U32X4),
            packed_udot_u8x16_to_u32x4: Some(crate::X86_64_PACKED_UDOT_U8X16_TO_U32X4),
            packed_bit_xor_u64x2: Some(crate::X86_64_PACKED_BIT_XOR_U64X2),
            packed_clmul_step_u64x2: Some(crate::X86_64_PACKED_CLMUL_STEP_U64X2),
            packed_aes_encrypt_round: Some(crate::X86_64_PACKED_AES_ENCRYPT_ROUND),
            packed_aes_encrypt_last_round: Some(crate::X86_64_PACKED_AES_ENCRYPT_LAST_ROUND),
            packed_aes_decrypt_round: Some(crate::X86_64_PACKED_AES_DECRYPT_ROUND),
            packed_aes_decrypt_last_round: Some(crate::X86_64_PACKED_AES_DECRYPT_LAST_ROUND),
            packed_sha256_message1: Some(crate::X86_64_PACKED_SHA256_MESSAGE1),
            packed_sha256_message2: Some(crate::X86_64_PACKED_SHA256_MESSAGE2),
            packed_sha256_rounds2: Some(crate::X86_64_PACKED_SHA256_ROUNDS2),
            packed_add_f32x4: Some(crate::X86_64_PACKED_ADD_F32X4),
            packed_add_f32x16: Some(crate::X86_64_PACKED_ADD_F32X16),
            packed_sub_f32x4: Some(crate::X86_64_PACKED_SUB_F32X4),
            packed_mul_f32x4: Some(crate::X86_64_PACKED_MUL_F32X4),
            packed_mul_f32x16: Some(crate::X86_64_PACKED_MUL_F32X16),
            packed_fma_f32x4: Some(crate::X86_64_PACKED_FMA_F32X4),
            packed_usdot_add_u8_i8x64_to_i32x16: Some(
                crate::X86_64_PACKED_USDOT_ADD_U8_I8X64_TO_I32X16,
            ),
            packed_fma_f32x16: Some(crate::X86_64_PACKED_FMA_F32X16),
            packed_fma_f64x2: Some(crate::X86_64_PACKED_FMA_F64X2),
            packed_table_lookup_2_u8x16: Some(crate::X86_64_PACKED_TABLE_LOOKUP_2_U8X16),
            packed_abs_diff_i16x8: Some(crate::X86_64_PACKED_ABS_DIFF_I16X8),
            packed_mul_i16x8: Some(crate::X86_64_PACKED_MUL_I16X8),
            packed_tbl_u8x16: Some(crate::X86_64_PACKED_TBL_U8X16),
            packed_align_right_bytes_u8x16: Some(crate::X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16),
            packed_bit_or_u8x16: Some(crate::X86_64_PACKED_BIT_OR_U8X16),
            packed_mul_i32x4: Some(crate::X86_64_PACKED_MUL_I32X4),
            packed_shift_right_i32x4: Some(crate::X86_64_PACKED_SHIFT_RIGHT_I32X4),
            packed_widen_i16x4_to_i32x4: Some(crate::X86_64_PACKED_WIDEN_I16X4_TO_I32X4),
            packed_narrow_i32x4_to_i16x4_saturating: Some(
                crate::X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
            ),
            packed_sub_i32x4: Some(crate::X86_64_PACKED_SUB_I32X4),
            packed_pack_i32x4_pair_to_i16x8_saturating: Some(
                crate::X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
            ),
            packed_deinterleave3_u8x16: Some(crate::X86_64_PACKED_DEINTERLEAVE3_U8X16),
            packed_interleave3_u8x16: Some(crate::X86_64_PACKED_INTERLEAVE3_U8X16),
            packed_concat_u8x8: Some(crate::X86_64_PACKED_CONCAT_U8X8),
            packed_deinterleave4_u8x16: Some(crate::X86_64_PACKED_DEINTERLEAVE4_U8X16),
            packed_narrow_pair_i16x8_to_u8x16_saturating: Some(
                crate::X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
            ),
            packed_interleave4_u8x16: Some(crate::X86_64_PACKED_INTERLEAVE4_U8X16),
            packed_interleave4_u8x8: Some(crate::X86_64_PACKED_INTERLEAVE4_U8X8),
            packed_widen_dup_u8x4_to_i16x8: Some(crate::X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8),
            packed_rounding_shift_right_i32x4: Some(
                crate::X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4,
            ),
            packed_widen_low_i16x8_to_i32x4: Some(crate::X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4),
            packed_widen_high_i16x8_to_i32x4: Some(crate::X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4),
            packed_cmpeq_u8x16: Some(crate::X86_64_PACKED_CMPEQ_U8X16),
            packed_cmpgt_i8x16: Some(crate::X86_64_PACKED_CMPGT_I8X16),
            packed_bit_and_u8x16: Some(crate::X86_64_PACKED_BIT_AND_U8X16),
            packed_movemask_u8x16: Some(crate::X86_64_PACKED_MOVEMASK_U8X16),
            packed_movemask_u32x4: Some(crate::X86_64_PACKED_MOVEMASK_U32X4),
            packed_movemask_u64x2: Some(crate::X86_64_PACKED_MOVEMASK_U64X2),
            packed_shift_left_u32x4: Some(crate::X86_64_PACKED_SHIFT_LEFT_U32X4),
            packed_shift_right_logical_u32x4: Some(crate::X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4),
            packed_bit_and_u32x4: Some(crate::X86_64_PACKED_BIT_AND_U32X4),
            packed_bit_andnot_u32x4: Some(crate::X86_64_PACKED_BIT_ANDNOT_U32X4),
            packed_bit_xor_u32x4: Some(crate::X86_64_PACKED_BIT_XOR_U32X4),
            packed_bit_or_u32x4: Some(crate::X86_64_PACKED_BIT_OR_U32X4),
            packed_sub_u8x16: Some(crate::X86_64_PACKED_SUB_U8X16),
            packed_min_u8x16: Some(crate::X86_64_PACKED_MIN_U8X16),
            packed_max_u8x16: Some(crate::X86_64_PACKED_MAX_U8X16),
            packed_cmpeq_u32x4: Some(crate::X86_64_PACKED_CMPEQ_U32X4),
            packed_cmpgt_i32x4: Some(crate::X86_64_PACKED_CMPGT_I32X4),
            packed_div_f32x4: Some(crate::X86_64_PACKED_DIV_F32X4),
            packed_add_f64x2: Some(crate::X86_64_PACKED_ADD_F64X2),
            packed_sub_f64x2: Some(crate::X86_64_PACKED_SUB_F64X2),
            packed_mul_f64x2: Some(crate::X86_64_PACKED_MUL_F64X2),
            packed_div_f64x2: Some(crate::X86_64_PACKED_DIV_F64X2),
            packed_min_f32x4: Some(crate::X86_64_PACKED_MIN_F32X4),
            packed_max_f32x4: Some(crate::X86_64_PACKED_MAX_F32X4),
            packed_min_f64x2: Some(crate::X86_64_PACKED_MIN_F64X2),
            packed_max_f64x2: Some(crate::X86_64_PACKED_MAX_F64X2),
            packed_neg_f32x4: Some(crate::X86_64_PACKED_NEG_F32X4),
            packed_bit_select_f32x4: Some(crate::X86_64_PACKED_BIT_SELECT_F32X4),
            packed_cmpeq_f32x4: Some(crate::X86_64_PACKED_CMPEQ_F32X4),
            packed_cmplt_f32x4: Some(crate::X86_64_PACKED_CMPLT_F32X4),
            packed_cmple_f32x4: Some(crate::X86_64_PACKED_CMPLE_F32X4),
            packed_cmpeq_f64x2: Some(crate::X86_64_PACKED_CMPEQ_F64X2),
            packed_cmplt_f64x2: Some(crate::X86_64_PACKED_CMPLT_F64X2),
            packed_cmple_f64x2: Some(crate::X86_64_PACKED_CMPLE_F64X2),
            packed_mul_high_i16x8: Some(crate::X86_64_PACKED_MUL_HIGH_I16X8),
            packed_mul_high_round_scale_i16x8: Some(
                crate::X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8,
            ),
            packed_add_u64x2: Some(crate::X86_64_PACKED_ADD_U64X2),
            packed_sub_u64x2: Some(crate::X86_64_PACKED_SUB_U64X2),
            packed_max_i16x8: Some(crate::X86_64_PACKED_MAX_I16X8),
            packed_cmpeq_i16x8: Some(crate::X86_64_PACKED_CMPEQ_I16X8),
            packed_saturating_add_u8x16: Some(crate::X86_64_PACKED_SATURATING_ADD_U8X16),
            packed_saturating_sub_u8x16: Some(crate::X86_64_PACKED_SATURATING_SUB_U8X16),
            packed_saturating_add_i8x16: Some(crate::X86_64_PACKED_SATURATING_ADD_I8X16),
            packed_saturating_sub_i8x16: Some(crate::X86_64_PACKED_SATURATING_SUB_I8X16),
            packed_saturating_add_i16x8: Some(crate::X86_64_PACKED_SATURATING_ADD_I16X8),
            packed_saturating_sub_i16x8: Some(crate::X86_64_PACKED_SATURATING_SUB_I16X8),
            packed_saturating_add_u16x8: Some(crate::X86_64_PACKED_SATURATING_ADD_U16X8),
            packed_saturating_sub_u16x8: Some(crate::X86_64_PACKED_SATURATING_SUB_U16X8),
            packed_min_i8x16: Some(crate::X86_64_PACKED_MIN_I8X16),
            packed_max_i8x16: Some(crate::X86_64_PACKED_MAX_I8X16),
            packed_min_u16x8: Some(crate::X86_64_PACKED_MIN_U16X8),
            packed_max_u16x8: Some(crate::X86_64_PACKED_MAX_U16X8),
            packed_min_i32x4: Some(crate::X86_64_PACKED_MIN_I32X4),
            packed_max_i32x4: Some(crate::X86_64_PACKED_MAX_I32X4),
            packed_min_u32x4: Some(crate::X86_64_PACKED_MIN_U32X4),
            packed_max_u32x4: Some(crate::X86_64_PACKED_MAX_U32X4),
            packed_avg_u8x16: Some(crate::X86_64_PACKED_AVG_U8X16),
            packed_avg_u16x8: Some(crate::X86_64_PACKED_AVG_U16X8),
            packed_mul_high_u16x8: Some(crate::X86_64_PACKED_MUL_HIGH_U16X8),
            packed_mul_add_words_to_i32x4: Some(crate::X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4),
            packed_cmpeq_u64x2: Some(crate::X86_64_PACKED_CMPEQ_U64X2),
            packed_cmpgt_i64x2: Some(crate::X86_64_PACKED_CMPGT_I64X2),
            packed_add_u8x16_reg: Some(crate::X86_64_PACKED_ADD_U8X16_REG),
            packed_min_i16x8_reg: Some(crate::X86_64_PACKED_MIN_I16X8_REG),
            packed_cmpgt_i16x8_reg: Some(crate::X86_64_PACKED_CMPGT_I16X8_REG),
            packed_bit_and_i16x8_reg: Some(crate::X86_64_PACKED_BIT_AND_I16X8_REG),
            packed_bit_andnot_i16x8_reg: Some(crate::X86_64_PACKED_BIT_ANDNOT_I16X8_REG),
            packed_abs_i16x8_reg: Some(crate::X86_64_PACKED_ABS_I16X8_REG),
            packed_abs_i8x16_reg: Some(crate::X86_64_PACKED_ABS_I8X16_REG),
            packed_abs_i32x4_reg: Some(crate::X86_64_PACKED_ABS_I32X4_REG),
            packed_sqrt_f32x4_reg: Some(crate::X86_64_PACKED_SQRT_F32X4_REG),
            packed_sqrt_f64x2_reg: Some(crate::X86_64_PACKED_SQRT_F64X2_REG),
            packed_convert_i32x4_to_f32x4_reg: Some(
                crate::X86_64_PACKED_CONVERT_I32X4_TO_F32X4_REG,
            ),
            packed_convert_f16x4_f32x4_reg: Some(crate::X86_64_PACKED_CONVERT_I32X4_TO_F32X4_REG),
            packed_convert_f32x4_to_i32x4_saturating_reg: Some(
                crate::X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG,
            ),
            packed_shift_left_i16x8_reg: Some(crate::X86_64_PACKED_SHIFT_LEFT_I16X8_REG),
            packed_shift_right_logical_i16x8_reg: Some(
                crate::X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG,
            ),
            packed_shift_left_u64x2_reg: Some(crate::X86_64_PACKED_SHIFT_LEFT_U64X2_REG),
            packed_shift_right_logical_u64x2_reg: Some(
                crate::X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG,
            ),
            packed_shift_left_bytes_u8x16_reg: Some(
                crate::X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG,
            ),
            packed_shift_right_bytes_u8x16_reg: Some(
                crate::X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG,
            ),
            packed_shuffle_u32x4_reg: Some(crate::X86_64_PACKED_SHUFFLE_U32X4_REG),
            packed_add_u32x4_reg: Some(crate::X86_64_PACKED_ADD_U32X4_REG),
            packed_udot_u8x16_to_u32x4_reg: Some(crate::X86_64_PACKED_UDOT_U8X16_TO_U32X4_REG),
            packed_bit_xor_u64x2_reg: Some(crate::X86_64_PACKED_BIT_XOR_U64X2_REG),
            packed_clmul_step_u64x2_reg: Some(crate::X86_64_PACKED_CLMUL_STEP_U64X2_REG),
            packed_clmul_xor_u64x2_reg: Some(crate::X86_64_PACKED_CLMUL_XOR_U64X2_REG),
            packed_add_f32x4_reg: Some(crate::X86_64_PACKED_ADD_F32X4_REG),
            scalar_float_binary_reg: Some(crate::X86_64_SCALAR_FLOAT_BINARY_REG),
            scalar_float_unary_reg: Some(crate::X86_64_SCALAR_FLOAT_UNARY_REG),
            scalar_float_compare_reg: Some(crate::X86_64_SCALAR_FLOAT_COMPARE_REG),
            scalar_float_compare_flags: Some(crate::X86_64_SCALAR_FLOAT_COMPARE_FLAGS),
            select_i64: Some(crate::X86_64_SELECT_I64),
            conditional_compare_i64: None,
            conditional_compare_i64_immediate: None,
            branch_if_zero: None,
            load8_frame: Some(crate::X86_64_LOAD8_FRAME),
            load16_frame: Some(crate::X86_64_LOAD16_FRAME),
            load32_frame: Some(crate::X86_64_LOAD32_FRAME),
            load64_frame: Some(crate::X86_64_LOAD64_FRAME),
            store8_frame: Some(crate::X86_64_STORE8_FRAME),
            store16_frame: Some(crate::X86_64_STORE16_FRAME),
            store32_frame: Some(crate::X86_64_STORE32_FRAME),
            packed_load_256_frame: Some(crate::X86_64_PACKED_LOAD_256_FRAME),
            packed_load_512_frame: Some(crate::X86_64_PACKED_LOAD_512_FRAME),
            packed_load_128_frame: Some(crate::X86_64_PACKED_LOAD_128_FRAME),
            packed_store_256_frame: Some(crate::X86_64_PACKED_STORE_256_FRAME),
            packed_store_512_frame: Some(crate::X86_64_PACKED_STORE_512_FRAME),
            packed_store_128_frame: Some(crate::X86_64_PACKED_STORE_128_FRAME),
            packed_load_128_frame_pair: None,
            packed_store_128_frame_pair: None,
            packed_dot_add_u8x16_to_u32x4: Some(crate::X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4),
            packed_dot_add_u8x16_to_u32x4_reg: Some(
                crate::X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG,
            ),
            packed_usdot_add_u8_i8x16_to_i32x4: Some(crate::X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4),
            packed_usdot_add_u8_i8x16_to_i32x4_reg: Some(
                crate::X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG,
            ),
            load_float64_frame: Some(crate::X86_64_LOAD_FLOAT64_FRAME),
            store_float64_frame: Some(crate::X86_64_STORE_FLOAT64_FRAME),
            packed_load32_indexed: Some(crate::X86_64_PACKED_LOAD32_INDEXED),
            packed_load64_zero_extend_indexed: Some(crate::X86_64_PACKED_LOAD32_INDEXED),
            packed_store32_indexed: Some(crate::X86_64_PACKED_STORE32_INDEXED),
            packed_store64_indexed: Some(crate::X86_64_PACKED_STORE32_INDEXED),
            load64_pair: None,
            store64_pair: None,
            packed_load128_pair: None,
            packed_store128_pair: None,
            packed_store_128_streaming: None,
            multiply_i64_immediate: Some(crate::X86_64_EXTEND_INTEGER_WORD),
            multiply_add_i64: None,
            vzeroupper: Some(crate::X86_64_VZEROUPPER),
            packed_load_512: Some(crate::X86_64_PACKED_LOAD_512),
            packed_load_256: Some(crate::X86_64_PACKED_LOAD_256),
            packed_store_512: Some(crate::X86_64_PACKED_STORE_512),
            packed_store_256: Some(crate::X86_64_PACKED_STORE_256),
            packed_load_256_indexed: Some(crate::X86_64_PACKED_LOAD_256_INDEXED),
            packed_store_256_indexed: Some(crate::X86_64_PACKED_STORE_256_INDEXED),
            packed_materialize_zero_256: Some(crate::X86_64_PACKED_MATERIALIZE_ZERO_256),
            packed_materialize_zero_512: Some(crate::X86_64_PACKED_MATERIALIZE_ZERO_512),
            packed_copy_512_reg: Some(crate::X86_64_PACKED_COPY_512_REG),
            packed_insert_high_256_of_512_reg: Some(
                crate::X86_64_PACKED_INSERT_HIGH_256_OF_512_REG,
            ),
            packed_extract_256_of_512_reg: Some(crate::X86_64_PACKED_EXTRACT_256_OF_512_REG),
            packed_widen_u8x32_to_i16x32_reg: Some(crate::X86_64_PACKED_WIDEN_U8X32_TO_I16X32_REG),
            packed_copy_256_reg: Some(crate::X86_64_PACKED_COPY_256_REG),
            packed_splat_f32x8_reg: Some(crate::X86_64_PACKED_SPLAT_F32X8_REG),
            packed_add_f32x8_reg: Some(crate::X86_64_PACKED_ADD_F32X8_REG),
            packed_sub_f32x8_reg: Some(crate::X86_64_PACKED_SUB_F32X8_REG),
            packed_mul_f32x8_reg: Some(crate::X86_64_PACKED_MUL_F32X8_REG),
            packed_fma_f32x8_reg: Some(crate::X86_64_PACKED_FMA_F32X8_REG),
            packed_sdot_add_i8x32_to_i32x8_reg: Some(
                crate::X86_64_PACKED_SDOT_ADD_I8X32_TO_I32X8_REG,
            ),
            packed_avx_vnni_dot_add_u8_i8x32_reg: Some(
                crate::X86_64_PACKED_AVX_VNNI_DOT_ADD_U8_I8X32_REG,
            ),
            packed_usdot_add_u8_i8x32_to_i32x8_reg: Some(
                crate::X86_64_PACKED_USDOT_ADD_U8_I8X32_TO_I32X8_REG,
            ),
            packed_convert_f16x8_to_f32x8_reg: Some(
                crate::X86_64_PACKED_CONVERT_F16X8_TO_F32X8_REG,
            ),
            packed_convert_f32x8_to_f16x8_reg: Some(
                crate::X86_64_PACKED_CONVERT_F32X8_TO_F16X8_REG,
            ),
            packed_hsum_f32x8_to_f32_reg: Some(crate::X86_64_PACKED_HSUM_F32X8_TO_F32_REG),
            packed_binary_256_clobber_ymm0_3_reg: Some(
                crate::X86_64_PACKED_BINARY_256_CLOBBER_YMM0_3_REG,
            ),
            packed_unary_256_clobber_ymm0_3_reg: Some(
                crate::X86_64_PACKED_UNARY_256_CLOBBER_YMM0_3_REG,
            ),
            packed_insert_high_128_of_256_reg: Some(
                crate::X86_64_PACKED_INSERT_HIGH_128_OF_256_REG,
            ),
            packed_sub_f32x4_reg: Some(crate::X86_64_PACKED_SUB_F32X4_REG),
            packed_mul_f32x4_reg: Some(crate::X86_64_PACKED_MUL_F32X4_REG),
            packed_fma_f32x4_reg: Some(crate::X86_64_PACKED_FMA_F32X4_REG),
            packed_mul_add_i16x8_reg: Some(crate::X86_64_PACKED_MUL_ADD_I16X8_REG),
            packed_widen_mul_add_i16x4_to_i32x4_reg: None,
            packed_widen_mul_add_high_u8x16_to_u16x8_reg: None,
            packed_fma_f64x2_reg: Some(crate::X86_64_PACKED_FMA_F64X2_REG),
            packed_table_lookup_2_u8x16_reg: Some(crate::X86_64_PACKED_TABLE_LOOKUP_2_U8X16_REG),
            packed_abs_diff_i16x8_reg: Some(crate::X86_64_PACKED_ABS_DIFF_I16X8_REG),
            packed_difference_reg: None,
            packed_widen_mul_i16x4_to_i32x4_reg: None,
            packed_widen_mul_high_u8x16_to_u16x8_reg: None,
            packed_bit_select_i16x8_reg: Some(crate::X86_64_PACKED_BIT_SELECT_I16X8_REG),
            packed_mul_i16x8_reg: Some(crate::X86_64_PACKED_MUL_I16X8_REG),
            packed_tbl_u8x16_reg: Some(crate::X86_64_PACKED_TBL_U8X16_REG),
            packed_sanitize_tbl_indices_u8x16_reg: Some(
                crate::X86_64_PACKED_SANITIZE_TBL_INDICES_U8X16_REG,
            ),
            packed_tbl_u8x16_raw_reg: Some(crate::X86_64_PACKED_TBL_U8X16_RAW_REG),
            packed_align_right_bytes_u8x16_reg: Some(
                crate::X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG,
            ),
            packed_bit_or_u8x16_reg: Some(crate::X86_64_PACKED_BIT_OR_U8X16_REG),
            packed_mul_i32x4_reg: Some(crate::X86_64_PACKED_MUL_I32X4_REG),
            packed_shift_right_i32x4_reg: Some(crate::X86_64_PACKED_SHIFT_RIGHT_I32X4_REG),
            packed_widen_i16x4_to_i32x4_reg: Some(crate::X86_64_PACKED_WIDEN_I16X4_TO_I32X4_REG),
            packed_narrow_i32x4_to_i16x4_wrapping_reg: Some(
                crate::X86_64_PACKED_NARROW_I32X4_TO_I16X4_WRAPPING_REG,
            ),
            packed_narrow_i32x4_to_i16x4_saturating_reg: Some(
                crate::X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
            ),
            packed_sub_i32x4_reg: Some(crate::X86_64_PACKED_SUB_I32X4_REG),
            packed_pack_i32x4_pair_to_i16x8_saturating_reg: Some(
                crate::X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
            ),
            packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg: Some(
                crate::X86_64_PACKED_ROUNDING_SHIFT_RIGHT_NARROW_I32X4_PAIR_TO_I16X8_REG,
            ),
            packed_narrow_pair_i16x8_to_u8x16_saturating_reg: Some(
                crate::X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
            ),
            packed_widen_dup_u8x4_to_i16x8_reg: Some(
                crate::X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
            ),
            packed_rounding_shift_right_i32x4_reg: Some(
                crate::X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
            ),
            packed_widen_low_i16x8_to_i32x4_reg: Some(
                crate::X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
            ),
            packed_widen_high_i16x8_to_i32x4_reg: Some(
                crate::X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
            ),
            packed_cmpeq_u8x16_reg: Some(crate::X86_64_PACKED_CMPEQ_U8X16_REG),
            packed_cmpgt_i8x16_reg: Some(crate::X86_64_PACKED_CMPGT_I8X16_REG),
            packed_bit_and_u8x16_reg: Some(crate::X86_64_PACKED_BIT_AND_U8X16_REG),
            packed_shift_left_u32x4_reg: Some(crate::X86_64_PACKED_SHIFT_LEFT_U32X4_REG),
            packed_shift_right_logical_u32x4_reg: Some(
                crate::X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
            ),
            packed_bit_and_u32x4_reg: Some(crate::X86_64_PACKED_BIT_AND_U32X4_REG),
            packed_bit_andnot_u32x4_reg: Some(crate::X86_64_PACKED_BIT_ANDNOT_U32X4_REG),
            packed_bit_xor_u32x4_reg: Some(crate::X86_64_PACKED_BIT_XOR_U32X4_REG),
            packed_bit_or_u32x4_reg: Some(crate::X86_64_PACKED_BIT_OR_U32X4_REG),
            packed_sub_u8x16_reg: Some(crate::X86_64_PACKED_SUB_U8X16_REG),
            packed_min_u8x16_reg: Some(crate::X86_64_PACKED_MIN_U8X16_REG),
            packed_max_u8x16_reg: Some(crate::X86_64_PACKED_MAX_U8X16_REG),
            packed_cmpeq_u32x4_reg: Some(crate::X86_64_PACKED_CMPEQ_U32X4_REG),
            packed_cmpgt_i32x4_reg: Some(crate::X86_64_PACKED_CMPGT_I32X4_REG),
            packed_div_f32x4_reg: Some(crate::X86_64_PACKED_DIV_F32X4_REG),
            packed_add_f64x2_reg: Some(crate::X86_64_PACKED_ADD_F64X2_REG),
            packed_sub_f64x2_reg: Some(crate::X86_64_PACKED_SUB_F64X2_REG),
            packed_mul_f64x2_reg: Some(crate::X86_64_PACKED_MUL_F64X2_REG),
            packed_div_f64x2_reg: Some(crate::X86_64_PACKED_DIV_F64X2_REG),
            packed_min_f32x4_reg: Some(crate::X86_64_PACKED_MIN_F32X4_REG),
            packed_max_f32x4_reg: Some(crate::X86_64_PACKED_MAX_F32X4_REG),
            packed_min_f64x2_reg: Some(crate::X86_64_PACKED_MIN_F64X2_REG),
            packed_max_f64x2_reg: Some(crate::X86_64_PACKED_MAX_F64X2_REG),
            packed_neg_f32x4_reg: Some(crate::X86_64_PACKED_NEG_F32X4_REG),
            packed_bit_select_f32x4_reg: Some(crate::X86_64_PACKED_BIT_SELECT_F32X4_REG),
            packed_cmpeq_f32x4_reg: Some(crate::X86_64_PACKED_CMPEQ_F32X4_REG),
            packed_cmplt_f32x4_reg: Some(crate::X86_64_PACKED_CMPLT_F32X4_REG),
            packed_cmple_f32x4_reg: Some(crate::X86_64_PACKED_CMPLE_F32X4_REG),
            packed_cmpeq_f64x2_reg: Some(crate::X86_64_PACKED_CMPEQ_F64X2_REG),
            packed_cmplt_f64x2_reg: Some(crate::X86_64_PACKED_CMPLT_F64X2_REG),
            packed_cmple_f64x2_reg: Some(crate::X86_64_PACKED_CMPLE_F64X2_REG),
            packed_mul_high_i16x8_reg: Some(crate::X86_64_PACKED_MUL_HIGH_I16X8_REG),
            packed_mul_high_round_scale_i16x8_reg: Some(
                crate::X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
            ),
            packed_mul_high_round_scale_i16x16_reg: Some(
                crate::X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X16_REG,
            ),
            packed_add_u64x2_reg: Some(crate::X86_64_PACKED_ADD_U64X2_REG),
            packed_sub_u64x2_reg: Some(crate::X86_64_PACKED_SUB_U64X2_REG),
            packed_max_i16x8_reg: Some(crate::X86_64_PACKED_MAX_I16X8_REG),
            packed_cmpeq_i16x8_reg: Some(crate::X86_64_PACKED_CMPEQ_I16X8_REG),
            packed_saturating_add_u8x16_reg: Some(crate::X86_64_PACKED_SATURATING_ADD_U8X16_REG),
            packed_saturating_sub_u8x16_reg: Some(crate::X86_64_PACKED_SATURATING_SUB_U8X16_REG),
            packed_saturating_add_i8x16_reg: Some(crate::X86_64_PACKED_SATURATING_ADD_I8X16_REG),
            packed_saturating_sub_i8x16_reg: Some(crate::X86_64_PACKED_SATURATING_SUB_I8X16_REG),
            packed_saturating_add_i16x8_reg: Some(crate::X86_64_PACKED_SATURATING_ADD_I16X8_REG),
            packed_saturating_sub_i16x8_reg: Some(crate::X86_64_PACKED_SATURATING_SUB_I16X8_REG),
            packed_saturating_add_u16x8_reg: Some(crate::X86_64_PACKED_SATURATING_ADD_U16X8_REG),
            packed_saturating_sub_u16x8_reg: Some(crate::X86_64_PACKED_SATURATING_SUB_U16X8_REG),
            packed_min_i8x16_reg: Some(crate::X86_64_PACKED_MIN_I8X16_REG),
            packed_max_i8x16_reg: Some(crate::X86_64_PACKED_MAX_I8X16_REG),
            packed_min_u16x8_reg: Some(crate::X86_64_PACKED_MIN_U16X8_REG),
            packed_max_u16x8_reg: Some(crate::X86_64_PACKED_MAX_U16X8_REG),
            packed_min_i32x4_reg: Some(crate::X86_64_PACKED_MIN_I32X4_REG),
            packed_max_i32x4_reg: Some(crate::X86_64_PACKED_MAX_I32X4_REG),
            packed_min_u32x4_reg: Some(crate::X86_64_PACKED_MIN_U32X4_REG),
            packed_max_u32x4_reg: Some(crate::X86_64_PACKED_MAX_U32X4_REG),
            packed_avg_u8x16_reg: Some(crate::X86_64_PACKED_AVG_U8X16_REG),
            packed_avg_u16x8_reg: Some(crate::X86_64_PACKED_AVG_U16X8_REG),
            packed_mul_high_u16x8_reg: Some(crate::X86_64_PACKED_MUL_HIGH_U16X8_REG),
            packed_mul_add_words_to_i32x4_reg: Some(
                crate::X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG,
            ),
            packed_cmpeq_u64x2_reg: Some(crate::X86_64_PACKED_CMPEQ_U64X2_REG),
            packed_cmpgt_i64x2_reg: Some(crate::X86_64_PACKED_CMPGT_I64X2_REG),
            packed_copy_128_reg: Some(crate::X86_64_PACKED_COPY_128_REG),
            packed_reduce_int_reg: Some(crate::X86_64_PACKED_REDUCE_INT_REG),
            packed_shift_lanes_i16x8_reg: Some(crate::X86_64_PACKED_SHIFT_LANES_I16X8_REG),
            packed_binary_128_tied_left_reg: Some(crate::X86_64_PACKED_BINARY_128_TIED_LEFT_REG),
            packed_extract_128_of_256_reg: Some(crate::X86_64_PACKED_EXTRACT_128_OF_256_REG),
            packed_concat_u8x8_reg: Some(crate::X86_64_PACKED_CONCAT_U8X8_REG),
            packed_shuffle_general_i16x8_reg: Some(crate::X86_64_PACKED_SHUFFLE_GENERAL_I16X8_REG),
            packed_deinterleave3_u8x16_mem_to_regs: Some(
                crate::X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS,
            ),
            packed_interleave3_u8x16_regs_to_mem: Some(
                crate::X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
            ),
            packed_deinterleave4_u8x16_mem_to_regs: Some(
                crate::X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS,
            ),
            packed_interleave4_u8x16_regs_to_mem: Some(
                crate::X86_64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
            ),
            packed_interleave4_u8x8_regs_to_mem: Some(
                crate::X86_64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
            ),
            streaming_copy: Some(crate::X86_64_STREAMING_COPY),
            copy_bytes: Some(crate::X86_64_COPY_BYTES),
            vector_copy_bytes: Some(crate::X86_64_VECTOR_COPY_BYTES),
            zero_bytes: Some(crate::X86_64_ZERO_BYTES),
            vector_zero_bytes: Some(crate::X86_64_VECTOR_ZERO_BYTES),
            scan_byte_sequence: Some(crate::X86_64_SCAN_BYTE_SEQUENCE),
            load_encoded_scalar: Some(crate::X86_64_LOAD_ENCODED_SCALAR),
            store_encoded_scalar: Some(crate::X86_64_STORE_ENCODED_SCALAR),
            compare_byte_sequences: Some(crate::X86_64_COMPARE_BYTE_SEQUENCES),
            save_floating_control: Some(crate::X86_64_SAVE_FLOATING_CONTROL),
            restore_floating_control: Some(crate::X86_64_RESTORE_FLOATING_CONTROL),
            store: Some(crate::X86_64_STORE),
            load_indexed: Some(crate::X86_64_LOAD_INDEXED),
            store_indexed: Some(crate::X86_64_STORE_INDEXED),
            compare_mem_i64: Some(crate::X86_64_COMPARE_MEM_I64),
            compare_mem_i64_immediate: Some(crate::X86_64_COMPARE_MEM_I64_IMMEDIATE),
            add_mem_i64: Some(crate::X86_64_ADD_MEM_I64),
            address_offset: Some(crate::X86_64_ADDRESS_OFFSET),
            store64: Some(crate::X86_64_STORE64),
            frame_address: Some(crate::X86_64_FRAME_ADDRESS),
            byte_literal_image_address: Some(crate::X86_64_BYTE_LITERAL_IMAGE_ADDRESS),
            call_unit_mixed: match abi {
                X86_64SelectedAbi::SystemV => crate::x86_64_system_v_mixed_unit_call_keys(),
                X86_64SelectedAbi::Microsoft => crate::x86_64_microsoft_mixed_unit_call_keys(),
            },
            call_unit: match abi {
                X86_64SelectedAbi::SystemV => crate::x86_64_system_v_register_unit_call_keys(),
                X86_64SelectedAbi::Microsoft => crate::x86_64_microsoft_register_unit_call_keys(),
            },
            call_scalar: (match abi {
                X86_64SelectedAbi::SystemV => x86_64_system_v_register_call_keys(),
                X86_64SelectedAbi::Microsoft => crate::x86_64_microsoft_register_call_keys(),
            })
            .into_iter()
            .chain(crate::x86_64_float_scalar_call_keys(microsoft))
            .collect(),
            call_normalized_foreign: (match abi {
                X86_64SelectedAbi::SystemV => crate::x86_64_system_v_normalized_foreign_call_keys(),
                X86_64SelectedAbi::Microsoft => {
                    crate::x86_64_microsoft_normalized_foreign_call_keys()
                }
            })
            .into_iter()
            .chain(
                is_elf
                    .then(crate::x86_64_linux_system_call_keys)
                    .into_iter()
                    .flatten(),
            )
            .collect(),
            materialize_i64: X86_64_MATERIALIZE_I64,
            materialize_boolean: crate::X86_64_MATERIALIZE_BOOLEAN,
            copy_i64: X86_64_COPY_I64,
            copy_float64: Some(crate::X86_64_COPY_FLOAT64),
            extend_integer_word: X86_64_EXTEND_INTEGER_WORD,
            float32_to_bits: Some(crate::X86_64_FLOAT32_TO_BITS),
            float64_to_bits: Some(crate::X86_64_FLOAT64_TO_BITS),
            bits_to_float32: Some(crate::X86_64_BITS_TO_FLOAT32),
            bits_to_float64: Some(crate::X86_64_BITS_TO_FLOAT64),
            ieee_float_arithmetic: Some(crate::X86_64_IEEE_FLOAT_ARITHMETIC),
            ieee_float_directed_binary: Some(crate::X86_64_IEEE_FLOAT_DIRECTED_BINARY),
            ieee_float_directed_ternary: None,
            ieee_float_directed_unary: Some(crate::X86_64_IEEE_FLOAT_DIRECTED_UNARY),
            ieee_float_unary: Some(crate::X86_64_IEEE_FLOAT_UNARY),
            ieee_float_conversion_control: Some(crate::X86_64_IEEE_FLOAT_CONVERSION_CONTROL),
            ieee_float_ternary: Some(crate::X86_64_IEEE_FLOAT_TERNARY),
            float_result_trapping: Some(crate::X86_64_FLOAT_RESULT_TRAPPING),
            float_result_saturating: Some(crate::X86_64_FLOAT_RESULT_SATURATING),
            add_i64: X86_64_ADD_I64,
            subtract_i64: X86_64_SUBTRACT_I64,
            multiply_i64: crate::X86_64_MULTIPLY_I64,
            saturating_subtract_unsigned:
                crate::register_model::X86_64_SATURATING_SUBTRACT_UNSIGNED,
            saturating_add_u64: crate::register_model::X86_64_SATURATING_ADD_U64,
            divide_u64: crate::register_model::X86_64_DIVIDE_U64,
            remainder_u64: crate::register_model::X86_64_REMAINDER_U64,
            remainder_i64: crate::register_model::X86_64_REMAINDER_I64,
            divide_i64: crate::register_model::X86_64_DIVIDE_I64,
            shift_i64: crate::register_model::X86_64_SHIFT_I64,
            saturating_add_clamped: crate::register_model::X86_64_SATURATING_ADD_CLAMPED,
            saturating_subtract_clamped: crate::register_model::X86_64_SATURATING_SUBTRACT_CLAMPED,
            saturating_divide_signed: crate::register_model::X86_64_SATURATING_DIVIDE_SIGNED,
            saturating_multiply_clamped: crate::register_model::X86_64_SATURATING_MULTIPLY_CLAMPED,
            saturating_multiply_u64: crate::register_model::X86_64_SATURATING_MULTIPLY_U64,
            trapping_binary: crate::X86_64_TRAPPING_BINARY,
            trapping_fixed_pair: crate::X86_64_TRAPPING_FIXED_PAIR,
            trapping_shift: crate::X86_64_TRAPPING_SHIFT,
            trapping_convert: crate::X86_64_TRAPPING_CONVERT,
            add_i64_immediate: X86_64_ADD_I64_IMMEDIATE,
            subtract_i64_immediate: X86_64_SUBTRACT_I64_IMMEDIATE,
            compare_i64_zero: X86_64_COMPARE_I64_ZERO,
            compare_i64: X86_64_COMPARE_I64,
            compare_i64_immediate: X86_64_COMPARE_I64_IMMEDIATE,
            conditional_branch: X86_64_CONDITIONAL_BRANCH,
            jump: crate::X86_64_JUMP,
            return_float: crate::x86_64_float_scalar_return_keys(microsoft),
            return_i64,
            return_unit,
        };
        let mut completed = SelectedConstraintKeys {
            rows,
            invoke_no_normal: Vec::new(),
        };
        completed.invoke_no_normal = completed.ordinary_call_constraints();
        completed
    }
}
