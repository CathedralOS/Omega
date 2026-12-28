// Mapping between `MachineSemanticKind` and `SelectedConstraintKeys` plus canonical key ordering for catalog hashing and roster validation.

use crate::{SaturatingCarrier, TrappingOperation};
use register_model::RegisterConstraintKey;

use super::MachineSemanticKind;
use crate::IeeeFloatArithmeticOperation as FloatOp;
use crate::SelectedConstraintKeys;

// Omit optional keys that alias a primary constraint row so
// `validate_machine_effect_catalog`'s duplicate-key check does not
// reject targets that share one constraint across related forms.
#[inline]
const fn non_alias(
    candidate: Option<RegisterConstraintKey>,
    primary: Option<RegisterConstraintKey>,
) -> Option<RegisterConstraintKey> {
    match (candidate, primary) {
        (Some(cand), Some(prim))
            if cand.family as u8 == prim.family as u8 && cand.variant == prim.variant =>
        {
            None
        }
        (other, _) => other,
    }
}

impl SelectedConstraintKeys {
    pub fn ordinary_call_constraints(&self) -> Vec<RegisterConstraintKey> {
        let mut rows = Vec::new();
        for key in self
            .call_unit
            .iter()
            .chain(&self.call_unit_mixed)
            .chain(&self.call_scalar)
            .chain(&self.call_aggregate)
        {
            if !rows.contains(key) {
                rows.push(*key);
            }
        }
        rows
    }

    pub fn in_identity_order(&self) -> Vec<RegisterConstraintKey> {
        [
            self.access_read,
            self.access_write,
            self.port_write,
            self.system_register_read,
            self.system_register_write,
            self.control_register_read,
            self.control_register_write,
            self.global_descriptor_table,
            self.fx_state_save,
            self.fx_state_restore,
            self.privilege_interrupt_return,
            self.privilege_system_return,
            self.task_register_activate,
            self.task_register_read,
            self.installed_interrupt_cpu_check,
            self.installed_interrupt_task_commit,
            self.installed_interrupt_table_publication,
            self.code_segment_reload,
            self.data_segment_reload,
            self.segment_selector_read,
            self.port_register_read,
            self.port_register_write,
            self.model_specific_read,
            self.model_specific_write,
            self.processor_halt,
            self.swap_gs_base,
            self.cpu_feature_probe,
            self.time_stamp_counter_read,
            self.software_interrupt,
            self.privileged_crash,
            self.interrupt_control,
            self.memory_fence,
            self.atomic_fence,
            self.atomic_load,
            self.atomic_store,
            self.atomic_update,
            self.atomic_compare_exchange,
            self.atomic_compare_exchange_once,
            self.atomic_compare_exchange_wide,
            non_alias(self.atomic_bitwise_update, self.atomic_update),
            self.packed_add_i16x8,
            self.packed_sub_i16x8,
            self.packed_shuffle_i16x8,
            self.packed_shuffle_general_i16x8,
            self.packed_shift_right_i16x8,
            self.packed_widen_u8x8_to_i16x8,
            self.packed_narrow_i16x8_to_u8x8_saturating,
            self.packed_load_i16x4_zero_extend,
            self.packed_widen_u8x4_to_i16x8,
            self.packed_narrow_i16x8_to_u8x4_saturating,
            self.copy_bytes,
            self.load_encoded_scalar,
            self.store_encoded_scalar,
            self.zero_bytes,
            self.hosted_write_byte_i32,
            self.save_floating_control,
            self.restore_floating_control,
            self.hosted_exit_process_i32,
            self.store,
            self.address_offset,
            self.load64,
            self.load8,
            self.load16,
            self.load32,
            self.load8_indexed,
            self.scaled_indexed_load,
            self.store64,
            self.frame_address,
            self.byte_literal_image_address,
            self.float32_to_bits,
            self.float64_to_bits,
            self.bits_to_float32,
            self.bits_to_float64,
            self.ieee_float_arithmetic,
            non_alias(self.ieee_float_directed_binary, self.ieee_float_arithmetic),
            non_alias(self.ieee_float_directed_unary, self.ieee_float_unary),
            self.ieee_float_unary,
            non_alias(self.ieee_float_conversion_control, self.ieee_float_unary),
            self.ieee_float_ternary,
        ]
        .into_iter()
        .flatten()
        .chain(self.call_unit.iter().copied())
        .chain(self.call_unit_mixed.iter().copied())
        .chain(self.call_scalar.iter().copied())
        .chain(self.call_aggregate.iter().copied())
        .chain(self.call_normalized_foreign.iter().copied())
        .chain(self.return_aggregate.iter().copied())
        .chain(self.return_float.iter().copied())
        .chain([
            self.crash,
            self.materialize_i64,
            self.materialize_boolean,
            self.copy_i64,
            self.extend_integer_word,
            self.add_i64,
            self.add_i64_immediate,
            self.subtract_i64,
            self.subtract_i64_immediate,
            self.compare_i64_zero,
            self.conditional_branch,
            self.return_i64,
            self.return_unit,
            self.compare_i64,
            self.jump,
            self.compare_i64_immediate,
            self.saturating_subtract_unsigned,
            self.saturating_add_u64,
            self.divide_u64,
            self.remainder_u64,
            self.remainder_i64,
            self.divide_i64,
            self.shift_i64,
            self.saturating_add_clamped,
            self.saturating_subtract_clamped,
            self.saturating_divide_signed,
            self.multiply_i64,
            self.saturating_multiply_clamped,
            self.saturating_multiply_u64,
            self.trapping_binary,
            self.trapping_fixed_pair,
            self.trapping_shift,
            self.trapping_convert,
        ])
        .chain(
            [self.float_result_trapping, self.float_result_saturating]
                .into_iter()
                .flatten(),
        )
        .collect()
    }

    pub const fn for_semantic(
        &self,
        semantic: MachineSemanticKind,
    ) -> Option<RegisterConstraintKey> {
        use MachineSemanticKind as K;
        macro_rules! match_semantic_keys {
            (
                $rows:ident;
                opt { $( $opt_field:ident : [ $( $opt_variant:ident ),+ $(,)? ] ),* $(,)? }
                req { $( $req_field:ident : [ $( $req_variant:ident ),+ $(,)? ] ),* $(,)? }
                guard_opt { $( $go_guard:ident -> $go_target:ident : [ $( $go_variant:ident ),+ $(,)? ] ),* $(,)? }
                guard_req { $( $gr_guard:ident -> $gr_target:ident : [ $( $gr_variant:ident ),+ $(,)? ] ),* $(,)? }
                none [ $( $none_variant:ident ),* $(,)? ]
            ) => {
                match semantic {
            K::AccessorScalarAccess(form) => {
                if form.write {
                    $rows.access_write
                } else {
                    $rows.access_read
                }
            }
            K::AtomicAccess(form) => {
                if matches!(form.width, crate::AtomicWidth::Bits128) {
                    $rows.atomic_compare_exchange_wide
                } else {
                    match form.operation {
                        crate::AtomicOperation::Load => $rows.atomic_load,
                        crate::AtomicOperation::Store => $rows.atomic_store,
                        crate::AtomicOperation::CompareExchange => $rows.atomic_compare_exchange,
                        crate::AtomicOperation::CompareExchangeOnce => {
                            $rows.atomic_compare_exchange_once
                        }
                        crate::AtomicOperation::FetchAnd
                        | crate::AtomicOperation::FetchOr
                        | crate::AtomicOperation::FetchXor => $rows.atomic_bitwise_update,
                        crate::AtomicOperation::FetchAdd
                        | crate::AtomicOperation::FetchSub
                        | crate::AtomicOperation::Swap => $rows.atomic_update,
                    }
                }
            }
            K::NearestIeeeFloatArithmetic(form) => {
                if form.operation.rounding_direction().is_some() {
                    match form.operand_count() {
                        1 => $rows.ieee_float_directed_unary,
                        2 => $rows.ieee_float_directed_binary,
                        3 => $rows.ieee_float_directed_ternary,
                        _ => None,
                    }
                } else {
                    match form.operand_count() {
                        1 => match form.operation {
                            FloatOp::IsNan
                            | FloatOp::IsInfinite
                            | FloatOp::IsFinite
                            | FloatOp::IsNormal
                            | FloatOp::IsSubnormal
                            | FloatOp::Classify
                            | FloatOp::FromInteger(crate::IeeeFloatIntegerCarrier::U64)
                            | FloatOp::TruncateToInteger {
                                target: crate::IeeeFloatIntegerCarrier::U64,
                                ..
                            }
                            | FloatOp::TruncateToInteger {
                                domain: crate::IeeeFloatToIntegerDomain::Trapping,
                                ..
                            } => $rows.ieee_float_conversion_control,
                            FloatOp::DirectedBinary { .. }
                            | FloatOp::DirectedSquareRoot { .. }
                            | FloatOp::DirectedFusedMultiplyAdd {
                                ..
                            }
                            | FloatOp::Add
                            | FloatOp::Subtract
                            | FloatOp::Multiply
                            | FloatOp::Divide
                            | FloatOp::Minimum
                            | FloatOp::Maximum
                            | FloatOp::Negate
                            | FloatOp::SquareRoot
                            | FloatOp::ConvertFormat
                            | FloatOp::FromInteger(_)
                            | FloatOp::TruncateToInteger { .. }
                            | FloatOp::MultiplyThenAdd
                            | FloatOp::FusedMultiplyAdd
                            | FloatOp::Compare(_) => {
                                $rows.ieee_float_unary
                            }
                        },
                        2 => $rows.ieee_float_arithmetic,
                        3 => $rows.ieee_float_ternary,
                        _ => None,
                    }
                }
            }
            K::FloatResultPolicy(form) => match form.policy {
                crate::FloatResultPolicyKind::Trapping => $rows.float_result_trapping,
                crate::FloatResultPolicyKind::Saturating => $rows.float_result_saturating,
            },
            K::SaturatingAdd(SaturatingCarrier::U64) => Some($rows.saturating_add_u64),
            K::SaturatingAdd(_) => Some($rows.saturating_add_clamped),
            K::SaturatingSubtract(carrier) if !carrier.is_signed() => {
                Some($rows.saturating_subtract_unsigned)
            }
            K::SaturatingSubtract(_) => Some($rows.saturating_subtract_clamped),
            K::SaturatingDivide(carrier) if !carrier.is_signed() => Some($rows.divide_u64),
            K::SaturatingDivide(_) => Some($rows.saturating_divide_signed),
            K::SaturatingRemainder(carrier) if !carrier.is_signed() => Some($rows.remainder_u64),
            K::SaturatingRemainder(_) => Some($rows.remainder_i64),
            K::SaturatingMultiply(SaturatingCarrier::U64) => Some($rows.saturating_multiply_u64),
            K::SaturatingMultiply(_) => Some($rows.saturating_multiply_clamped),
            K::TrappingInteger(form) => Some(match form.operation {
                TrappingOperation::Divide | TrappingOperation::Remainder => {
                    $rows.trapping_fixed_pair
                }
                TrappingOperation::Multiply if matches!(form.carrier, SaturatingCarrier::U64) => {
                    $rows.trapping_fixed_pair
                }
                TrappingOperation::ShiftLeft | TrappingOperation::ShiftRight => $rows.trapping_shift,
                TrappingOperation::Convert { .. } => $rows.trapping_convert,
                TrappingOperation::Add
                | TrappingOperation::Subtract
                | TrappingOperation::Multiply => $rows.trapping_binary,
            }),
                    $( $( K::$opt_variant => $rows.$opt_field, )+ )*
                    $( $( K::$req_variant => Some($rows.$req_field), )+ )*
                    $( $( K::$go_variant => if $rows.$go_guard.is_some() { $rows.$go_target } else { None }, )+ )*
                    $( $( K::$gr_variant => if $rows.$gr_guard.is_some() { Some($rows.$gr_target) } else { None }, )+ )*
                    $( K::$none_variant => None, )*
                }
            };
        }
        let rows = &self.rows;
        match_semantic_keys! {
            rows;
            opt {
                port_write: [PortWrite],
                system_register_read: [SystemRegisterRead],
                system_register_write: [SystemRegisterWrite],
                task_register_activate: [TaskRegisterActivate],
                task_register_read: [TaskRegisterRead],
                installed_interrupt_cpu_check: [InstalledInterruptCpuCheck],
                installed_interrupt_task_commit: [InstalledInterruptTaskCommit],
                installed_interrupt_table_publication: [InstalledInterruptTablePublication],
                code_segment_reload: [CodeSegmentReload],
                data_segment_reload: [DataSegmentReload],
                segment_selector_read: [SegmentSelectorRead],
                global_descriptor_table: [GlobalDescriptorTableLoad, GlobalDescriptorTableStore],
                fx_state_save: [FxStateSave],
                fx_state_restore: [FxStateRestore],
                privilege_interrupt_return: [PrivilegeInterruptReturn],
                privilege_interrupt_return_full_context: [PrivilegeInterruptReturnFullContext],
                privilege_system_return: [PrivilegeSystemReturn],
                privilege_system_return_full_context: [PrivilegeSystemReturnFullContext],
                control_register_read: [ControlRegisterRead],
                control_register_write: [ControlRegisterWrite],
                port_register_read: [PortRegisterRead],
                port_register_write: [PortRegisterWrite],
                model_specific_read: [ModelSpecificRead],
                model_specific_write: [ModelSpecificWrite],
                processor_halt: [ProcessorHalt],
                swap_gs_base: [SwapGsBase],
                cpu_feature_probe: [CpuFeatureProbe],
                time_stamp_counter_read: [TimeStampCounterRead],
                software_interrupt: [SoftwareInterrupt],
                interrupt_control: [InterruptControl],
                prefetch_read: [PrefetchRead],
                cpu_pause: [CpuPause],
                memory_fence: [MemoryFence],
                atomic_fence: [AtomicFence],
                packed_add_i16x8: [PackedAddI16x8],
                packed_sub_i16x8: [PackedSubI16x8],
                packed_shuffle_i16x8: [PackedShuffleI16x8],
                packed_shuffle_general_i16x8: [PackedShuffleGeneralI16x8],
                packed_shift_right_i16x8: [PackedShiftRightArithmeticI16x8],
                packed_widen_u8x8_to_i16x8: [PackedWidenU8x8ToI16x8],
                packed_narrow_i16x8_to_u8x8_saturating: [PackedNarrowI16x8ToU8x8Saturating],
                packed_load_i16x4_zero_extend: [PackedLoadI16x4ZeroExtend],
                packed_widen_u8x4_to_i16x8: [PackedWidenU8x4ToI16x8],
                packed_narrow_i16x8_to_u8x4_saturating: [PackedNarrowI16x8ToU8x4Saturating],
                packed_add_u8x16: [PackedAddU8x16],
                packed_min_i16x8: [PackedMinI16x8],
                packed_cmpgt_i16x8: [PackedCmpGtI16x8],
                packed_bit_and_i16x8: [PackedBitAndI16x8],
                packed_bit_andnot_i16x8: [PackedBitAndNotI16x8],
                packed_abs_i16x8: [PackedAbsI16x8],
                packed_abs_i8x16: [PackedAbsI8x16],
                packed_abs_i32x4: [PackedAbsI32x4],
                packed_sqrt_f32x4: [PackedSqrtF32x4],
                packed_sqrt_f64x2: [PackedSqrtF64x2],
                packed_convert_i32x4_to_f32x4: [PackedConvertI32x4ToF32x4],
                packed_convert_f32x4_to_i32x4_saturating: [PackedConvertF32x4ToI32x4Saturating],
                packed_align_right_bytes_u8x16: [PackedAlignRightBytesU8x16],
                packed_shift_left_i16x8: [PackedShiftLeftI16x8],
                packed_shift_right_logical_i16x8: [PackedShiftRightLogicalI16x8],
                packed_shift_left_u64x2: [PackedShiftLeftU64x2],
                packed_shift_right_logical_u64x2: [PackedShiftRightLogicalU64x2],
                packed_shift_left_bytes_u8x16: [PackedShiftLeftBytesU8x16],
                packed_shift_right_bytes_u8x16: [PackedShiftRightBytesU8x16],
                packed_shuffle_u32x4: [PackedShuffleU32x4],
                packed_add_u32x4: [PackedAddU32x4],
                packed_udot_u8x16_to_u32x4: [PackedUdotU8x16ToU32x4],
                packed_bit_xor_u64x2: [PackedBitXorU64x2],
                packed_clmul_step_u64x2: [PackedClmulStepU64x2],
                packed_aes_encrypt_round: [PackedAesEncryptRound],
                packed_aes_encrypt_last_round: [PackedAesEncryptLastRound],
                packed_aes_decrypt_round: [PackedAesDecryptRound],
                packed_aes_decrypt_last_round: [PackedAesDecryptLastRound],
                packed_sha256_message1: [PackedSha256Message1],
                packed_sha256_message2: [PackedSha256Message2],
                packed_sha256_rounds2: [PackedSha256Rounds2],
                packed_add_f32x4: [PackedAddF32x4],
                packed_add_f32x16: [PackedIntegerBinary512, PackedAddF32x16],
                packed_copy_512_reg: [PackedIntegerUnary512, PackedCopy512Reg],
                packed_insert_high_256_of_512_reg: [PackedInsertHigh256Of512Reg],
                packed_extract_256_of_512_reg: [PackedExtract256Of512Reg],
                packed_widen_u8x32_to_i16x32_reg: [PackedWidenU8x32ToI16x32Reg],
                packed_load_512: [PackedBroadcastGpr512, PackedLoad512],
                packed_sub_f32x4: [PackedSubF32x4],
                packed_mul_f32x4: [PackedMulF32x4],
                packed_mul_f32x16: [PackedMulF32x16],
                packed_fma_f32x4: [PackedFmaF32x4],
                packed_usdot_add_u8_i8x64_to_i32x16: [PackedUsdotAddU8I8x64ToI32x16],
                packed_fma_f32x16: [PackedFmaF32x16],
                packed_fma_f64x2: [PackedFmaF64x2],
                packed_table_lookup_2_u8x16: [PackedTableLookup2U8x16],
                packed_abs_diff_i16x8: [PackedAbsDiffI16x8],
                packed_mul_i16x8: [PackedMulI16x8],
                packed_tbl_u8x16: [PackedTblU8x16],
                packed_bit_or_u8x16: [PackedBitOrU8x16],
                packed_cmpeq_u8x16: [PackedCmpEqU8x16],
                packed_cmpgt_i8x16: [PackedCmpGtI8x16],
                packed_bit_and_u8x16: [PackedBitAndU8x16],
                packed_movemask_u8x16: [PackedMovemaskU8x16],
                packed_movemask_u32x4: [PackedMovemaskU32x4],
                packed_movemask_u64x2: [PackedMovemaskU64x2],
                packed_shift_left_u32x4: [PackedShiftLeftU32x4],
                packed_shift_right_logical_u32x4: [PackedShiftRightLogicalU32x4],
                packed_bit_and_u32x4: [PackedBitAndU32x4],
                packed_bit_andnot_u32x4: [PackedBitAndNotU32x4],
                packed_bit_xor_u32x4: [PackedBitXorU32x4],
                packed_bit_or_u32x4: [PackedBitOrU32x4],
                packed_sub_u8x16: [PackedSubU8x16],
                packed_min_u8x16: [PackedMinU8x16],
                packed_max_u8x16: [PackedMaxU8x16],
                packed_cmpeq_u32x4: [PackedCmpEqU32x4],
                packed_cmpgt_i32x4: [PackedCmpGtI32x4],
                packed_div_f32x4: [PackedDivF32x4],
                packed_add_f64x2: [PackedAddF64x2],
                packed_sub_f64x2: [PackedSubF64x2],
                packed_mul_f64x2: [PackedMulF64x2],
                packed_div_f64x2: [PackedDivF64x2],
                packed_min_f32x4: [PackedMinF32x4],
                packed_max_f32x4: [PackedMaxF32x4],
                packed_min_f64x2: [PackedMinF64x2],
                packed_max_f64x2: [PackedMaxF64x2],
                packed_neg_f32x4: [PackedNegF32x4],
                packed_bit_select_f32x4: [PackedBitSelectF32x4],
                packed_cmpeq_f32x4: [PackedCmpEqF32x4],
                packed_cmplt_f32x4: [PackedCmpLtF32x4],
                packed_cmple_f32x4: [PackedCmpLeF32x4],
                packed_cmpeq_f64x2: [PackedCmpEqF64x2],
                packed_cmplt_f64x2: [PackedCmpLtF64x2],
                packed_cmple_f64x2: [PackedCmpLeF64x2],
                packed_mul_high_i16x8: [PackedMulHighI16x8],
                packed_mul_high_round_scale_i16x8: [PackedMulHighRoundScaleI16x8],
                packed_add_u64x2: [PackedAddU64x2],
                packed_sub_u64x2: [PackedSubU64x2],
                packed_max_i16x8: [PackedMaxI16x8],
                packed_cmpeq_i16x8: [PackedCmpEqI16x8],
                packed_saturating_add_u8x16: [PackedSaturatingAddU8x16],
                packed_saturating_sub_u8x16: [PackedSaturatingSubU8x16],
                packed_saturating_add_i8x16: [PackedSaturatingAddI8x16],
                packed_saturating_sub_i8x16: [PackedSaturatingSubI8x16],
                packed_saturating_add_i16x8: [PackedSaturatingAddI16x8],
                packed_saturating_sub_i16x8: [PackedSaturatingSubI16x8],
                packed_saturating_add_u16x8: [PackedSaturatingAddU16x8],
                packed_saturating_sub_u16x8: [PackedSaturatingSubU16x8],
                packed_min_i8x16: [PackedMinI8x16],
                packed_max_i8x16: [PackedMaxI8x16],
                packed_min_u16x8: [PackedMinU16x8],
                packed_max_u16x8: [PackedMaxU16x8],
                packed_min_i32x4: [PackedMinI32x4],
                packed_max_i32x4: [PackedMaxI32x4],
                packed_min_u32x4: [PackedMinU32x4],
                packed_max_u32x4: [PackedMaxU32x4],
                packed_avg_u8x16: [PackedAvgU8x16],
                packed_avg_u16x8: [PackedAvgU16x8],
                packed_mul_high_u16x8: [PackedMulHighU16x8],
                packed_mul_add_words_to_i32x4: [
                    PackedMulAddWordsToI32x4, PackedMulAddBytesU8I8SatToI16x8,
                ],
                packed_cmpeq_u64x2: [PackedCmpEqU64x2],
                packed_cmpgt_i64x2: [PackedCmpGtI64x2],
                packed_mul_i32x4: [PackedMulI32x4],
                packed_shift_right_i32x4: [PackedShiftRightArithmeticI32x4],
                packed_widen_i16x4_to_i32x4: [PackedWidenI16x4ToI32x4],
                packed_narrow_i32x4_to_i16x4_saturating: [PackedNarrowI32x4ToI16x4Saturating],
                packed_sub_i32x4: [PackedSubI32x4],
                packed_pack_i32x4_pair_to_i16x8_saturating: [
                    PackedPackI32x4PairToI16x8Saturating,
                ],
                packed_deinterleave3_u8x16: [PackedDeinterleave3U8x16],
                packed_interleave3_u8x16: [PackedInterleave3U8x16],
                packed_concat_u8x8: [
                    PackedConcatU8x8, PackedWidenAddU8x8ToI16x8, PackedWidenAddLowU8x16ToI16x8,
                    PackedWidenAddHighU8x16ToI16x8,
                ],
                packed_deinterleave4_u8x16: [PackedDeinterleave4U8x16],
                packed_narrow_pair_i16x8_to_u8x16_saturating: [
                    PackedNarrowPairI16x8ToU8x16Saturating,
                ],
                packed_interleave4_u8x16: [PackedInterleave4U8x16],
                packed_interleave4_u8x8: [PackedInterleave4U8x8],
                packed_widen_dup_u8x4_to_i16x8: [PackedWidenDupU8x4ToI16x8],
                packed_rounding_shift_right_i32x4: [PackedRoundingShiftRightArithmeticI32x4],
                packed_widen_low_i16x8_to_i32x4: [PackedWidenLowI16x8ToI32x4],
                packed_widen_high_i16x8_to_i32x4: [PackedWidenHighI16x8ToI32x4],
                packed_load_128: [PackedLoad128],
                packed_store_128: [PackedStore128],
                packed_dot_add_u8x16_to_u32x4: [
                    PackedUdotAddU8x16ToU32x4, PackedSdotAddI8x16ToI32x4,
                ],
                packed_usdot_add_u8_i8x16_to_i32x4: [PackedUsdotAddU8I8x16ToI32x4],
                packed_dot_add_u8x16_to_u32x4_reg: [
                    PackedUdotAddU8x16ToU32x4Reg, PackedSdotAddI8x16ToI32x4Reg,
                ],
                packed_usdot_add_u8_i8x16_to_i32x4_reg: [PackedUsdotAddU8I8x16ToI32x4Reg],
                packed_load_64_zero_extend: [PackedLoad64ZeroExtend],
                packed_store_64: [PackedStore64],
                packed_load_32_zero_extend: [PackedLoad32ZeroExtend],
                packed_store_32: [PackedStore32],
                packed_load32_indexed: [PackedLoad32ZeroExtendIndexed, PackedLoad128Indexed],
                packed_store32_indexed: [PackedStore32Indexed, PackedStore128Indexed],
                packed_store64_indexed: [PackedStore64Indexed],
                packed_load64_zero_extend_indexed: [PackedLoad64ZeroExtendIndexed],
                packed_load128_pair: [PackedLoad128Pair],
                packed_store128_pair: [PackedStore128Pair],
                packed_store_128_streaming: [PackedStore128Streaming],
                packed_materialize_zero: [PackedMaterializeZero],
                packed_from_gpr64_zero_extend: [PackedFromGpr64ZeroExtend],
                packed_broadcast_gpr: [PackedBroadcastGpr],
                // A constant-lane extract shares the low-half GPR transfer shape.
                packed_to_gpr64: [PackedToGpr64, PackedLaneToGpr],
                packed_high_to_gpr64: [PackedHighToGpr64],
                packed_movemask_u8x16_reg: [PackedMovemaskU8x16Reg],
                packed_movemask_u8x32_reg: [PackedMovemaskU8x32Reg],
                count_ones_u64: [CountOnesU64],
                count_ones_u32: [CountOnesU32],
                packed_movemask_u32x4_reg: [PackedMovemaskU32x4Reg],
                packed_movemask_u64x2_reg: [PackedMovemaskU64x2Reg],
                float64_to_vector128: [Float64ToVector128],
                vector128_to_float64: [Vector128ToFloat64],
                materialize_scalar_float_immediate: [MaterializeScalarFloatImmediate],
                packed_from_gpr64_pair: [PackedFromGpr64Pair],
                packed_add_i16x8_reg: [PackedAddI16x8Reg],
                packed_sub_i16x8_reg: [PackedSubI16x8Reg],
                packed_shift_right_i16x8_reg: [PackedShiftRightArithmeticI16x8Reg],
                packed_shuffle_i16x8_reg: [PackedShuffleI16x8Reg],
                packed_widen_high_u8x16_to_i16x8_reg: [PackedWidenHighU8x16ToI16x8Reg],
                packed_widen_mul_high_u8x16_to_u16x8_reg: [PackedWidenMulHighU8x16ToU16x8Reg],
                packed_widen_mul_add_high_u8x16_to_u16x8_reg: [
                    PackedWidenMulAddHighU8x16ToU16x8Reg,
                ],
                packed_widen_u8x8_to_i16x8_reg: [PackedWidenU8x8ToI16x8Reg],
                packed_narrow_i16x8_to_u8x8_saturating_reg: [
                    PackedNarrowI16x8ToU8x8SaturatingReg,
                    PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
                ],
                packed_add_u8x16_reg: [
                    PackedAddU8x16Reg, PackedUnpackLowBytesU8x16Reg,
                    PackedUnpackHighBytesU8x16Reg,
                ],
                packed_min_i16x8_reg: [PackedMinI16x8Reg],
                packed_cmpgt_i16x8_reg: [PackedCmpGtI16x8Reg],
                packed_bit_and_i16x8_reg: [PackedBitAndI16x8Reg],
                packed_bit_andnot_i16x8_reg: [PackedBitAndNotI16x8Reg],
                packed_abs_i16x8_reg: [PackedAbsI16x8Reg],
                packed_abs_i8x16_reg: [PackedAbsI8x16Reg],
                packed_abs_i32x4_reg: [PackedAbsI32x4Reg],
                packed_sqrt_f32x4_reg: [PackedSqrtF32x4Reg],
                packed_sqrt_f64x2_reg: [PackedSqrtF64x2Reg],
                packed_convert_f16x4_f32x4_reg: [
                    PackedConvertF16x4ToF32x4Reg, PackedConvertF32x4ToF16x4Reg,
                ],
                packed_convert_i32x4_to_f32x4_reg: [PackedConvertI32x4ToF32x4Reg],
                packed_convert_f32x4_to_i32x4_saturating_reg: [
                    PackedConvertF32x4ToI32x4SaturatingReg,
                    PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg,
                    PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
                    PackedAbsF32x4Reg, PackedAbsF64x2Reg, PackedNegF64x2Reg, PackedReduceFloatReg,
                ],
                packed_align_right_bytes_u8x16_reg: [PackedAlignRightBytesU8x16Reg],
                packed_shift_left_i16x8_reg: [PackedShiftLeftI16x8Reg],
                packed_shift_right_logical_i16x8_reg: [PackedShiftRightLogicalI16x8Reg],
                packed_shift_left_u64x2_reg: [PackedShiftLeftU64x2Reg],
                packed_shift_right_logical_u64x2_reg: [PackedShiftRightLogicalU64x2Reg],
                packed_shift_left_bytes_u8x16_reg: [PackedShiftLeftBytesU8x16Reg],
                packed_shift_right_bytes_u8x16_reg: [PackedShiftRightBytesU8x16Reg],
                packed_shuffle_u32x4_reg: [PackedShuffleU32x4Reg],
                packed_add_u32x4_reg: [PackedAddU32x4Reg],
                packed_udot_u8x16_to_u32x4_reg: [PackedUdotU8x16ToU32x4Reg],
                packed_bit_xor_u64x2_reg: [PackedBitXorU64x2Reg],
                packed_clmul_step_u64x2_reg: [PackedClmulStepU64x2Reg],
                packed_clmul_xor_u64x2_reg: [PackedClmulXorU64x2Reg],
                packed_add_f32x4_reg: [PackedAddF32x4Reg],
                scalar_float_binary_reg: [ScalarFloatBinaryReg],
                scalar_float_unary_reg: [ScalarFloatUnaryReg],
                scalar_float_compare_reg: [ScalarFloatCompareReg],
                scalar_float_compare_flags: [ScalarFloatCompareFlags],
                select_i64: [SelectI64],
                conditional_compare_i64: [ConditionalCompareI64],
                conditional_compare_i64_immediate: [ConditionalCompareI64Immediate],
                branch_if_zero: [BranchIfNonZeroI64, BranchIfZeroI64],
                load8_frame: [Load8Frame],
                load16_frame: [Load16Frame],
                load32_frame: [Load32Frame],
                load64_frame: [Load64Frame],
                store8_frame: [Store8Frame],
                store16_frame: [Store16Frame],
                store32_frame: [Store32Frame],
                packed_load_256_frame: [PackedLoad256Frame],
                packed_load_512_frame: [PackedLoad512Frame],
                packed_load_128_frame: [PackedLoad128Frame],
                packed_store_256_frame: [PackedStore256Frame],
                packed_store_512_frame: [PackedStore512Frame],
                packed_store_128_frame: [PackedStore128Frame],
                packed_load_128_frame_pair: [PackedLoad128FramePair],
                packed_store_128_frame_pair: [PackedStore128FramePair],
                load_float64_frame: [LoadFloat64Frame],
                store_float64_frame: [StoreFloat64Frame],
                multiply_i64_immediate: [ExactMultiplyI64Immediate, WrappingMultiplyI64Immediate],
                multiply_add_i64: [MultiplyAddI64],
                copy_float64: [CopyFloat64],
                packed_sub_f32x4_reg: [PackedSubF32x4Reg],
                packed_mul_f32x4_reg: [PackedMulF32x4Reg],
                packed_fma_f32x4_reg: [
                    PackedFmaF32x4Reg, PackedMulAddI32x4Reg, PackedMulSubI32x4Reg,
                ],
                packed_fma_f64x2_reg: [PackedFmaF64x2Reg],
                packed_table_lookup_2_u8x16_reg: [PackedTableLookup2U8x16Reg],
                packed_difference_reg: [PackedDifferenceReg],
                packed_abs_diff_i16x8_reg: [
                    PackedAbsDiffI16x8Reg, PackedWidenAddU8x8ToI16x8Reg,
                    PackedWidenAddHighU8x16ToI16x8Reg, PackedWidenMulU8x8ToU16x8Reg,
                    PackedCmpGeU16x8Reg, PackedCmpGtU16x8Reg, PackedSubHalvingU16x8Reg,
                ],
                packed_bit_select_i16x8_reg: [PackedBitSelectI16x8Reg],
                packed_mul_i16x8_reg: [PackedMulI16x8Reg],
                packed_tbl_u8x16_reg: [PackedTblU8x16Reg],
                packed_sanitize_tbl_indices_u8x16_reg: [PackedSanitizeTblIndicesU8x16Reg],
                packed_tbl_u8x16_raw_reg: [PackedTblU8x16RawReg],
                packed_bit_or_u8x16_reg: [PackedBitOrU8x16Reg],
                packed_cmpeq_u8x16_reg: [PackedCmpEqU8x16Reg],
                packed_cmpgt_i8x16_reg: [PackedCmpGtI8x16Reg],
                packed_bit_and_u8x16_reg: [PackedBitAndU8x16Reg],
                packed_shift_left_u32x4_reg: [PackedShiftLeftU32x4Reg],
                packed_shift_right_logical_u32x4_reg: [PackedShiftRightLogicalU32x4Reg],
                packed_bit_and_u32x4_reg: [PackedBitAndU32x4Reg],
                packed_bit_andnot_u32x4_reg: [PackedBitAndNotU32x4Reg],
                packed_bit_xor_u32x4_reg: [PackedBitXorU32x4Reg],
                packed_bit_or_u32x4_reg: [PackedBitOrU32x4Reg],
                packed_sub_u8x16_reg: [PackedSubU8x16Reg],
                packed_min_u8x16_reg: [PackedMinU8x16Reg],
                packed_max_u8x16_reg: [PackedMaxU8x16Reg],
                packed_cmpeq_u32x4_reg: [PackedCmpEqU32x4Reg],
                packed_cmpgt_i32x4_reg: [PackedCmpGtI32x4Reg],
                packed_div_f32x4_reg: [PackedDivF32x4Reg],
                packed_add_f64x2_reg: [PackedAddF64x2Reg],
                packed_sub_f64x2_reg: [PackedSubF64x2Reg],
                packed_mul_f64x2_reg: [PackedMulF64x2Reg],
                packed_div_f64x2_reg: [PackedDivF64x2Reg],
                packed_min_f32x4_reg: [PackedMinF32x4Reg],
                packed_max_f32x4_reg: [PackedMaxF32x4Reg],
                packed_min_f64x2_reg: [PackedMinF64x2Reg],
                packed_max_f64x2_reg: [PackedMaxF64x2Reg],
                packed_neg_f32x4_reg: [PackedNegF32x4Reg],
                packed_bit_select_f32x4_reg: [PackedBitSelectF32x4Reg],
                packed_cmpeq_f32x4_reg: [PackedCmpEqF32x4Reg],
                packed_cmplt_f32x4_reg: [PackedCmpLtF32x4Reg],
                packed_cmple_f32x4_reg: [PackedCmpLeF32x4Reg],
                packed_cmpeq_f64x2_reg: [PackedCmpEqF64x2Reg],
                packed_cmplt_f64x2_reg: [PackedCmpLtF64x2Reg],
                packed_cmple_f64x2_reg: [PackedCmpLeF64x2Reg],
                packed_mul_high_i16x8_reg: [PackedMulHighI16x8Reg],
                packed_mul_high_round_scale_i16x8_reg: [PackedMulHighRoundScaleI16x8Reg],
                packed_mul_high_round_scale_i16x16_reg: [
                    PackedMulHighRoundScaleI16x16Reg, PackedAbsDiffI16x16Reg,
                ],
                packed_add_u64x2_reg: [PackedAddU64x2Reg],
                packed_sub_u64x2_reg: [PackedSubU64x2Reg],
                packed_max_i16x8_reg: [PackedMaxI16x8Reg],
                packed_cmpeq_i16x8_reg: [PackedCmpEqI16x8Reg],
                packed_saturating_add_u8x16_reg: [PackedSaturatingAddU8x16Reg],
                packed_saturating_sub_u8x16_reg: [PackedSaturatingSubU8x16Reg],
                packed_saturating_add_i8x16_reg: [PackedSaturatingAddI8x16Reg],
                packed_saturating_sub_i8x16_reg: [PackedSaturatingSubI8x16Reg],
                packed_saturating_add_i16x8_reg: [PackedSaturatingAddI16x8Reg],
                packed_saturating_sub_i16x8_reg: [PackedSaturatingSubI16x8Reg],
                packed_saturating_add_u16x8_reg: [PackedSaturatingAddU16x8Reg],
                packed_saturating_sub_u16x8_reg: [PackedSaturatingSubU16x8Reg],
                packed_min_i8x16_reg: [PackedMinI8x16Reg],
                packed_max_i8x16_reg: [PackedMaxI8x16Reg],
                packed_min_u16x8_reg: [PackedMinU16x8Reg],
                packed_max_u16x8_reg: [PackedMaxU16x8Reg],
                packed_min_i32x4_reg: [PackedMinI32x4Reg],
                packed_max_i32x4_reg: [PackedMaxI32x4Reg],
                packed_min_u32x4_reg: [PackedMinU32x4Reg],
                packed_max_u32x4_reg: [PackedMaxU32x4Reg],
                packed_avg_u8x16_reg: [PackedAvgU8x16Reg],
                packed_avg_u16x8_reg: [PackedAvgU16x8Reg],
                packed_mul_high_u16x8_reg: [PackedMulHighU16x8Reg],
                packed_mul_add_words_to_i32x4_reg: [
                    PackedMulAddWordsToI32x4Reg, PackedMulAddBytesU8I8SatToI16x8Reg,
                ],
                packed_cmpeq_u64x2_reg: [PackedCmpEqU64x2Reg],
                packed_cmpgt_i64x2_reg: [PackedCmpGtI64x2Reg],
                packed_mul_i32x4_reg: [PackedMulI32x4Reg],
                packed_shift_right_i32x4_reg: [PackedShiftRightArithmeticI32x4Reg],
                packed_widen_i16x4_to_i32x4_reg: [PackedWidenI16x4ToI32x4Reg],
                packed_narrow_i32x4_to_i16x4_saturating_reg: [
                    PackedNarrowI32x4ToI16x4SaturatingReg,
                ],
                packed_narrow_i32x4_to_i16x4_wrapping_reg: [PackedNarrowI32x4ToI16x4WrappingReg],
                packed_sub_i32x4_reg: [PackedSubI32x4Reg],
                packed_pack_i32x4_pair_to_i16x8_saturating_reg: [
                    PackedPackI32x4PairToI16x8SaturatingReg,
                ],
                packed_narrow_pair_i16x8_to_u8x16_saturating_reg: [
                    PackedNarrowPairI16x8ToU8x16SaturatingReg,
                    PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
                    PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
                ],
                packed_widen_dup_u8x4_to_i16x8_reg: [PackedWidenDupU8x4ToI16x8Reg],
                packed_rounding_shift_right_i32x4_reg: [
                    PackedRoundingShiftRightArithmeticI32x4Reg,
                ],
                packed_widen_low_i16x8_to_i32x4_reg: [PackedWidenLowI16x8ToI32x4Reg],
                packed_widen_high_i16x8_to_i32x4_reg: [PackedWidenHighI16x8ToI32x4Reg],
                packed_widen_mul_i16x4_to_i32x4_reg: [
                    PackedWidenMulI16x4ToI32x4Reg, PackedWidenMulHighI16x8ToI32x4Reg,
                    PackedWidenMulI32x2ToI64x2Reg, PackedWidenMulHighI32x4ToI64x2Reg,
                    PackedWidenMulU32x2ToU64x2Reg, PackedWidenMulHighU32x4ToU64x2Reg,
                ],
                packed_widen_mul_add_i16x4_to_i32x4_reg: [
                    PackedWidenMulAddI16x4ToI32x4Reg, PackedWidenMulAddHighI16x8ToI32x4Reg,
                    PackedWidenMulAddI32x2ToI64x2Reg, PackedWidenMulAddHighI32x4ToI64x2Reg,
                    PackedWidenMulAddU32x2ToU64x2Reg, PackedWidenMulAddHighU32x4ToU64x2Reg,
                ],
                packed_mul_add_i16x8_reg: [
                    PackedMulAddI16x8Reg, PackedMulSubI16x8Reg, PackedWidenMulAddU8x8ToU16x8Reg,
                ],
                packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg: [
                    PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
                ],
                packed_copy_128_reg: [PackedCopy128Reg],
                vzeroupper: [VZeroUpper],
                packed_store_512: [PackedStore512],
                packed_load_256: [
                    PackedLoad256, PackedBroadcastLoad64To256, PackedBroadcastLoad128To256,
                    PackedBroadcastGpr256,
                ],
                packed_store_256: [PackedStore256],
                packed_load_256_indexed: [PackedLoad256Indexed],
                packed_store_256_indexed: [PackedStore256Indexed],
                packed_extract_128_of_256_reg: [
                    PackedExtractLow128Of256Reg, PackedExtractHigh128Of256Reg,
                ],
                packed_copy_256_reg: [
                    PackedCopy256Reg, PackedSraI16x16Reg, PackedSraI32x8Reg, PackedSllI32x8Reg,
                    PackedSrlI32x8Reg, PackedSllI16x16Reg, PackedSrlI16x16Reg,
                    PackedConvertI32x8ToF32x8Reg, PackedWidenLowInLanesU8x32Reg,
                    PackedWidenHighInLanesU8x32Reg, PackedAbsI8x32Reg, PackedAbsI16x16Reg,
                    PackedAbsI32x8Reg,
                ],
                packed_materialize_zero_256: [PackedMaterializeZero256],
                packed_materialize_zero_512: [PackedMaterializeZero512],
                packed_splat_f32x8_reg: [
                    PackedSplatF32x8Reg, PackedWidenU8x16ToI16x16Reg, PackedWidenI16x8ToI32x8Reg,
                    PackedWidenU8x8ToI32x8Reg,
                ],
                packed_add_f32x8_reg: [
                    PackedAddF32x8Reg, PackedAddI16x16Reg, PackedSubI16x16Reg,
                    PackedMaddI16x16ToI32x8Reg, PackedAddI32x8Reg, PackedMinI32x8Reg,
                    PackedMaxI32x8Reg, PackedPermuteVarI32x8Reg, PackedMinI16x16Reg,
                    PackedMaxI16x16Reg, PackedCmpGtI16x16Reg, PackedCmpF32x8Reg,
                    PackedAndNotU8x32Reg, PackedSubI32x8Reg, PackedMulI32x8Reg,
                    PackedPackI32x8ToI16x16Reg, PackedNarrowI16x16ToU8x32Reg, PackedAddU8x32Reg,
                    PackedSubU8x32Reg, PackedSaturatingAddU8x32Reg, PackedSaturatingSubU8x32Reg,
                    PackedSaturatingAddI16x16Reg, PackedSaturatingSubI16x16Reg, PackedXorU8x32Reg,
                    PackedAndU8x32Reg, PackedOrU8x32Reg, PackedSaturatingAddI8x32Reg,
                    PackedSaturatingAddU16x16Reg, PackedSaturatingSubU16x16Reg,
                    PackedCmpEqI16x16Reg, PackedAddI64x4Reg, PackedSubI64x4Reg,
                    PackedCmpEqI64x4Reg, PackedCmpGtI64x4Reg, PackedSaturatingSubI8x32Reg,
                    PackedMinI8x32Reg, PackedMaxI8x32Reg, PackedCmpGtI8x32Reg, PackedMinU8x32Reg,
                    PackedShuffleBytesU8x32Reg, PackedMaxU8x32Reg, PackedEqualU8x32Reg,
                    PackedUnpackLowWordsI16x16Reg, PackedUnpackHighWordsI16x16Reg,
                    PackedPackInLanesI32x8ToI16x16Reg, PackedUnpackLowDoublewordsI16x16Reg,
                    PackedUnpackHighDoublewordsI16x16Reg, PackedUnpackLowQuadwordsI16x16Reg,
                    PackedUnpackHighQuadwordsI16x16Reg, PackedNarrowPairInLanesI16x16ToU8x32Reg,
                    PackedBlendHalvesI256Reg, PackedMulI16x16Reg, PackedMulHighI16x16Reg,
                    PackedMulHighRoundScaleI16x16RawReg, PackedMulAddBytesU8I8SatToI16x16Reg,
                    PackedAlignRightBytesU8x32Reg, PackedPermute2x128I16x16Reg,
                    PackedUnpackLowBytesU8x32Reg, PackedUnpackHighBytesU8x32Reg,
                    PackedSadU8x32Reg, PackedMinU16x16Reg, PackedMaxU16x16Reg, PackedMinU32x8Reg,
                    PackedMaxU32x8Reg,
                ],
                packed_sub_f32x8_reg: [PackedSubF32x8Reg],
                packed_mul_f32x8_reg: [PackedMulF32x8Reg],
                packed_fma_f32x8_reg: [PackedFmaF32x8Reg],
                packed_sdot_add_i8x32_to_i32x8_reg: [PackedSdotAddI8x32ToI32x8Reg],
                packed_avx_vnni_dot_add_u8_i8x32_reg: [PackedAvxVnniDotAddU8I8x32Reg],
                packed_usdot_add_u8_i8x32_to_i32x8_reg: [PackedUsdotAddU8I8x32ToI32x8Reg],
                packed_convert_f16x8_to_f32x8_reg: [PackedConvertF16x8ToF32x8Reg],
                packed_convert_f32x8_to_f16x8_reg: [PackedConvertF32x8ToF16x8Reg],
                packed_hsum_f32x8_to_f32_reg: [PackedHsumF32x8ToF32Reg],
                packed_binary_256_clobber_ymm0_3_reg: [PackedMinF32x8Reg, PackedMaxF32x8Reg],
                packed_unary_256_clobber_ymm0_3_reg: [PackedConvertF32x8ToI32x8SaturatingReg],
                packed_insert_high_128_of_256_reg: [PackedInsertHigh128Of256Reg],
                packed_concat_u8x8_reg: [PackedConcatU8x8Reg],
                packed_shift_lanes_i16x8_reg: [
                    PackedShiftLanesI16x8Reg, PackedShiftLanesU16x8Reg,
                ],
                packed_binary_128_tied_left_reg: [
                    PackedShiftLeftUniformI16x8Reg, PackedSseBinary128Reg,
                ],
                packed_reduce_int_reg: [PackedReduceIntReg],
                packed_shuffle_general_i16x8_reg: [PackedShuffleGeneralI16x8Reg],
                packed_deinterleave3_u8x16_mem_to_regs: [PackedDeinterleave3U8x16MemToRegs],
                packed_interleave3_u8x16_regs_to_mem: [PackedInterleave3U8x16RegsToMem],
                packed_deinterleave4_u8x16_mem_to_regs: [PackedDeinterleave4U8x16MemToRegs],
                packed_interleave4_u8x16_regs_to_mem: [PackedInterleave4U8x16RegsToMem],
                packed_interleave4_u8x8_regs_to_mem: [PackedInterleave4U8x8RegsToMem],
                streaming_copy: [StreamingCopy],
                copy_bytes: [CopyBytes],
                vector_copy_bytes: [VectorCopyBytes],
                zero_bytes: [ZeroBytes],
                vector_zero_bytes: [VectorZeroBytes],
                scan_byte_sequence: [ScanByteSequence],
                load_encoded_scalar: [LoadEncodedScalar],
                store_encoded_scalar: [StoreEncodedScalar],
                compare_byte_sequences: [CompareByteSequences],
                float32_to_bits: [Float32ToBits],
                float64_to_bits: [Float64ToBits],
                bits_to_float32: [BitsToFloat32],
                bits_to_float64: [BitsToFloat64],
                hosted_write_byte_i32: [HostedWriteByteI32],
                save_floating_control: [SaveFloatingControl],
                restore_floating_control: [RestoreFloatingControl],
                privileged_crash: [PrivilegedCrash],
                hosted_exit_process_i32: [HostedExitProcessI32],
                store: [Store],
                address_offset: [AddressOffset],
                scaled_indexed_load: [Load16Indexed, Load32Indexed, Load64Indexed],
                load8_indexed: [Load8Indexed],
                load_indexed: [LoadIndexed8, LoadIndexed16, LoadIndexed32, LoadIndexed64],
                store_indexed: [StoreIndexed],
                compare_mem_i64: [CompareMemI64],
                compare_mem_i64_immediate: [CompareMemByteImmediate, CompareMemI64Immediate],
                add_mem_i64: [AddMemI64],
                load64: [Load64],
                load64_pair: [Load64Pair],
                store64_pair: [Store64Pair],
                load_packed: [LoadPacked3, LoadPacked5, LoadPacked6, LoadPacked7],
                store_packed: [StorePacked],
                load8: [Load8],
                load16: [Load16],
                load32: [Load32],
                store64: [Store64],
                frame_address: [FrameAddress],
                byte_literal_image_address: [ImageAddress],
            }
            req {
                crash: [Crash],
                compare_i64_zero: [CompareI64Zero],
                materialize_i64: [MaterializeI64],
                materialize_boolean: [
                    MaterializeBooleanEqual, MaterializeBooleanNotEqual,
                    MaterializeBooleanU64LessThan, MaterializeBooleanI64LessThan,
                    MaterializeBooleanU64LessOrEqual, MaterializeBooleanI64LessOrEqual,
                ],
                copy_i64: [
                    CopyI64, ZeroExtendU8, ZeroExtendU16, SignExtendI8, SignExtendI16,
                    SignExtendI32, ZeroExtendU32, BitwiseNotI64, SwapBytesU64, SwapBytesU32,
                ],
                extend_integer_word: [
                    ExtendIntegerWord, TrailingZerosU64, TrailingZerosU32, LeadingZerosU64,
                    LeadingZerosU32, ShiftLeftI64Immediate, ShiftRightU64Immediate,
                    ShiftRightI64Immediate, RotateRightI64Immediate, RotateRightI32Immediate,
                    BitwiseAndI64Mask, BitwiseAndI64Immediate, BitwiseOrI64Immediate,
                    BitwiseXorI64Immediate,
                ],
                add_i64: [ByteViewAddress, AddShiftedLeftI64, ExactAddI64, WrappingAddI64],
                subtract_i64: [
                    BitwiseAndI64, BitwiseOrI64, BitwiseXorI64, ExactSubtractI64,
                    WrappingSubtractI64,
                ],
                add_i64_immediate: [ExactAddI64Immediate, WrappingAddI64Immediate],
                multiply_i64: [ExactMultiplyI64, WrappingMultiplyI64],
                divide_u64: [ExactDivideU64],
                remainder_u64: [ExactRemainderU64, MultiplyHighU64, MultiplyHighI64],
                remainder_i64: [WrappingRemainderI64, ExactRemainderI64],
                divide_i64: [WrappingDivideI64, ExactDivideI64],
                shift_i64: [
                    WrappingShiftLeftI64, WrappingShiftRightI64, WrappingShiftRightU64,
                    ExactShiftLeftI64, ExactShiftRightI64, ExactShiftRightU64,
                ],
                subtract_i64_immediate: [ExactSubtractI64Immediate, WrappingSubtractI64Immediate],
                conditional_branch: [
                    ConditionalBranchNonZero, ConditionalBranchZero, ConditionalBranchU64LessThan,
                    ConditionalBranchI64LessThan, ConditionalBranchU64GreaterOrEqual,
                    ConditionalBranchI64GreaterOrEqual, ConditionalBranchU64LessOrEqual,
                    ConditionalBranchU64GreaterThan,
                ],
                return_i64: [ReturnScalar],
                return_unit: [ReturnUnit],
                compare_i64: [CompareI64],
                compare_i64_immediate: [CompareI64Immediate],
                jump: [Jump],
            }
            guard_opt {
                packed_copy_256_reg -> packed_fma_f32x4_reg: [Vpternlogd128],
                packed_copy_256_reg -> packed_avx_vnni_dot_add_u8_i8x32_reg: [Vpternlogd256],
                packed_copy_256_reg -> packed_fma_f32x16: [Vpternlogd512],
                packed_binary_128_tied_left_reg -> packed_load32_indexed: [
                    PackedLoad32ScaledIndexed,
                ],
                vzeroupper -> packed_tbl_u8x16_raw_reg: [PackedMulHighRoundScaleI16x8RawReg],
                // Only targets with the SSE shift can select its untied VEX form.
                packed_binary_128_tied_left_reg -> packed_add_u32x4_reg: [
                    PackedVexShiftLeftUniformI16x8Reg,
                ],
                packed_binary_128_tied_left_reg -> packed_copy_128_reg: [PackedSseUnary128Reg],
                packed_binary_128_tied_left_reg -> packed_materialize_zero: [
                    PackedSseMaterializeZero,
                ],
            }
            guard_req {
                multiply_add_i64 -> compare_i64: [
                    CompareShiftedI64, TestShiftedI64, CompareShiftedI32, TestShiftedI32,
                ],
                multiply_add_i64 -> add_i64: [ShiftedAluI32, ShiftedAluI64],
                multiply_add_i64 -> extend_integer_word: [ExtractBitsU64],
                packed_copy_256_reg -> extend_integer_word: [
                    LzcntU64, LzcntU32, LeadingZerosNonZeroU64, LeadingZerosNonZeroU32,
                    TrailingZerosNonZeroU64, TrailingZerosNonZeroU32,
                    Bmi1TrailingZerosU64, Bmi1TrailingZerosU32, Bmi1BlsrI64, Sse42CountOnesU64,
                    Sse42CountOnesU32,
                ],
                packed_copy_256_reg -> subtract_i64: [Bmi1AndnI64, Bmi2BzhiU64],
                packed_copy_256_reg -> add_i64: [Bmi2WrappingShiftI64, Bmi2ExactShiftI64],
            }
            none [
                CallUnit, InvokeNoNormal, TailCall, CallScalar, CallAggregate, ReturnAggregate,
                NormalizedForeignCall,
            ]
        }
    }

    pub fn declaration_keys(&self) -> Vec<(MachineSemanticKind, RegisterConstraintKey)> {
        use MachineSemanticKind as K;
        MachineSemanticKind::ALL
            .into_iter()
            .flat_map(|semantic| {
                let keys: &[RegisterConstraintKey] = if semantic == K::InvokeNoNormal {
                    &self.invoke_no_normal
                } else if semantic == K::CallAggregate {
                    &self.call_aggregate
                } else if semantic == K::ReturnAggregate {
                    &self.return_aggregate
                } else if semantic == K::NormalizedForeignCall {
                    &self.call_normalized_foreign
                } else if semantic == K::CallScalar {
                    &self.call_scalar
                } else if semantic == K::ReturnScalar {
                    return std::iter::once(self.return_i64)
                        .chain(self.return_float.iter().copied())
                        .map(|key| (semantic, key))
                        .collect::<Vec<_>>();
                } else if matches!(semantic, K::CallUnit | K::TailCall) {
                    return self
                        .call_unit
                        .iter()
                        .chain(&self.call_unit_mixed)
                        .copied()
                        .map(|key| (semantic, key))
                        .collect::<Vec<_>>();
                } else {
                    return self
                        .for_semantic(semantic)
                        .map(|key| (semantic, key))
                        .into_iter()
                        .collect::<Vec<_>>();
                };
                keys.iter().copied().map(|key| (semantic, key)).collect()
            })
            .collect()
    }
}
