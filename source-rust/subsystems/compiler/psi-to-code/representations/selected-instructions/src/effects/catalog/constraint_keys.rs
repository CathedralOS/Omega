// Mapping between `MachineSemanticKind` and `SelectedConstraintKeys` plus canonical key ordering for catalog hashing and roster validation.

use crate::{SaturatingCarrier, TrappingOperation};
use register_model::RegisterConstraintKey;

use super::MachineSemanticKind;
use crate::IeeeFloatArithmeticOperation::FromInteger;
use crate::SelectedConstraintKeys;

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
            // Omit optional keys that alias a primary constraint row so
            // `validate_machine_effect_catalog`'s duplicate-key check does not
            // reject targets that share one constraint across related forms.
            if self.atomic_bitwise_update == self.atomic_update {
                None
            } else {
                self.atomic_bitwise_update
            },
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
            if self.ieee_float_directed_binary == self.ieee_float_arithmetic {
                None
            } else {
                self.ieee_float_directed_binary
            },
            if self.ieee_float_directed_unary == self.ieee_float_unary {
                None
            } else {
                self.ieee_float_directed_unary
            },
            self.ieee_float_unary,
            if self.ieee_float_conversion_control == self.ieee_float_unary {
                None
            } else {
                self.ieee_float_conversion_control
            },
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
        Some(match semantic {
            MachineSemanticKind::AccessorScalarAccess(form) => {
                return if form.write {
                    self.rows.access_write
                } else {
                    self.rows.access_read
                };
            }
            MachineSemanticKind::PortWrite => return self.rows.port_write,
            MachineSemanticKind::SystemRegisterRead => return self.rows.system_register_read,
            MachineSemanticKind::SystemRegisterWrite => return self.rows.system_register_write,
            MachineSemanticKind::TaskRegisterActivate => {
                return self.rows.task_register_activate;
            }
            MachineSemanticKind::TaskRegisterRead => return self.rows.task_register_read,
            MachineSemanticKind::InstalledInterruptCpuCheck => {
                return self.rows.installed_interrupt_cpu_check;
            }
            MachineSemanticKind::InstalledInterruptTaskCommit => {
                return self.rows.installed_interrupt_task_commit;
            }
            MachineSemanticKind::InstalledInterruptTablePublication => {
                return self.rows.installed_interrupt_table_publication;
            }
            MachineSemanticKind::CodeSegmentReload => return self.rows.code_segment_reload,
            MachineSemanticKind::DataSegmentReload => return self.rows.data_segment_reload,
            MachineSemanticKind::SegmentSelectorRead => return self.rows.segment_selector_read,
            MachineSemanticKind::GlobalDescriptorTableLoad
            | MachineSemanticKind::GlobalDescriptorTableStore => {
                return self.rows.global_descriptor_table;
            }
            MachineSemanticKind::FxStateSave => return self.rows.fx_state_save,
            MachineSemanticKind::FxStateRestore => return self.rows.fx_state_restore,
            MachineSemanticKind::PrivilegeInterruptReturn => {
                return self.rows.privilege_interrupt_return;
            }
            MachineSemanticKind::PrivilegeInterruptReturnFullContext => {
                return self.rows.privilege_interrupt_return_full_context;
            }
            MachineSemanticKind::PrivilegeSystemReturn => {
                return self.rows.privilege_system_return;
            }
            MachineSemanticKind::PrivilegeSystemReturnFullContext => {
                return self.rows.privilege_system_return_full_context;
            }
            MachineSemanticKind::ControlRegisterRead => return self.rows.control_register_read,
            MachineSemanticKind::ControlRegisterWrite => {
                return self.rows.control_register_write;
            }
            MachineSemanticKind::PortRegisterRead => return self.rows.port_register_read,
            MachineSemanticKind::PortRegisterWrite => return self.rows.port_register_write,
            MachineSemanticKind::ModelSpecificRead => return self.rows.model_specific_read,
            MachineSemanticKind::ModelSpecificWrite => return self.rows.model_specific_write,
            MachineSemanticKind::ProcessorHalt => return self.rows.processor_halt,
            MachineSemanticKind::SwapGsBase => return self.rows.swap_gs_base,
            MachineSemanticKind::CpuFeatureProbe => return self.rows.cpu_feature_probe,
            MachineSemanticKind::TimeStampCounterRead => return self.rows.time_stamp_counter_read,
            MachineSemanticKind::SoftwareInterrupt => return self.rows.software_interrupt,
            MachineSemanticKind::InterruptControl => return self.rows.interrupt_control,
            MachineSemanticKind::PrefetchRead => return self.rows.prefetch_read,
            MachineSemanticKind::CpuPause => return self.rows.cpu_pause,
            MachineSemanticKind::MemoryFence => return self.rows.memory_fence,
            MachineSemanticKind::AtomicFence => return self.rows.atomic_fence,
            MachineSemanticKind::AtomicAccess(form) => {
                if matches!(form.width, crate::AtomicWidth::Bits128) {
                    return self.rows.atomic_compare_exchange_wide;
                }
                return match form.operation {
                    crate::AtomicOperation::Load => self.rows.atomic_load,
                    crate::AtomicOperation::Store => self.rows.atomic_store,
                    crate::AtomicOperation::CompareExchange => self.rows.atomic_compare_exchange,
                    crate::AtomicOperation::CompareExchangeOnce => {
                        self.rows.atomic_compare_exchange_once
                    }
                    crate::AtomicOperation::FetchAnd
                    | crate::AtomicOperation::FetchOr
                    | crate::AtomicOperation::FetchXor => self.rows.atomic_bitwise_update,
                    crate::AtomicOperation::FetchAdd
                    | crate::AtomicOperation::FetchSub
                    | crate::AtomicOperation::Swap => self.rows.atomic_update,
                };
            }
            MachineSemanticKind::NearestIeeeFloatArithmetic(form) => {
                if form.operation.rounding_direction().is_some() {
                    return match form.operand_count() {
                        1 => self.rows.ieee_float_directed_unary,
                        2 => self.rows.ieee_float_directed_binary,
                        3 => self.rows.ieee_float_directed_ternary,
                        _ => None,
                    };
                }
                return match form.operand_count() {
                    1 => match form.operation {
                        crate::IeeeFloatArithmeticOperation::IsNan
                        | crate::IeeeFloatArithmeticOperation::IsInfinite
                        | crate::IeeeFloatArithmeticOperation::IsFinite
                        | crate::IeeeFloatArithmeticOperation::IsNormal
                        | crate::IeeeFloatArithmeticOperation::IsSubnormal
                        | crate::IeeeFloatArithmeticOperation::Classify
                        | FromInteger(crate::IeeeFloatIntegerCarrier::U64)
                        | crate::IeeeFloatArithmeticOperation::TruncateToInteger {
                            target: crate::IeeeFloatIntegerCarrier::U64,
                            ..
                        }
                        | crate::IeeeFloatArithmeticOperation::TruncateToInteger {
                            domain: crate::IeeeFloatToIntegerDomain::Trapping,
                            ..
                        } => self.rows.ieee_float_conversion_control,
                        crate::IeeeFloatArithmeticOperation::DirectedBinary { .. }
                        | crate::IeeeFloatArithmeticOperation::DirectedSquareRoot { .. }
                        | crate::IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd {
                            ..
                        }
                        | crate::IeeeFloatArithmeticOperation::Add
                        | crate::IeeeFloatArithmeticOperation::Subtract
                        | crate::IeeeFloatArithmeticOperation::Multiply
                        | crate::IeeeFloatArithmeticOperation::Divide
                        | crate::IeeeFloatArithmeticOperation::Minimum
                        | crate::IeeeFloatArithmeticOperation::Maximum
                        | crate::IeeeFloatArithmeticOperation::Negate
                        | crate::IeeeFloatArithmeticOperation::SquareRoot
                        | crate::IeeeFloatArithmeticOperation::ConvertFormat
                        | crate::IeeeFloatArithmeticOperation::FromInteger(_)
                        | crate::IeeeFloatArithmeticOperation::TruncateToInteger { .. }
                        | crate::IeeeFloatArithmeticOperation::MultiplyThenAdd
                        | crate::IeeeFloatArithmeticOperation::FusedMultiplyAdd
                        | crate::IeeeFloatArithmeticOperation::Compare(_) => {
                            self.rows.ieee_float_unary
                        }
                    },
                    2 => self.rows.ieee_float_arithmetic,
                    3 => self.rows.ieee_float_ternary,
                    _ => None,
                };
            }
            MachineSemanticKind::FloatResultPolicy(form) => {
                return match form.policy {
                    crate::FloatResultPolicyKind::Trapping => self.rows.float_result_trapping,
                    crate::FloatResultPolicyKind::Saturating => self.rows.float_result_saturating,
                };
            }
            MachineSemanticKind::PackedAddI16x8 => return self.rows.packed_add_i16x8,
            MachineSemanticKind::PackedSubI16x8 => return self.rows.packed_sub_i16x8,
            MachineSemanticKind::PackedShuffleI16x8 => return self.rows.packed_shuffle_i16x8,
            MachineSemanticKind::PackedShuffleGeneralI16x8 => {
                return self.rows.packed_shuffle_general_i16x8;
            }
            MachineSemanticKind::PackedShiftRightArithmeticI16x8 => {
                return self.rows.packed_shift_right_i16x8;
            }
            MachineSemanticKind::PackedWidenU8x8ToI16x8 => {
                return self.rows.packed_widen_u8x8_to_i16x8;
            }
            MachineSemanticKind::PackedNarrowI16x8ToU8x8Saturating => {
                return self.rows.packed_narrow_i16x8_to_u8x8_saturating;
            }
            MachineSemanticKind::PackedLoadI16x4ZeroExtend => {
                return self.rows.packed_load_i16x4_zero_extend;
            }
            MachineSemanticKind::PackedWidenU8x4ToI16x8 => {
                return self.rows.packed_widen_u8x4_to_i16x8;
            }
            MachineSemanticKind::PackedNarrowI16x8ToU8x4Saturating => {
                return self.rows.packed_narrow_i16x8_to_u8x4_saturating;
            }
            MachineSemanticKind::PackedAddU8x16 => return self.rows.packed_add_u8x16,
            MachineSemanticKind::PackedMinI16x8 => return self.rows.packed_min_i16x8,
            MachineSemanticKind::PackedCmpGtI16x8 => return self.rows.packed_cmpgt_i16x8,
            MachineSemanticKind::PackedBitAndI16x8 => return self.rows.packed_bit_and_i16x8,
            MachineSemanticKind::PackedBitAndNotI16x8 => {
                return self.rows.packed_bit_andnot_i16x8;
            }
            MachineSemanticKind::PackedAbsI16x8 => return self.rows.packed_abs_i16x8,
            MachineSemanticKind::PackedAbsI8x16 => return self.rows.packed_abs_i8x16,
            MachineSemanticKind::PackedAbsI32x4 => return self.rows.packed_abs_i32x4,
            MachineSemanticKind::PackedSqrtF32x4 => return self.rows.packed_sqrt_f32x4,
            MachineSemanticKind::PackedSqrtF64x2 => return self.rows.packed_sqrt_f64x2,
            MachineSemanticKind::PackedConvertI32x4ToF32x4 => {
                return self.rows.packed_convert_i32x4_to_f32x4;
            }
            MachineSemanticKind::PackedConvertF32x4ToI32x4Saturating => {
                return self.rows.packed_convert_f32x4_to_i32x4_saturating;
            }
            MachineSemanticKind::PackedAlignRightBytesU8x16 => {
                return self.rows.packed_align_right_bytes_u8x16;
            }
            MachineSemanticKind::PackedShiftLeftI16x8 => return self.rows.packed_shift_left_i16x8,
            MachineSemanticKind::PackedShiftRightLogicalI16x8 => {
                return self.rows.packed_shift_right_logical_i16x8;
            }
            MachineSemanticKind::PackedShiftLeftU64x2 => return self.rows.packed_shift_left_u64x2,
            MachineSemanticKind::PackedShiftRightLogicalU64x2 => {
                return self.rows.packed_shift_right_logical_u64x2;
            }
            MachineSemanticKind::PackedShiftLeftBytesU8x16 => {
                return self.rows.packed_shift_left_bytes_u8x16;
            }
            MachineSemanticKind::PackedShiftRightBytesU8x16 => {
                return self.rows.packed_shift_right_bytes_u8x16;
            }
            MachineSemanticKind::PackedShuffleU32x4 => {
                return self.rows.packed_shuffle_u32x4;
            }
            MachineSemanticKind::PackedAddU32x4 => return self.rows.packed_add_u32x4,
            MachineSemanticKind::PackedUdotU8x16ToU32x4 => {
                return self.rows.packed_udot_u8x16_to_u32x4;
            }
            MachineSemanticKind::PackedBitXorU64x2 => return self.rows.packed_bit_xor_u64x2,
            MachineSemanticKind::PackedClmulStepU64x2 => return self.rows.packed_clmul_step_u64x2,
            MachineSemanticKind::PackedAesEncryptRound => {
                return self.rows.packed_aes_encrypt_round;
            }
            MachineSemanticKind::PackedAesEncryptLastRound => {
                return self.rows.packed_aes_encrypt_last_round;
            }
            MachineSemanticKind::PackedAesDecryptRound => {
                return self.rows.packed_aes_decrypt_round;
            }
            MachineSemanticKind::PackedAesDecryptLastRound => {
                return self.rows.packed_aes_decrypt_last_round;
            }
            MachineSemanticKind::PackedSha256Message1 => return self.rows.packed_sha256_message1,
            MachineSemanticKind::PackedSha256Message2 => return self.rows.packed_sha256_message2,
            MachineSemanticKind::PackedSha256Rounds2 => return self.rows.packed_sha256_rounds2,
            MachineSemanticKind::PackedAddF32x4 => return self.rows.packed_add_f32x4,
            MachineSemanticKind::PackedIntegerBinary512 => return self.rows.packed_add_f32x16,
            MachineSemanticKind::PackedIntegerUnary512 => return self.rows.packed_copy_512_reg,
            MachineSemanticKind::PackedInsertHigh256Of512Reg => {
                return self.rows.packed_insert_high_256_of_512_reg;
            }
            MachineSemanticKind::PackedExtract256Of512Reg => {
                return self.rows.packed_extract_256_of_512_reg;
            }
            MachineSemanticKind::PackedWidenU8x32ToI16x32Reg => {
                return self.rows.packed_widen_u8x32_to_i16x32_reg;
            }
            MachineSemanticKind::PackedBroadcastGpr512 => return self.rows.packed_load_512,
            MachineSemanticKind::PackedAddF32x16 => return self.rows.packed_add_f32x16,
            MachineSemanticKind::PackedSubF32x4 => return self.rows.packed_sub_f32x4,
            MachineSemanticKind::PackedMulF32x4 => return self.rows.packed_mul_f32x4,
            MachineSemanticKind::PackedMulF32x16 => return self.rows.packed_mul_f32x16,
            MachineSemanticKind::PackedFmaF32x4 => return self.rows.packed_fma_f32x4,
            MachineSemanticKind::PackedUsdotAddU8I8x64ToI32x16 => {
                return self.rows.packed_usdot_add_u8_i8x64_to_i32x16;
            }
            MachineSemanticKind::Vpternlogd128 => {
                return if self.rows.packed_copy_256_reg.is_some() {
                    self.rows.packed_fma_f32x4_reg
                } else {
                    None
                };
            }
            MachineSemanticKind::Vpternlogd256 => {
                return if self.rows.packed_copy_256_reg.is_some() {
                    self.rows.packed_avx_vnni_dot_add_u8_i8x32_reg
                } else {
                    None
                };
            }
            MachineSemanticKind::Vpternlogd512 => {
                return if self.rows.packed_copy_256_reg.is_some() {
                    self.rows.packed_fma_f32x16
                } else {
                    None
                };
            }
            MachineSemanticKind::PackedFmaF32x16 => return self.rows.packed_fma_f32x16,
            MachineSemanticKind::PackedFmaF64x2 => return self.rows.packed_fma_f64x2,
            MachineSemanticKind::PackedTableLookup2U8x16 => {
                return self.rows.packed_table_lookup_2_u8x16;
            }
            MachineSemanticKind::PackedAbsDiffI16x8 => return self.rows.packed_abs_diff_i16x8,
            MachineSemanticKind::PackedMulI16x8 => return self.rows.packed_mul_i16x8,
            MachineSemanticKind::PackedTblU8x16 => return self.rows.packed_tbl_u8x16,
            MachineSemanticKind::PackedBitOrU8x16 => return self.rows.packed_bit_or_u8x16,
            MachineSemanticKind::PackedCmpEqU8x16 => return self.rows.packed_cmpeq_u8x16,
            MachineSemanticKind::PackedCmpGtI8x16 => return self.rows.packed_cmpgt_i8x16,
            MachineSemanticKind::PackedBitAndU8x16 => return self.rows.packed_bit_and_u8x16,
            MachineSemanticKind::PackedMovemaskU8x16 => return self.rows.packed_movemask_u8x16,
            MachineSemanticKind::PackedMovemaskU32x4 => return self.rows.packed_movemask_u32x4,
            MachineSemanticKind::PackedMovemaskU64x2 => return self.rows.packed_movemask_u64x2,
            MachineSemanticKind::PackedShiftLeftU32x4 => return self.rows.packed_shift_left_u32x4,
            MachineSemanticKind::PackedShiftRightLogicalU32x4 => {
                return self.rows.packed_shift_right_logical_u32x4;
            }
            MachineSemanticKind::PackedBitAndU32x4 => return self.rows.packed_bit_and_u32x4,
            MachineSemanticKind::PackedBitAndNotU32x4 => return self.rows.packed_bit_andnot_u32x4,
            MachineSemanticKind::PackedBitXorU32x4 => return self.rows.packed_bit_xor_u32x4,
            MachineSemanticKind::PackedBitOrU32x4 => return self.rows.packed_bit_or_u32x4,
            MachineSemanticKind::PackedSubU8x16 => return self.rows.packed_sub_u8x16,
            MachineSemanticKind::PackedMinU8x16 => return self.rows.packed_min_u8x16,
            MachineSemanticKind::PackedMaxU8x16 => return self.rows.packed_max_u8x16,
            MachineSemanticKind::PackedCmpEqU32x4 => return self.rows.packed_cmpeq_u32x4,
            MachineSemanticKind::PackedCmpGtI32x4 => return self.rows.packed_cmpgt_i32x4,
            MachineSemanticKind::PackedDivF32x4 => return self.rows.packed_div_f32x4,
            MachineSemanticKind::PackedAddF64x2 => return self.rows.packed_add_f64x2,
            MachineSemanticKind::PackedSubF64x2 => return self.rows.packed_sub_f64x2,
            MachineSemanticKind::PackedMulF64x2 => return self.rows.packed_mul_f64x2,
            MachineSemanticKind::PackedDivF64x2 => return self.rows.packed_div_f64x2,
            MachineSemanticKind::PackedMinF32x4 => return self.rows.packed_min_f32x4,
            MachineSemanticKind::PackedMaxF32x4 => return self.rows.packed_max_f32x4,
            MachineSemanticKind::PackedMinF64x2 => return self.rows.packed_min_f64x2,
            MachineSemanticKind::PackedMaxF64x2 => return self.rows.packed_max_f64x2,
            MachineSemanticKind::PackedNegF32x4 => return self.rows.packed_neg_f32x4,
            MachineSemanticKind::PackedBitSelectF32x4 => return self.rows.packed_bit_select_f32x4,
            MachineSemanticKind::PackedCmpEqF32x4 => return self.rows.packed_cmpeq_f32x4,
            MachineSemanticKind::PackedCmpLtF32x4 => return self.rows.packed_cmplt_f32x4,
            MachineSemanticKind::PackedCmpLeF32x4 => return self.rows.packed_cmple_f32x4,
            MachineSemanticKind::PackedCmpEqF64x2 => return self.rows.packed_cmpeq_f64x2,
            MachineSemanticKind::PackedCmpLtF64x2 => return self.rows.packed_cmplt_f64x2,
            MachineSemanticKind::PackedCmpLeF64x2 => return self.rows.packed_cmple_f64x2,
            MachineSemanticKind::PackedMulHighI16x8 => return self.rows.packed_mul_high_i16x8,
            MachineSemanticKind::PackedMulHighRoundScaleI16x8 => {
                return self.rows.packed_mul_high_round_scale_i16x8;
            }
            MachineSemanticKind::PackedAddU64x2 => return self.rows.packed_add_u64x2,
            MachineSemanticKind::PackedSubU64x2 => return self.rows.packed_sub_u64x2,
            MachineSemanticKind::PackedMaxI16x8 => return self.rows.packed_max_i16x8,
            MachineSemanticKind::PackedCmpEqI16x8 => return self.rows.packed_cmpeq_i16x8,
            MachineSemanticKind::PackedSaturatingAddU8x16 => {
                return self.rows.packed_saturating_add_u8x16;
            }
            MachineSemanticKind::PackedSaturatingSubU8x16 => {
                return self.rows.packed_saturating_sub_u8x16;
            }
            MachineSemanticKind::PackedSaturatingAddI8x16 => {
                return self.rows.packed_saturating_add_i8x16;
            }
            MachineSemanticKind::PackedSaturatingSubI8x16 => {
                return self.rows.packed_saturating_sub_i8x16;
            }
            MachineSemanticKind::PackedSaturatingAddI16x8 => {
                return self.rows.packed_saturating_add_i16x8;
            }
            MachineSemanticKind::PackedSaturatingSubI16x8 => {
                return self.rows.packed_saturating_sub_i16x8;
            }
            MachineSemanticKind::PackedSaturatingAddU16x8 => {
                return self.rows.packed_saturating_add_u16x8;
            }
            MachineSemanticKind::PackedSaturatingSubU16x8 => {
                return self.rows.packed_saturating_sub_u16x8;
            }
            MachineSemanticKind::PackedMinI8x16 => return self.rows.packed_min_i8x16,
            MachineSemanticKind::PackedMaxI8x16 => return self.rows.packed_max_i8x16,
            MachineSemanticKind::PackedMinU16x8 => return self.rows.packed_min_u16x8,
            MachineSemanticKind::PackedMaxU16x8 => return self.rows.packed_max_u16x8,
            MachineSemanticKind::PackedMinI32x4 => return self.rows.packed_min_i32x4,
            MachineSemanticKind::PackedMaxI32x4 => return self.rows.packed_max_i32x4,
            MachineSemanticKind::PackedMinU32x4 => return self.rows.packed_min_u32x4,
            MachineSemanticKind::PackedMaxU32x4 => return self.rows.packed_max_u32x4,
            MachineSemanticKind::PackedAvgU8x16 => return self.rows.packed_avg_u8x16,
            MachineSemanticKind::PackedAvgU16x8 => return self.rows.packed_avg_u16x8,
            MachineSemanticKind::PackedMulHighU16x8 => return self.rows.packed_mul_high_u16x8,
            MachineSemanticKind::PackedMulAddWordsToI32x4
            | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8 => {
                return self.rows.packed_mul_add_words_to_i32x4;
            }
            MachineSemanticKind::PackedCmpEqU64x2 => return self.rows.packed_cmpeq_u64x2,
            MachineSemanticKind::PackedCmpGtI64x2 => return self.rows.packed_cmpgt_i64x2,
            MachineSemanticKind::PackedMulI32x4 => return self.rows.packed_mul_i32x4,
            MachineSemanticKind::PackedShiftRightArithmeticI32x4 => {
                return self.rows.packed_shift_right_i32x4;
            }
            MachineSemanticKind::PackedWidenI16x4ToI32x4 => {
                return self.rows.packed_widen_i16x4_to_i32x4;
            }
            MachineSemanticKind::PackedNarrowI32x4ToI16x4Saturating => {
                return self.rows.packed_narrow_i32x4_to_i16x4_saturating;
            }
            MachineSemanticKind::PackedSubI32x4 => return self.rows.packed_sub_i32x4,
            MachineSemanticKind::PackedPackI32x4PairToI16x8Saturating => {
                return self.rows.packed_pack_i32x4_pair_to_i16x8_saturating;
            }
            MachineSemanticKind::PackedDeinterleave3U8x16 => {
                return self.rows.packed_deinterleave3_u8x16;
            }
            MachineSemanticKind::PackedInterleave3U8x16 => {
                return self.rows.packed_interleave3_u8x16;
            }
            MachineSemanticKind::PackedConcatU8x8
            | MachineSemanticKind::PackedWidenAddU8x8ToI16x8
            | MachineSemanticKind::PackedWidenAddLowU8x16ToI16x8
            | MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8 => {
                return self.rows.packed_concat_u8x8;
            }
            MachineSemanticKind::PackedDeinterleave4U8x16 => {
                return self.rows.packed_deinterleave4_u8x16;
            }
            MachineSemanticKind::PackedNarrowPairI16x8ToU8x16Saturating => {
                return self.rows.packed_narrow_pair_i16x8_to_u8x16_saturating;
            }
            MachineSemanticKind::PackedInterleave4U8x16 => {
                return self.rows.packed_interleave4_u8x16;
            }
            MachineSemanticKind::PackedInterleave4U8x8 => {
                return self.rows.packed_interleave4_u8x8;
            }
            MachineSemanticKind::PackedWidenDupU8x4ToI16x8 => {
                return self.rows.packed_widen_dup_u8x4_to_i16x8;
            }
            MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4 => {
                return self.rows.packed_rounding_shift_right_i32x4;
            }
            MachineSemanticKind::PackedWidenLowI16x8ToI32x4 => {
                return self.rows.packed_widen_low_i16x8_to_i32x4;
            }
            MachineSemanticKind::PackedWidenHighI16x8ToI32x4 => {
                return self.rows.packed_widen_high_i16x8_to_i32x4;
            }
            MachineSemanticKind::PackedLoad128 => return self.rows.packed_load_128,
            MachineSemanticKind::PackedStore128 => return self.rows.packed_store_128,
            MachineSemanticKind::PackedUdotAddU8x16ToU32x4
            | MachineSemanticKind::PackedSdotAddI8x16ToI32x4 => {
                return self.rows.packed_dot_add_u8x16_to_u32x4;
            }
            MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4 => {
                return self.rows.packed_usdot_add_u8_i8x16_to_i32x4;
            }
            MachineSemanticKind::PackedUdotAddU8x16ToU32x4Reg
            | MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg => {
                return self.rows.packed_dot_add_u8x16_to_u32x4_reg;
            }
            MachineSemanticKind::PackedUsdotAddU8I8x16ToI32x4Reg => {
                return self.rows.packed_usdot_add_u8_i8x16_to_i32x4_reg;
            }
            MachineSemanticKind::PackedLoad64ZeroExtend => {
                return self.rows.packed_load_64_zero_extend;
            }
            MachineSemanticKind::PackedStore64 => return self.rows.packed_store_64,
            MachineSemanticKind::PackedLoad32ZeroExtend => {
                return self.rows.packed_load_32_zero_extend;
            }
            MachineSemanticKind::PackedStore32 => return self.rows.packed_store_32,
            MachineSemanticKind::PackedLoad32ZeroExtendIndexed
            | MachineSemanticKind::PackedLoad128Indexed => {
                return self.rows.packed_load32_indexed;
            }
            MachineSemanticKind::PackedLoad32ScaledIndexed => {
                return if self.rows.packed_binary_128_tied_left_reg.is_some() {
                    self.rows.packed_load32_indexed
                } else {
                    None
                };
            }
            MachineSemanticKind::PackedStore32Indexed
            | MachineSemanticKind::PackedStore128Indexed => {
                return self.rows.packed_store32_indexed;
            }
            MachineSemanticKind::PackedStore64Indexed => return self.rows.packed_store64_indexed,
            MachineSemanticKind::PackedLoad64ZeroExtendIndexed => {
                return self.rows.packed_load64_zero_extend_indexed;
            }
            MachineSemanticKind::PackedLoad128Pair => return self.rows.packed_load128_pair,
            MachineSemanticKind::PackedStore128Pair => return self.rows.packed_store128_pair,
            MachineSemanticKind::PackedStore128Streaming => {
                return self.rows.packed_store_128_streaming;
            }
            MachineSemanticKind::PackedMaterializeZero => {
                return self.rows.packed_materialize_zero;
            }
            MachineSemanticKind::PackedFromGpr64ZeroExtend => {
                return self.rows.packed_from_gpr64_zero_extend;
            }
            MachineSemanticKind::PackedBroadcastGpr => {
                return self.rows.packed_broadcast_gpr;
            }
            // A constant-lane extract has the same register shape as the
            // low-half transfer: one 128-bit vector use and one GPR definition.
            MachineSemanticKind::PackedToGpr64 | MachineSemanticKind::PackedLaneToGpr => {
                return self.rows.packed_to_gpr64;
            }
            MachineSemanticKind::PackedHighToGpr64 => {
                return self.rows.packed_high_to_gpr64;
            }
            MachineSemanticKind::PackedMovemaskU8x16Reg => {
                return self.rows.packed_movemask_u8x16_reg;
            }
            MachineSemanticKind::PackedMovemaskU8x32Reg => {
                return self.rows.packed_movemask_u8x32_reg;
            }
            MachineSemanticKind::CountOnesU64 => {
                return self.rows.count_ones_u64;
            }
            MachineSemanticKind::CountOnesU32 => {
                return self.rows.count_ones_u32;
            }
            MachineSemanticKind::PackedMovemaskU32x4Reg => {
                return self.rows.packed_movemask_u32x4_reg;
            }
            MachineSemanticKind::PackedMovemaskU64x2Reg => {
                return self.rows.packed_movemask_u64x2_reg;
            }
            MachineSemanticKind::Float64ToVector128 => {
                return self.rows.float64_to_vector128;
            }
            MachineSemanticKind::Vector128ToFloat64 => {
                return self.rows.vector128_to_float64;
            }
            MachineSemanticKind::MaterializeScalarFloatImmediate => {
                return self.rows.materialize_scalar_float_immediate;
            }
            MachineSemanticKind::PackedFromGpr64Pair => {
                return self.rows.packed_from_gpr64_pair;
            }
            MachineSemanticKind::PackedAddI16x8Reg => return self.rows.packed_add_i16x8_reg,
            MachineSemanticKind::PackedSubI16x8Reg => return self.rows.packed_sub_i16x8_reg,
            MachineSemanticKind::PackedShiftRightArithmeticI16x8Reg => {
                return self.rows.packed_shift_right_i16x8_reg;
            }
            MachineSemanticKind::PackedShuffleI16x8Reg => {
                return self.rows.packed_shuffle_i16x8_reg;
            }
            MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg => {
                return self.rows.packed_widen_high_u8x16_to_i16x8_reg;
            }
            MachineSemanticKind::PackedWidenMulHighU8x16ToU16x8Reg => {
                return self.rows.packed_widen_mul_high_u8x16_to_u16x8_reg;
            }
            MachineSemanticKind::PackedWidenMulAddHighU8x16ToU16x8Reg => {
                return self.rows.packed_widen_mul_add_high_u8x16_to_u16x8_reg;
            }
            MachineSemanticKind::PackedWidenU8x8ToI16x8Reg => {
                return self.rows.packed_widen_u8x8_to_i16x8_reg;
            }
            MachineSemanticKind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                return self.rows.packed_narrow_i16x8_to_u8x8_saturating_reg;
            }
            MachineSemanticKind::PackedAddU8x16Reg
            | MachineSemanticKind::PackedUnpackLowBytesU8x16Reg
            | MachineSemanticKind::PackedUnpackHighBytesU8x16Reg => {
                return self.rows.packed_add_u8x16_reg;
            }
            MachineSemanticKind::PackedMinI16x8Reg => return self.rows.packed_min_i16x8_reg,
            MachineSemanticKind::PackedCmpGtI16x8Reg => {
                return self.rows.packed_cmpgt_i16x8_reg;
            }
            MachineSemanticKind::PackedBitAndI16x8Reg => {
                return self.rows.packed_bit_and_i16x8_reg;
            }
            MachineSemanticKind::PackedBitAndNotI16x8Reg => {
                return self.rows.packed_bit_andnot_i16x8_reg;
            }
            MachineSemanticKind::PackedAbsI16x8Reg => return self.rows.packed_abs_i16x8_reg,
            MachineSemanticKind::PackedAbsI8x16Reg => return self.rows.packed_abs_i8x16_reg,
            MachineSemanticKind::PackedAbsI32x4Reg => return self.rows.packed_abs_i32x4_reg,
            MachineSemanticKind::PackedSqrtF32x4Reg => return self.rows.packed_sqrt_f32x4_reg,
            MachineSemanticKind::PackedSqrtF64x2Reg => return self.rows.packed_sqrt_f64x2_reg,
            MachineSemanticKind::PackedConvertF16x4ToF32x4Reg
            | MachineSemanticKind::PackedConvertF32x4ToF16x4Reg => {
                return self.rows.packed_convert_f16x4_f32x4_reg;
            }
            MachineSemanticKind::PackedConvertI32x4ToF32x4Reg => {
                return self.rows.packed_convert_i32x4_to_f32x4_reg;
            }
            MachineSemanticKind::PackedConvertF32x4ToI32x4SaturatingReg => {
                return self.rows.packed_convert_f32x4_to_i32x4_saturating_reg;
            }
            MachineSemanticKind::PackedAlignRightBytesU8x16Reg => {
                return self.rows.packed_align_right_bytes_u8x16_reg;
            }
            MachineSemanticKind::PackedShiftLeftI16x8Reg => {
                return self.rows.packed_shift_left_i16x8_reg;
            }
            MachineSemanticKind::PackedShiftRightLogicalI16x8Reg => {
                return self.rows.packed_shift_right_logical_i16x8_reg;
            }
            MachineSemanticKind::PackedShiftLeftU64x2Reg => {
                return self.rows.packed_shift_left_u64x2_reg;
            }
            MachineSemanticKind::PackedShiftRightLogicalU64x2Reg => {
                return self.rows.packed_shift_right_logical_u64x2_reg;
            }
            MachineSemanticKind::PackedShiftLeftBytesU8x16Reg => {
                return self.rows.packed_shift_left_bytes_u8x16_reg;
            }
            MachineSemanticKind::PackedShiftRightBytesU8x16Reg => {
                return self.rows.packed_shift_right_bytes_u8x16_reg;
            }
            MachineSemanticKind::PackedShuffleU32x4Reg => {
                return self.rows.packed_shuffle_u32x4_reg;
            }
            MachineSemanticKind::PackedAddU32x4Reg => return self.rows.packed_add_u32x4_reg,
            MachineSemanticKind::PackedUdotU8x16ToU32x4Reg => {
                return self.rows.packed_udot_u8x16_to_u32x4_reg;
            }
            MachineSemanticKind::PackedBitXorU64x2Reg => return self.rows.packed_bit_xor_u64x2_reg,
            MachineSemanticKind::PackedClmulStepU64x2Reg => {
                return self.rows.packed_clmul_step_u64x2_reg;
            }
            MachineSemanticKind::PackedClmulXorU64x2Reg => {
                return self.rows.packed_clmul_xor_u64x2_reg;
            }
            MachineSemanticKind::PackedAddF32x4Reg => return self.rows.packed_add_f32x4_reg,
            MachineSemanticKind::ScalarFloatBinaryReg => return self.rows.scalar_float_binary_reg,
            MachineSemanticKind::ScalarFloatUnaryReg => return self.rows.scalar_float_unary_reg,
            MachineSemanticKind::ScalarFloatCompareReg => {
                return self.rows.scalar_float_compare_reg;
            }
            MachineSemanticKind::ScalarFloatCompareFlags => {
                return self.rows.scalar_float_compare_flags;
            }
            MachineSemanticKind::SelectI64 => {
                return self.rows.select_i64;
            }
            MachineSemanticKind::ConditionalCompareI64 => {
                return self.rows.conditional_compare_i64;
            }
            MachineSemanticKind::ConditionalCompareI64Immediate => {
                return self.rows.conditional_compare_i64_immediate;
            }
            MachineSemanticKind::BranchIfNonZeroI64 | MachineSemanticKind::BranchIfZeroI64 => {
                return self.rows.branch_if_zero;
            }
            MachineSemanticKind::Load8Frame => return self.rows.load8_frame,
            MachineSemanticKind::Load16Frame => return self.rows.load16_frame,
            MachineSemanticKind::Load32Frame => return self.rows.load32_frame,
            MachineSemanticKind::Load64Frame => return self.rows.load64_frame,
            MachineSemanticKind::Store8Frame => return self.rows.store8_frame,
            MachineSemanticKind::Store16Frame => return self.rows.store16_frame,
            MachineSemanticKind::Store32Frame => return self.rows.store32_frame,
            MachineSemanticKind::PackedLoad256Frame => return self.rows.packed_load_256_frame,
            MachineSemanticKind::PackedLoad512Frame => return self.rows.packed_load_512_frame,
            MachineSemanticKind::PackedLoad128Frame => return self.rows.packed_load_128_frame,
            MachineSemanticKind::PackedStore256Frame => return self.rows.packed_store_256_frame,
            MachineSemanticKind::PackedStore512Frame => return self.rows.packed_store_512_frame,
            MachineSemanticKind::PackedStore128Frame => return self.rows.packed_store_128_frame,
            MachineSemanticKind::PackedLoad128FramePair => {
                return self.rows.packed_load_128_frame_pair;
            }
            MachineSemanticKind::PackedStore128FramePair => {
                return self.rows.packed_store_128_frame_pair;
            }
            MachineSemanticKind::LoadFloat64Frame => return self.rows.load_float64_frame,
            MachineSemanticKind::StoreFloat64Frame => return self.rows.store_float64_frame,
            MachineSemanticKind::ExactMultiplyI64Immediate
            | MachineSemanticKind::WrappingMultiplyI64Immediate => {
                return self.rows.multiply_i64_immediate;
            }
            MachineSemanticKind::MultiplyAddI64 => return self.rows.multiply_add_i64,
            MachineSemanticKind::CompareShiftedI64
            | MachineSemanticKind::TestShiftedI64
            | MachineSemanticKind::CompareShiftedI32
            | MachineSemanticKind::TestShiftedI32 => {
                return match self.rows.multiply_add_i64 {
                    Some(_) => Some(self.rows.compare_i64),
                    None => None,
                };
            }
            MachineSemanticKind::ShiftedAluI32 | MachineSemanticKind::ShiftedAluI64 => {
                return match self.rows.multiply_add_i64 {
                    Some(_) => Some(self.rows.add_i64),
                    None => None,
                };
            }
            MachineSemanticKind::ExtractBitsU64 => {
                return match self.rows.multiply_add_i64 {
                    Some(_) => Some(self.rows.extend_integer_word),
                    None => None,
                };
            }
            MachineSemanticKind::Bmi1TrailingZerosU64
            | MachineSemanticKind::Bmi1TrailingZerosU32
            | MachineSemanticKind::Bmi1BlsrI64
            | MachineSemanticKind::Sse42CountOnesU64
            | MachineSemanticKind::Sse42CountOnesU32 => {
                return match self.rows.packed_copy_256_reg {
                    Some(_) => Some(self.rows.extend_integer_word),
                    None => None,
                };
            }
            MachineSemanticKind::Bmi1AndnI64 | MachineSemanticKind::Bmi2BzhiU64 => {
                return if self.rows.packed_copy_256_reg.is_some() {
                    Some(self.rows.subtract_i64)
                } else {
                    None
                };
            }
            MachineSemanticKind::Bmi2WrappingShiftI64 | MachineSemanticKind::Bmi2ExactShiftI64 => {
                return match self.rows.packed_copy_256_reg {
                    Some(_) => Some(self.rows.add_i64),
                    None => None,
                };
            }
            MachineSemanticKind::CopyFloat64 => return self.rows.copy_float64,
            MachineSemanticKind::PackedSubF32x4Reg => return self.rows.packed_sub_f32x4_reg,
            MachineSemanticKind::PackedMulF32x4Reg => return self.rows.packed_mul_f32x4_reg,
            MachineSemanticKind::PackedFmaF32x4Reg => return self.rows.packed_fma_f32x4_reg,
            MachineSemanticKind::PackedFmaF64x2Reg => return self.rows.packed_fma_f64x2_reg,
            MachineSemanticKind::PackedTableLookup2U8x16Reg => {
                return self.rows.packed_table_lookup_2_u8x16_reg;
            }
            MachineSemanticKind::PackedDifferenceReg => return self.rows.packed_difference_reg,
            MachineSemanticKind::PackedAbsDiffI16x8Reg => {
                return self.rows.packed_abs_diff_i16x8_reg;
            }
            MachineSemanticKind::PackedBitSelectI16x8Reg => {
                return self.rows.packed_bit_select_i16x8_reg;
            }
            MachineSemanticKind::PackedMulI16x8Reg => return self.rows.packed_mul_i16x8_reg,
            MachineSemanticKind::PackedTblU8x16Reg => return self.rows.packed_tbl_u8x16_reg,
            MachineSemanticKind::PackedSanitizeTblIndicesU8x16Reg => {
                return self.rows.packed_sanitize_tbl_indices_u8x16_reg;
            }
            MachineSemanticKind::PackedTblU8x16RawReg => return self.rows.packed_tbl_u8x16_raw_reg,
            MachineSemanticKind::PackedMulHighRoundScaleI16x8RawReg => {
                return if self.rows.vzeroupper.is_some() {
                    self.rows.packed_tbl_u8x16_raw_reg
                } else {
                    None
                };
            }
            MachineSemanticKind::PackedBitOrU8x16Reg => return self.rows.packed_bit_or_u8x16_reg,
            MachineSemanticKind::PackedCmpEqU8x16Reg => return self.rows.packed_cmpeq_u8x16_reg,
            MachineSemanticKind::PackedCmpGtI8x16Reg => return self.rows.packed_cmpgt_i8x16_reg,
            MachineSemanticKind::PackedBitAndU8x16Reg => return self.rows.packed_bit_and_u8x16_reg,
            MachineSemanticKind::PackedShiftLeftU32x4Reg => {
                return self.rows.packed_shift_left_u32x4_reg;
            }
            MachineSemanticKind::PackedShiftRightLogicalU32x4Reg => {
                return self.rows.packed_shift_right_logical_u32x4_reg;
            }
            MachineSemanticKind::PackedBitAndU32x4Reg => return self.rows.packed_bit_and_u32x4_reg,
            MachineSemanticKind::PackedBitAndNotU32x4Reg => {
                return self.rows.packed_bit_andnot_u32x4_reg;
            }
            MachineSemanticKind::PackedBitXorU32x4Reg => return self.rows.packed_bit_xor_u32x4_reg,
            MachineSemanticKind::PackedBitOrU32x4Reg => return self.rows.packed_bit_or_u32x4_reg,
            MachineSemanticKind::PackedSubU8x16Reg => return self.rows.packed_sub_u8x16_reg,
            MachineSemanticKind::PackedMinU8x16Reg => return self.rows.packed_min_u8x16_reg,
            MachineSemanticKind::PackedMaxU8x16Reg => return self.rows.packed_max_u8x16_reg,
            MachineSemanticKind::PackedCmpEqU32x4Reg => return self.rows.packed_cmpeq_u32x4_reg,
            MachineSemanticKind::PackedCmpGtI32x4Reg => return self.rows.packed_cmpgt_i32x4_reg,
            MachineSemanticKind::PackedDivF32x4Reg => return self.rows.packed_div_f32x4_reg,
            MachineSemanticKind::PackedAddF64x2Reg => return self.rows.packed_add_f64x2_reg,
            MachineSemanticKind::PackedSubF64x2Reg => return self.rows.packed_sub_f64x2_reg,
            MachineSemanticKind::PackedMulF64x2Reg => return self.rows.packed_mul_f64x2_reg,
            MachineSemanticKind::PackedDivF64x2Reg => return self.rows.packed_div_f64x2_reg,
            MachineSemanticKind::PackedMinF32x4Reg => return self.rows.packed_min_f32x4_reg,
            MachineSemanticKind::PackedMaxF32x4Reg => return self.rows.packed_max_f32x4_reg,
            MachineSemanticKind::PackedMinF64x2Reg => return self.rows.packed_min_f64x2_reg,
            MachineSemanticKind::PackedMaxF64x2Reg => return self.rows.packed_max_f64x2_reg,
            MachineSemanticKind::PackedNegF32x4Reg => return self.rows.packed_neg_f32x4_reg,
            MachineSemanticKind::PackedBitSelectF32x4Reg => {
                return self.rows.packed_bit_select_f32x4_reg;
            }
            MachineSemanticKind::PackedCmpEqF32x4Reg => return self.rows.packed_cmpeq_f32x4_reg,
            MachineSemanticKind::PackedCmpLtF32x4Reg => return self.rows.packed_cmplt_f32x4_reg,
            MachineSemanticKind::PackedCmpLeF32x4Reg => return self.rows.packed_cmple_f32x4_reg,
            MachineSemanticKind::PackedCmpEqF64x2Reg => return self.rows.packed_cmpeq_f64x2_reg,
            MachineSemanticKind::PackedCmpLtF64x2Reg => return self.rows.packed_cmplt_f64x2_reg,
            MachineSemanticKind::PackedCmpLeF64x2Reg => return self.rows.packed_cmple_f64x2_reg,
            MachineSemanticKind::PackedMulHighI16x8Reg => {
                return self.rows.packed_mul_high_i16x8_reg;
            }
            MachineSemanticKind::PackedMulHighRoundScaleI16x8Reg => {
                return self.rows.packed_mul_high_round_scale_i16x8_reg;
            }
            MachineSemanticKind::PackedMulHighRoundScaleI16x16Reg
            | MachineSemanticKind::PackedAbsDiffI16x16Reg => {
                return self.rows.packed_mul_high_round_scale_i16x16_reg;
            }
            MachineSemanticKind::PackedAddU64x2Reg => return self.rows.packed_add_u64x2_reg,
            MachineSemanticKind::PackedSubU64x2Reg => return self.rows.packed_sub_u64x2_reg,
            MachineSemanticKind::PackedMaxI16x8Reg => return self.rows.packed_max_i16x8_reg,
            MachineSemanticKind::PackedCmpEqI16x8Reg => return self.rows.packed_cmpeq_i16x8_reg,
            MachineSemanticKind::PackedSaturatingAddU8x16Reg => {
                return self.rows.packed_saturating_add_u8x16_reg;
            }
            MachineSemanticKind::PackedSaturatingSubU8x16Reg => {
                return self.rows.packed_saturating_sub_u8x16_reg;
            }
            MachineSemanticKind::PackedSaturatingAddI8x16Reg => {
                return self.rows.packed_saturating_add_i8x16_reg;
            }
            MachineSemanticKind::PackedSaturatingSubI8x16Reg => {
                return self.rows.packed_saturating_sub_i8x16_reg;
            }
            MachineSemanticKind::PackedSaturatingAddI16x8Reg => {
                return self.rows.packed_saturating_add_i16x8_reg;
            }
            MachineSemanticKind::PackedSaturatingSubI16x8Reg => {
                return self.rows.packed_saturating_sub_i16x8_reg;
            }
            MachineSemanticKind::PackedSaturatingAddU16x8Reg => {
                return self.rows.packed_saturating_add_u16x8_reg;
            }
            MachineSemanticKind::PackedSaturatingSubU16x8Reg => {
                return self.rows.packed_saturating_sub_u16x8_reg;
            }
            MachineSemanticKind::PackedMinI8x16Reg => return self.rows.packed_min_i8x16_reg,
            MachineSemanticKind::PackedMaxI8x16Reg => return self.rows.packed_max_i8x16_reg,
            MachineSemanticKind::PackedMinU16x8Reg => return self.rows.packed_min_u16x8_reg,
            MachineSemanticKind::PackedMaxU16x8Reg => return self.rows.packed_max_u16x8_reg,
            MachineSemanticKind::PackedMinI32x4Reg => return self.rows.packed_min_i32x4_reg,
            MachineSemanticKind::PackedMaxI32x4Reg => return self.rows.packed_max_i32x4_reg,
            MachineSemanticKind::PackedMinU32x4Reg => return self.rows.packed_min_u32x4_reg,
            MachineSemanticKind::PackedMaxU32x4Reg => return self.rows.packed_max_u32x4_reg,
            MachineSemanticKind::PackedAvgU8x16Reg => return self.rows.packed_avg_u8x16_reg,
            MachineSemanticKind::PackedAvgU16x8Reg => return self.rows.packed_avg_u16x8_reg,
            MachineSemanticKind::PackedMulHighU16x8Reg => {
                return self.rows.packed_mul_high_u16x8_reg;
            }
            MachineSemanticKind::PackedMulAddWordsToI32x4Reg
            | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x8Reg => {
                return self.rows.packed_mul_add_words_to_i32x4_reg;
            }
            MachineSemanticKind::PackedCmpEqU64x2Reg => return self.rows.packed_cmpeq_u64x2_reg,
            MachineSemanticKind::PackedCmpGtI64x2Reg => return self.rows.packed_cmpgt_i64x2_reg,
            MachineSemanticKind::PackedMulI32x4Reg => return self.rows.packed_mul_i32x4_reg,
            MachineSemanticKind::PackedShiftRightArithmeticI32x4Reg => {
                return self.rows.packed_shift_right_i32x4_reg;
            }
            MachineSemanticKind::PackedWidenI16x4ToI32x4Reg => {
                return self.rows.packed_widen_i16x4_to_i32x4_reg;
            }
            MachineSemanticKind::PackedNarrowI32x4ToI16x4SaturatingReg => {
                return self.rows.packed_narrow_i32x4_to_i16x4_saturating_reg;
            }
            MachineSemanticKind::PackedNarrowI32x4ToI16x4WrappingReg => {
                return self.rows.packed_narrow_i32x4_to_i16x4_wrapping_reg;
            }
            MachineSemanticKind::PackedSubI32x4Reg => return self.rows.packed_sub_i32x4_reg,
            MachineSemanticKind::PackedPackI32x4PairToI16x8SaturatingReg => {
                return self.rows.packed_pack_i32x4_pair_to_i16x8_saturating_reg;
            }
            MachineSemanticKind::PackedNarrowPairI16x8ToU8x16SaturatingReg => {
                return self.rows.packed_narrow_pair_i16x8_to_u8x16_saturating_reg;
            }
            MachineSemanticKind::PackedWidenDupU8x4ToI16x8Reg => {
                return self.rows.packed_widen_dup_u8x4_to_i16x8_reg;
            }
            MachineSemanticKind::PackedRoundingShiftRightArithmeticI32x4Reg => {
                return self.rows.packed_rounding_shift_right_i32x4_reg;
            }
            MachineSemanticKind::PackedWidenLowI16x8ToI32x4Reg => {
                return self.rows.packed_widen_low_i16x8_to_i32x4_reg;
            }
            MachineSemanticKind::PackedWidenHighI16x8ToI32x4Reg => {
                return self.rows.packed_widen_high_i16x8_to_i32x4_reg;
            }
            MachineSemanticKind::PackedWidenMulI16x4ToI32x4Reg
            | MachineSemanticKind::PackedWidenMulHighI16x8ToI32x4Reg
            | MachineSemanticKind::PackedWidenMulI32x2ToI64x2Reg
            | MachineSemanticKind::PackedWidenMulHighI32x4ToI64x2Reg
            | MachineSemanticKind::PackedWidenMulU32x2ToU64x2Reg
            | MachineSemanticKind::PackedWidenMulHighU32x4ToU64x2Reg => {
                return self.rows.packed_widen_mul_i16x4_to_i32x4_reg;
            }
            MachineSemanticKind::PackedWidenMulAddI16x4ToI32x4Reg
            | MachineSemanticKind::PackedWidenMulAddHighI16x8ToI32x4Reg
            | MachineSemanticKind::PackedWidenMulAddI32x2ToI64x2Reg
            | MachineSemanticKind::PackedWidenMulAddHighI32x4ToI64x2Reg
            | MachineSemanticKind::PackedWidenMulAddU32x2ToU64x2Reg
            | MachineSemanticKind::PackedWidenMulAddHighU32x4ToU64x2Reg => {
                return self.rows.packed_widen_mul_add_i16x4_to_i32x4_reg;
            }
            MachineSemanticKind::PackedMulAddI32x4Reg => return self.rows.packed_fma_f32x4_reg,
            MachineSemanticKind::PackedMulSubI32x4Reg => return self.rows.packed_fma_f32x4_reg,
            MachineSemanticKind::PackedMulAddI16x8Reg
            | MachineSemanticKind::PackedMulSubI16x8Reg
            | MachineSemanticKind::PackedWidenMulAddU8x8ToU16x8Reg => {
                return self.rows.packed_mul_add_i16x8_reg;
            }
            MachineSemanticKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg => {
                return self
                    .rows
                    .packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg;
            }
            MachineSemanticKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg
            | MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg => {
                return self.rows.packed_narrow_pair_i16x8_to_u8x16_saturating_reg;
            }
            MachineSemanticKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => {
                return self.rows.packed_narrow_i16x8_to_u8x8_saturating_reg;
            }
            MachineSemanticKind::PackedCopy128Reg => return self.rows.packed_copy_128_reg,
            MachineSemanticKind::VZeroUpper => return self.rows.vzeroupper,
            MachineSemanticKind::PackedLoad512 => return self.rows.packed_load_512,
            MachineSemanticKind::PackedStore512 => return self.rows.packed_store_512,
            MachineSemanticKind::PackedCopy512Reg => return self.rows.packed_copy_512_reg,
            MachineSemanticKind::PackedLoad256
            | MachineSemanticKind::PackedBroadcastLoad64To256
            | MachineSemanticKind::PackedBroadcastLoad128To256
            | MachineSemanticKind::PackedBroadcastGpr256 => return self.rows.packed_load_256,
            MachineSemanticKind::PackedStore256 => return self.rows.packed_store_256,
            MachineSemanticKind::PackedLoad256Indexed => return self.rows.packed_load_256_indexed,
            MachineSemanticKind::PackedStore256Indexed => {
                return self.rows.packed_store_256_indexed;
            }
            MachineSemanticKind::PackedExtractLow128Of256Reg
            | MachineSemanticKind::PackedExtractHigh128Of256Reg => {
                return self.rows.packed_extract_128_of_256_reg;
            }
            MachineSemanticKind::PackedCopy256Reg => return self.rows.packed_copy_256_reg,
            MachineSemanticKind::PackedMaterializeZero256 => {
                return self.rows.packed_materialize_zero_256;
            }
            MachineSemanticKind::PackedMaterializeZero512 => {
                return self.rows.packed_materialize_zero_512;
            }
            MachineSemanticKind::PackedSplatF32x8Reg => return self.rows.packed_splat_f32x8_reg,
            MachineSemanticKind::PackedAddF32x8Reg => return self.rows.packed_add_f32x8_reg,
            MachineSemanticKind::PackedSubF32x8Reg => return self.rows.packed_sub_f32x8_reg,
            MachineSemanticKind::PackedMulF32x8Reg => return self.rows.packed_mul_f32x8_reg,
            MachineSemanticKind::PackedFmaF32x8Reg => return self.rows.packed_fma_f32x8_reg,
            MachineSemanticKind::PackedSdotAddI8x32ToI32x8Reg => {
                return self.rows.packed_sdot_add_i8x32_to_i32x8_reg;
            }
            MachineSemanticKind::PackedAvxVnniDotAddU8I8x32Reg => {
                return self.rows.packed_avx_vnni_dot_add_u8_i8x32_reg;
            }
            MachineSemanticKind::PackedUsdotAddU8I8x32ToI32x8Reg => {
                return self.rows.packed_usdot_add_u8_i8x32_to_i32x8_reg;
            }
            MachineSemanticKind::PackedConvertF16x8ToF32x8Reg => {
                return self.rows.packed_convert_f16x8_to_f32x8_reg;
            }
            MachineSemanticKind::PackedConvertF32x8ToF16x8Reg => {
                return self.rows.packed_convert_f32x8_to_f16x8_reg;
            }
            MachineSemanticKind::PackedHsumF32x8ToF32Reg => {
                return self.rows.packed_hsum_f32x8_to_f32_reg;
            }
            MachineSemanticKind::PackedAddI16x16Reg
            | MachineSemanticKind::PackedSubI16x16Reg
            | MachineSemanticKind::PackedMaddI16x16ToI32x8Reg
            | MachineSemanticKind::PackedAddI32x8Reg
            | MachineSemanticKind::PackedMinI32x8Reg
            | MachineSemanticKind::PackedMaxI32x8Reg
            | MachineSemanticKind::PackedPermuteVarI32x8Reg
            | MachineSemanticKind::PackedMinI16x16Reg
            | MachineSemanticKind::PackedMaxI16x16Reg
            | MachineSemanticKind::PackedCmpGtI16x16Reg
            | MachineSemanticKind::PackedCmpF32x8Reg
            | MachineSemanticKind::PackedAndNotU8x32Reg
            | MachineSemanticKind::PackedSubI32x8Reg
            | MachineSemanticKind::PackedMulI32x8Reg
            | MachineSemanticKind::PackedPackI32x8ToI16x16Reg
            | MachineSemanticKind::PackedNarrowI16x16ToU8x32Reg
            | MachineSemanticKind::PackedAddU8x32Reg
            | MachineSemanticKind::PackedSubU8x32Reg
            | MachineSemanticKind::PackedSaturatingAddU8x32Reg
            | MachineSemanticKind::PackedSaturatingSubU8x32Reg
            | MachineSemanticKind::PackedSaturatingAddI16x16Reg
            | MachineSemanticKind::PackedSaturatingSubI16x16Reg
            | MachineSemanticKind::PackedXorU8x32Reg
            | MachineSemanticKind::PackedAndU8x32Reg
            | MachineSemanticKind::PackedOrU8x32Reg
            | MachineSemanticKind::PackedSaturatingAddI8x32Reg
            | MachineSemanticKind::PackedSaturatingAddU16x16Reg
            | MachineSemanticKind::PackedSaturatingSubU16x16Reg
            | MachineSemanticKind::PackedCmpEqI16x16Reg
            | MachineSemanticKind::PackedAddI64x4Reg
            | MachineSemanticKind::PackedSubI64x4Reg
            | MachineSemanticKind::PackedCmpEqI64x4Reg
            | MachineSemanticKind::PackedCmpGtI64x4Reg
            | MachineSemanticKind::PackedSaturatingSubI8x32Reg
            | MachineSemanticKind::PackedMinI8x32Reg
            | MachineSemanticKind::PackedMaxI8x32Reg
            | MachineSemanticKind::PackedCmpGtI8x32Reg
            | MachineSemanticKind::PackedMinU8x32Reg
            | MachineSemanticKind::PackedShuffleBytesU8x32Reg
            | MachineSemanticKind::PackedMaxU8x32Reg
            | MachineSemanticKind::PackedEqualU8x32Reg
            | MachineSemanticKind::PackedUnpackLowWordsI16x16Reg
            | MachineSemanticKind::PackedUnpackHighWordsI16x16Reg
            | MachineSemanticKind::PackedPackInLanesI32x8ToI16x16Reg
            | MachineSemanticKind::PackedUnpackLowDoublewordsI16x16Reg
            | MachineSemanticKind::PackedUnpackHighDoublewordsI16x16Reg
            | MachineSemanticKind::PackedUnpackLowQuadwordsI16x16Reg
            | MachineSemanticKind::PackedUnpackHighQuadwordsI16x16Reg
            | MachineSemanticKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | MachineSemanticKind::PackedBlendHalvesI256Reg
            | MachineSemanticKind::PackedMulI16x16Reg
            | MachineSemanticKind::PackedMulHighI16x16Reg
            | MachineSemanticKind::PackedMulHighRoundScaleI16x16RawReg
            | MachineSemanticKind::PackedMulAddBytesU8I8SatToI16x16Reg
            | MachineSemanticKind::PackedAlignRightBytesU8x32Reg
            | MachineSemanticKind::PackedPermute2x128I16x16Reg
            | MachineSemanticKind::PackedUnpackLowBytesU8x32Reg
            | MachineSemanticKind::PackedUnpackHighBytesU8x32Reg => {
                return self.rows.packed_add_f32x8_reg;
            }
            MachineSemanticKind::PackedMinF32x8Reg | MachineSemanticKind::PackedMaxF32x8Reg => {
                return self.rows.packed_binary_256_clobber_ymm0_3_reg;
            }
            MachineSemanticKind::PackedConvertF32x8ToI32x8SaturatingReg => {
                return self.rows.packed_unary_256_clobber_ymm0_3_reg;
            }
            MachineSemanticKind::PackedInsertHigh128Of256Reg => {
                return self.rows.packed_insert_high_128_of_256_reg;
            }
            MachineSemanticKind::PackedSraI16x16Reg
            | MachineSemanticKind::PackedSraI32x8Reg
            | MachineSemanticKind::PackedSllI32x8Reg
            | MachineSemanticKind::PackedSrlI32x8Reg
            | MachineSemanticKind::PackedSllI16x16Reg
            | MachineSemanticKind::PackedSrlI16x16Reg
            | MachineSemanticKind::PackedConvertI32x8ToF32x8Reg
            | MachineSemanticKind::PackedWidenLowInLanesU8x32Reg
            | MachineSemanticKind::PackedWidenHighInLanesU8x32Reg
            | MachineSemanticKind::PackedAbsI8x32Reg
            | MachineSemanticKind::PackedAbsI16x16Reg
            | MachineSemanticKind::PackedAbsI32x8Reg => {
                return self.rows.packed_copy_256_reg;
            }
            MachineSemanticKind::PackedWidenU8x16ToI16x16Reg
            | MachineSemanticKind::PackedWidenI16x8ToI32x8Reg
            | MachineSemanticKind::PackedWidenU8x8ToI32x8Reg => {
                return self.rows.packed_splat_f32x8_reg;
            }
            MachineSemanticKind::PackedConcatU8x8Reg => return self.rows.packed_concat_u8x8_reg,
            MachineSemanticKind::PackedWidenAddU8x8ToI16x8Reg
            | MachineSemanticKind::PackedWidenAddHighU8x16ToI16x8Reg
            | MachineSemanticKind::PackedWidenMulU8x8ToU16x8Reg
            | MachineSemanticKind::PackedCmpGeU16x8Reg
            | MachineSemanticKind::PackedCmpGtU16x8Reg
            | MachineSemanticKind::PackedSubHalvingU16x8Reg => {
                return self.rows.packed_abs_diff_i16x8_reg;
            }
            MachineSemanticKind::PackedShiftLanesI16x8Reg
            | MachineSemanticKind::PackedShiftLanesU16x8Reg => {
                return self.rows.packed_shift_lanes_i16x8_reg;
            }
            MachineSemanticKind::PackedShiftLeftUniformI16x8Reg
            | MachineSemanticKind::PackedSseBinary128Reg => {
                return self.rows.packed_binary_128_tied_left_reg;
            }
            MachineSemanticKind::PackedVexShiftLeftUniformI16x8Reg => {
                // Only targets with the SSE shift can select its untied VEX form.
                // The three-register add constraint alone also exists on AArch64.
                return if self.rows.packed_binary_128_tied_left_reg.is_some() {
                    self.rows.packed_add_u32x4_reg
                } else {
                    None
                };
            }
            MachineSemanticKind::PackedSseUnary128Reg => {
                return if self.rows.packed_binary_128_tied_left_reg.is_some() {
                    self.rows.packed_copy_128_reg
                } else {
                    None
                };
            }
            MachineSemanticKind::PackedSseMaterializeZero => {
                return if self.rows.packed_binary_128_tied_left_reg.is_some() {
                    self.rows.packed_materialize_zero
                } else {
                    None
                };
            }
            MachineSemanticKind::PackedSadU8x32Reg
            | MachineSemanticKind::PackedMinU16x16Reg
            | MachineSemanticKind::PackedMaxU16x16Reg
            | MachineSemanticKind::PackedMinU32x8Reg
            | MachineSemanticKind::PackedMaxU32x8Reg => {
                return self.rows.packed_add_f32x8_reg;
            }
            MachineSemanticKind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg
            | MachineSemanticKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
            | MachineSemanticKind::PackedAbsF32x4Reg
            | MachineSemanticKind::PackedAbsF64x2Reg
            | MachineSemanticKind::PackedNegF64x2Reg
            | MachineSemanticKind::PackedReduceFloatReg => {
                return self.rows.packed_convert_f32x4_to_i32x4_saturating_reg;
            }
            MachineSemanticKind::PackedReduceIntReg => {
                return self.rows.packed_reduce_int_reg;
            }
            MachineSemanticKind::PackedShuffleGeneralI16x8Reg => {
                return self.rows.packed_shuffle_general_i16x8_reg;
            }
            MachineSemanticKind::PackedDeinterleave3U8x16MemToRegs => {
                return self.rows.packed_deinterleave3_u8x16_mem_to_regs;
            }
            MachineSemanticKind::PackedInterleave3U8x16RegsToMem => {
                return self.rows.packed_interleave3_u8x16_regs_to_mem;
            }
            MachineSemanticKind::PackedDeinterleave4U8x16MemToRegs => {
                return self.rows.packed_deinterleave4_u8x16_mem_to_regs;
            }
            MachineSemanticKind::PackedInterleave4U8x16RegsToMem => {
                return self.rows.packed_interleave4_u8x16_regs_to_mem;
            }
            MachineSemanticKind::PackedInterleave4U8x8RegsToMem => {
                return self.rows.packed_interleave4_u8x8_regs_to_mem;
            }
            MachineSemanticKind::StreamingCopy => return self.rows.streaming_copy,
            MachineSemanticKind::CopyBytes => return self.rows.copy_bytes,
            MachineSemanticKind::VectorCopyBytes => return self.rows.vector_copy_bytes,
            MachineSemanticKind::ZeroBytes => return self.rows.zero_bytes,
            MachineSemanticKind::VectorZeroBytes => return self.rows.vector_zero_bytes,
            MachineSemanticKind::ScanByteSequence => return self.rows.scan_byte_sequence,
            MachineSemanticKind::LoadEncodedScalar => return self.rows.load_encoded_scalar,
            MachineSemanticKind::StoreEncodedScalar => return self.rows.store_encoded_scalar,
            MachineSemanticKind::CompareByteSequences => {
                return self.rows.compare_byte_sequences;
            }
            MachineSemanticKind::Float32ToBits => return self.rows.float32_to_bits,
            MachineSemanticKind::Float64ToBits => return self.rows.float64_to_bits,
            MachineSemanticKind::BitsToFloat32 => return self.rows.bits_to_float32,
            MachineSemanticKind::BitsToFloat64 => return self.rows.bits_to_float64,
            MachineSemanticKind::HostedWriteByteI32 => return self.rows.hosted_write_byte_i32,
            MachineSemanticKind::SaveFloatingControl => return self.rows.save_floating_control,
            MachineSemanticKind::RestoreFloatingControl => {
                return self.rows.restore_floating_control;
            }
            MachineSemanticKind::Crash => self.rows.crash,
            MachineSemanticKind::PrivilegedCrash => return self.rows.privileged_crash,
            MachineSemanticKind::HostedExitProcessI32 => {
                return self.rows.hosted_exit_process_i32;
            }
            MachineSemanticKind::Store => return self.rows.store,
            MachineSemanticKind::AddressOffset => return self.rows.address_offset,
            MachineSemanticKind::Load16Indexed
            | MachineSemanticKind::Load32Indexed
            | MachineSemanticKind::Load64Indexed => return self.rows.scaled_indexed_load,
            MachineSemanticKind::Load8Indexed => return self.rows.load8_indexed,
            MachineSemanticKind::LoadIndexed8
            | MachineSemanticKind::LoadIndexed16
            | MachineSemanticKind::LoadIndexed32
            | MachineSemanticKind::LoadIndexed64 => return self.rows.load_indexed,
            MachineSemanticKind::StoreIndexed => return self.rows.store_indexed,
            MachineSemanticKind::CompareMemI64 => return self.rows.compare_mem_i64,
            MachineSemanticKind::CompareMemByteImmediate
            | MachineSemanticKind::CompareMemI64Immediate => {
                return self.rows.compare_mem_i64_immediate;
            }
            MachineSemanticKind::AddMemI64 => return self.rows.add_mem_i64,
            MachineSemanticKind::Load64 => return self.rows.load64,
            MachineSemanticKind::Load64Pair => return self.rows.load64_pair,
            MachineSemanticKind::Store64Pair => return self.rows.store64_pair,
            MachineSemanticKind::LoadPacked3
            | MachineSemanticKind::LoadPacked5
            | MachineSemanticKind::LoadPacked6
            | MachineSemanticKind::LoadPacked7 => return self.rows.load_packed,
            MachineSemanticKind::StorePacked => return self.rows.store_packed,
            MachineSemanticKind::Load8 => return self.rows.load8,
            MachineSemanticKind::Load16 => return self.rows.load16,
            MachineSemanticKind::Load32 => return self.rows.load32,
            MachineSemanticKind::Store64 => return self.rows.store64,
            MachineSemanticKind::FrameAddress => return self.rows.frame_address,
            MachineSemanticKind::ImageAddress => {
                return self.rows.byte_literal_image_address;
            }
            MachineSemanticKind::CallUnit
            | MachineSemanticKind::InvokeNoNormal
            | MachineSemanticKind::TailCall => return None,
            MachineSemanticKind::CompareI64Zero => self.rows.compare_i64_zero,
            MachineSemanticKind::MaterializeI64 => self.rows.materialize_i64,
            MachineSemanticKind::MaterializeBooleanEqual => self.rows.materialize_boolean,
            MachineSemanticKind::MaterializeBooleanNotEqual => self.rows.materialize_boolean,
            MachineSemanticKind::MaterializeBooleanU64LessThan => self.rows.materialize_boolean,
            MachineSemanticKind::MaterializeBooleanI64LessThan => self.rows.materialize_boolean,
            MachineSemanticKind::MaterializeBooleanU64LessOrEqual => self.rows.materialize_boolean,
            MachineSemanticKind::MaterializeBooleanI64LessOrEqual => self.rows.materialize_boolean,

            MachineSemanticKind::CopyI64
            | MachineSemanticKind::ZeroExtendU8
            | MachineSemanticKind::ZeroExtendU16
            | MachineSemanticKind::SignExtendI8
            | MachineSemanticKind::SignExtendI16
            | MachineSemanticKind::SignExtendI32
            | MachineSemanticKind::ZeroExtendU32 => self.rows.copy_i64,
            MachineSemanticKind::ExtendIntegerWord
            | MachineSemanticKind::TrailingZerosU64
            | MachineSemanticKind::TrailingZerosU32
            | MachineSemanticKind::LeadingZerosU64
            | MachineSemanticKind::LeadingZerosU32
            | MachineSemanticKind::ShiftLeftI64Immediate
            | MachineSemanticKind::ShiftRightU64Immediate
            | MachineSemanticKind::ShiftRightI64Immediate
            | MachineSemanticKind::RotateRightI64Immediate
            | MachineSemanticKind::RotateRightI32Immediate
            | MachineSemanticKind::BitwiseAndI64Mask
            | MachineSemanticKind::BitwiseAndI64Immediate
            | MachineSemanticKind::BitwiseOrI64Immediate
            | MachineSemanticKind::BitwiseXorI64Immediate => self.rows.extend_integer_word,
            MachineSemanticKind::ByteViewAddress
            | MachineSemanticKind::AddShiftedLeftI64
            | MachineSemanticKind::ExactAddI64
            | MachineSemanticKind::WrappingAddI64 => self.rows.add_i64,
            MachineSemanticKind::BitwiseAndI64 => self.rows.subtract_i64,
            MachineSemanticKind::BitwiseOrI64 => self.rows.subtract_i64,
            MachineSemanticKind::BitwiseXorI64 => self.rows.subtract_i64,
            MachineSemanticKind::BitwiseNotI64
            | MachineSemanticKind::SwapBytesU64
            | MachineSemanticKind::SwapBytesU32 => self.rows.copy_i64,
            MachineSemanticKind::ExactAddI64Immediate
            | MachineSemanticKind::WrappingAddI64Immediate => self.rows.add_i64_immediate,
            MachineSemanticKind::ExactSubtractI64 => self.rows.subtract_i64,
            MachineSemanticKind::WrappingSubtractI64 => self.rows.subtract_i64,
            MachineSemanticKind::ExactMultiplyI64 => self.rows.multiply_i64,
            MachineSemanticKind::WrappingMultiplyI64 => self.rows.multiply_i64,
            MachineSemanticKind::ExactDivideU64 => self.rows.divide_u64,
            MachineSemanticKind::ExactRemainderU64
            | MachineSemanticKind::MultiplyHighU64
            | MachineSemanticKind::MultiplyHighI64 => self.rows.remainder_u64,
            MachineSemanticKind::WrappingRemainderI64 => self.rows.remainder_i64,
            MachineSemanticKind::WrappingDivideI64 => self.rows.divide_i64,
            MachineSemanticKind::ExactDivideI64 => self.rows.divide_i64,
            MachineSemanticKind::ExactRemainderI64 => self.rows.remainder_i64,
            MachineSemanticKind::WrappingShiftLeftI64
            | MachineSemanticKind::WrappingShiftRightI64
            | MachineSemanticKind::WrappingShiftRightU64
            | MachineSemanticKind::ExactShiftLeftI64
            | MachineSemanticKind::ExactShiftRightI64
            | MachineSemanticKind::ExactShiftRightU64 => self.rows.shift_i64,
            MachineSemanticKind::SaturatingAdd(SaturatingCarrier::U64) => {
                self.rows.saturating_add_u64
            }
            MachineSemanticKind::SaturatingAdd(_) => self.rows.saturating_add_clamped,
            MachineSemanticKind::SaturatingSubtract(carrier) if !carrier.is_signed() => {
                self.rows.saturating_subtract_unsigned
            }
            MachineSemanticKind::SaturatingSubtract(_) => self.rows.saturating_subtract_clamped,
            MachineSemanticKind::SaturatingDivide(carrier) if !carrier.is_signed() => {
                self.rows.divide_u64
            }
            MachineSemanticKind::SaturatingDivide(_) => self.rows.saturating_divide_signed,
            MachineSemanticKind::SaturatingRemainder(carrier) if !carrier.is_signed() => {
                self.rows.remainder_u64
            }
            MachineSemanticKind::SaturatingRemainder(_) => self.rows.remainder_i64,
            MachineSemanticKind::SaturatingMultiply(SaturatingCarrier::U64) => {
                self.rows.saturating_multiply_u64
            }
            MachineSemanticKind::SaturatingMultiply(_) => self.rows.saturating_multiply_clamped,
            MachineSemanticKind::TrappingInteger(form) => match form.operation {
                TrappingOperation::Divide | TrappingOperation::Remainder => {
                    self.rows.trapping_fixed_pair
                }
                TrappingOperation::Multiply if matches!(form.carrier, SaturatingCarrier::U64) => {
                    self.rows.trapping_fixed_pair
                }
                TrappingOperation::ShiftLeft | TrappingOperation::ShiftRight => {
                    self.rows.trapping_shift
                }
                TrappingOperation::Convert { .. } => self.rows.trapping_convert,
                TrappingOperation::Add
                | TrappingOperation::Subtract
                | TrappingOperation::Multiply => self.rows.trapping_binary,
            },
            MachineSemanticKind::ExactSubtractI64Immediate
            | MachineSemanticKind::WrappingSubtractI64Immediate => self.rows.subtract_i64_immediate,
            MachineSemanticKind::ConditionalBranchNonZero
            | MachineSemanticKind::ConditionalBranchZero => self.rows.conditional_branch,
            MachineSemanticKind::ReturnScalar => self.rows.return_i64,
            MachineSemanticKind::ReturnUnit => self.rows.return_unit,
            MachineSemanticKind::CompareI64 => self.rows.compare_i64,
            MachineSemanticKind::CompareI64Immediate => self.rows.compare_i64_immediate,
            MachineSemanticKind::ConditionalBranchU64LessThan
            | MachineSemanticKind::ConditionalBranchI64LessThan
            | MachineSemanticKind::ConditionalBranchU64GreaterOrEqual
            | MachineSemanticKind::ConditionalBranchI64GreaterOrEqual
            | MachineSemanticKind::ConditionalBranchU64LessOrEqual
            | MachineSemanticKind::ConditionalBranchU64GreaterThan => self.rows.conditional_branch,
            MachineSemanticKind::CallScalar
            | MachineSemanticKind::CallAggregate
            | MachineSemanticKind::ReturnAggregate => return None,
            MachineSemanticKind::NormalizedForeignCall => return None,
            MachineSemanticKind::Jump => self.rows.jump,
        })
    }

    pub fn declaration_keys(&self) -> Vec<(MachineSemanticKind, RegisterConstraintKey)> {
        MachineSemanticKind::ALL
            .into_iter()
            .flat_map(|semantic| {
                if semantic == MachineSemanticKind::ReturnScalar {
                    return std::iter::once(self.return_i64)
                        .chain(self.return_float.iter().copied())
                        .map(|key| (semantic, key))
                        .collect();
                }
                if matches!(
                    semantic,
                    MachineSemanticKind::CallScalar
                        | MachineSemanticKind::InvokeNoNormal
                        | MachineSemanticKind::TailCall
                        | MachineSemanticKind::CallUnit
                        | MachineSemanticKind::CallAggregate
                        | MachineSemanticKind::ReturnAggregate
                        | MachineSemanticKind::NormalizedForeignCall
                ) {
                    (if semantic == MachineSemanticKind::InvokeNoNormal {
                        &self.invoke_no_normal
                    } else if semantic == MachineSemanticKind::CallAggregate {
                        &self.call_aggregate
                    } else if semantic == MachineSemanticKind::ReturnAggregate {
                        &self.return_aggregate
                    } else if matches!(
                        semantic,
                        MachineSemanticKind::CallUnit | MachineSemanticKind::TailCall
                    ) {
                        &self.call_unit
                    } else if semantic == MachineSemanticKind::NormalizedForeignCall {
                        &self.call_normalized_foreign
                    } else {
                        &self.call_scalar
                    })
                    .iter()
                    .chain(
                        if matches!(
                            semantic,
                            MachineSemanticKind::CallUnit | MachineSemanticKind::TailCall
                        ) {
                            self.call_unit_mixed.iter()
                        } else {
                            [].iter()
                        },
                    )
                    .copied()
                    .map(|key| (semantic, key))
                    .collect()
                } else {
                    self.for_semantic(semantic)
                        .map(|key| (semantic, key))
                        .into_iter()
                        .collect::<Vec<_>>()
                }
            })
            .collect()
    }
}
