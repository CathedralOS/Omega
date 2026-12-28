// Pinned tag-uniqueness and byte-level identity-encoding tests for `MachineEffectCatalog`.

use super::{
    MachineAlternativeApplicability, MachineAlternativeFamily, MachineBarrier,
    MachineEffectCatalog, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, MachineSemanticKind,
    alternative_family_tag, encode_machine_alternative_identity,
    encode_machine_alternative_key_identity, encode_machine_encoded_effects_identity,
    machine_effect_catalog_identity, semantic_kind_tag,
};
use crate::MachineEncodedMemoryEffect;
use crate::{
    MachineAlternative, MachineAlternativeKey, MachineCallEffect, MachineCleanupEffect,
    MachineEffectDeclaration, MachineLatencyKnowledge, MachineMemoryEffect, MachineSizeKnowledge,
    MachineTrapBehavior, SelectedConstraintKeys,
};
use crate::{SaturatingCarrier, TrappingForm, TrappingOperation};
use register_model::{
    RegisterConstraintCatalogIdentity, RegisterConstraintFamily, RegisterConstraintKey,
    RegisterUnitId, RegisterViewId, TargetRegisterEnvironmentConstraintKeys,
};
use semantic_vocabulary::IntegerSign::{Signed, Unsigned};
use target::NativeTarget;

const fn instruction(variant: u32) -> RegisterConstraintKey {
    RegisterConstraintKey {
        family: RegisterConstraintFamily::Instruction,
        variant,
    }
}

macro_rules! eq {
    ($left:expr => $right:expr) => {
        assert_eq!($left, $right);
    };
}

#[test]
fn crash_identity_tags_do_not_alias_other_instruction_families() {
    for semantic in MachineSemanticKind::ALL {
        if semantic == MachineSemanticKind::Crash {
            continue;
        }
        assert_ne!(
            semantic_kind_tag(MachineSemanticKind::Crash),
            semantic_kind_tag(semantic),
            "{semantic:?}",
        );
        assert_ne!(
            alternative_family_tag(MachineAlternativeFamily::Crash),
            alternative_family_tag(semantic.into()),
            "{semantic:?}",
        );
    }
}

fn keys() -> SelectedConstraintKeys {
    macro_rules! build_test_rows {
        (
            opt { $( $opt_field:ident : $opt_id:literal ),* $(,)? }
            req { $( $req_field:ident : $req_id:literal ),* $(,)? }
            vec { $( $vec_field:ident : $vec_val:expr ),* $(,)? }
            empty { $( $empty_field:ident ),* $(,)? }
        ) => {
            TargetRegisterEnvironmentConstraintKeys {
                $( $opt_field: Some(instruction($opt_id)), )*
                $( $req_field: instruction($req_id), )*
                $( $vec_field: $vec_val, )*
                $( $empty_field: Vec::new(), )*
            }
        };
    }
    let rows = build_test_rows! {
        opt {
            port_write: 803, system_register_read: 804, system_register_write: 805,
            control_register_read: 812, control_register_write: 813, port_register_read: 806,
            port_register_write: 807, model_specific_read: 808, model_specific_write: 809,
            processor_halt: 810, swap_gs_base: 920, cpu_feature_probe: 2100,
            time_stamp_counter_read: 1164, software_interrupt: 923, interrupt_control: 811,
            global_descriptor_table: 906, fx_state_save: 915, fx_state_restore: 916,
            privilege_interrupt_return: 917, privilege_interrupt_return_full_context: 921,
            privilege_system_return: 918, privilege_system_return_full_context: 922,
            task_register_activate: 907, task_register_read: 908,
            installed_interrupt_cpu_check: 912, installed_interrupt_task_commit: 913,
            installed_interrupt_table_publication: 914, code_segment_reload: 909,
            data_segment_reload: 910, segment_selector_read: 911, memory_fence: 812,
            cpu_pause: 1905, prefetch_read: 1906, atomic_fence: 800, access_read: 806,
            access_write: 807, atomic_load: 54, atomic_store: 55, atomic_update: 56,
            atomic_compare_exchange: 57, atomic_compare_exchange_once: 59,
            atomic_compare_exchange_wide: 1917, atomic_bitwise_update: 58, privileged_crash: 915,
            packed_add_i16x8: 920, packed_sub_i16x8: 921, packed_shuffle_i16x8: 922,
            packed_shuffle_general_i16x8: 923, packed_shift_right_i16x8: 924,
            packed_widen_u8x8_to_i16x8: 925, packed_narrow_i16x8_to_u8x8_saturating: 926,
            packed_load_i16x4_zero_extend: 927, packed_widen_u8x4_to_i16x8: 928,
            packed_narrow_i16x8_to_u8x4_saturating: 929, packed_load_128: 930,
            packed_store_128: 931, packed_load_64_zero_extend: 932, packed_store_64: 933,
            packed_load_32_zero_extend: 934, packed_store_32: 935, packed_materialize_zero: 936,
            packed_from_gpr64_zero_extend: 937, packed_broadcast_gpr: 1237, packed_to_gpr64: 1057,
            packed_high_to_gpr64: 1120, packed_movemask_u8x16_reg: 1255,
            packed_movemask_u8x32_reg: 2619, count_ones_u64: 2620, count_ones_u32: 2621,
            packed_movemask_u32x4_reg: 1258, packed_movemask_u64x2_reg: 1259,
            float64_to_vector128: 1058, vector128_to_float64: 1059,
            materialize_scalar_float_immediate: 1060, scalar_float_compare_flags: 1061,
            select_i64: 1218, conditional_compare_i64: 1256,
            conditional_compare_i64_immediate: 1257, branch_if_zero: 1219, load8_frame: 1220,
            load16_frame: 1221, load32_frame: 1222, load64_frame: 1223, store8_frame: 1224,
            store16_frame: 1225, store32_frame: 1226, packed_load_256_frame: 2614,
            packed_load_512_frame: 2616, packed_load_128_frame: 1227,
            packed_store_256_frame: 2615, packed_store_512_frame: 2617,
            packed_store_128_frame: 1228, packed_load_128_frame_pair: 1263,
            packed_store_128_frame_pair: 1264, packed_dot_add_u8x16_to_u32x4: 1265,
            packed_dot_add_u8x16_to_u32x4_reg: 1266, packed_usdot_add_u8_i8x16_to_i32x4: 1265,
            packed_usdot_add_u8_i8x16_to_i32x4_reg: 1266, load_float64_frame: 1259,
            store_float64_frame: 1260, packed_load32_indexed: 1235,
            packed_load64_zero_extend_indexed: 1235, packed_store32_indexed: 1236,
            packed_store64_indexed: 1236, load64_pair: 1261, store64_pair: 1262,
            packed_load128_pair: 1263, packed_store128_pair: 1264,
            packed_store_128_streaming: 2042, multiply_i64_immediate: 848, multiply_add_i64: 1229,
            packed_from_gpr64_pair: 938, packed_add_i16x8_reg: 939, packed_sub_i16x8_reg: 940,
            packed_shift_right_i16x8_reg: 941, packed_shuffle_i16x8_reg: 942,
            packed_widen_u8x8_to_i16x8_reg: 943, packed_widen_high_u8x16_to_i16x8_reg: 943,
            packed_narrow_i16x8_to_u8x8_saturating_reg: 944, packed_add_u8x16: 945,
            packed_min_i16x8: 946, packed_cmpgt_i16x8: 947, packed_bit_and_i16x8: 948,
            packed_bit_andnot_i16x8: 949, packed_abs_i16x8: 950, packed_add_u8x16_reg: 951,
            packed_min_i16x8_reg: 952, packed_cmpgt_i16x8_reg: 953, packed_bit_and_i16x8_reg: 954,
            packed_bit_andnot_i16x8_reg: 955, packed_abs_i16x8_reg: 956, packed_add_u32x4: 957,
            packed_udot_u8x16_to_u32x4: 958, packed_bit_xor_u64x2: 959,
            packed_clmul_step_u64x2: 960, packed_aes_encrypt_round: 1500,
            packed_aes_encrypt_last_round: 1501, packed_aes_decrypt_round: 1502,
            packed_aes_decrypt_last_round: 1503, packed_sha256_message1: 1504,
            packed_sha256_message2: 1505, packed_sha256_rounds2: 1506, packed_add_f32x4: 966,
            packed_add_f32x16: 2600, packed_mul_f32x16: 2601, packed_fma_f32x16: 2602,
            packed_usdot_add_u8_i8x64_to_i32x16: 2603, packed_sub_f32x4: 967,
            packed_mul_f32x4: 968, packed_fma_f32x4: 969, packed_add_u32x4_reg: 961,
            packed_udot_u8x16_to_u32x4_reg: 962, packed_bit_xor_u64x2_reg: 963,
            packed_clmul_step_u64x2_reg: 964, packed_clmul_xor_u64x2_reg: 965,
            packed_add_f32x4_reg: 970, packed_sub_f32x4_reg: 971, packed_mul_f32x4_reg: 972,
            packed_fma_f32x4_reg: 973, packed_mul_add_i16x8_reg: 1258,
            packed_widen_mul_add_i16x4_to_i32x4_reg: 1258,
            packed_widen_mul_add_high_u8x16_to_u16x8_reg: 1258, packed_abs_diff_i16x8: 974,
            packed_mul_i16x8: 975, packed_tbl_u8x16: 976, packed_bit_or_u8x16: 977,
            packed_mul_i32x4: 978, packed_shift_right_i32x4: 979,
            packed_widen_i16x4_to_i32x4: 980, packed_narrow_i32x4_to_i16x4_saturating: 981,
            packed_abs_diff_i16x8_reg: 982, packed_difference_reg: 982,
            packed_widen_mul_i16x4_to_i32x4_reg: 982,
            packed_widen_mul_high_u8x16_to_u16x8_reg: 982, packed_bit_select_i16x8_reg: 983,
            packed_mul_i16x8_reg: 984, packed_tbl_u8x16_reg: 985,
            packed_sanitize_tbl_indices_u8x16_reg: 1237, packed_tbl_u8x16_raw_reg: 1238,
            packed_bit_or_u8x16_reg: 986, packed_mul_i32x4_reg: 987,
            packed_shift_right_i32x4_reg: 988, packed_widen_i16x4_to_i32x4_reg: 989,
            packed_narrow_i32x4_to_i16x4_saturating_reg: 990,
            packed_narrow_i32x4_to_i16x4_wrapping_reg: 990, packed_sub_i32x4: 991,
            packed_pack_i32x4_pair_to_i16x8_saturating: 992, packed_deinterleave3_u8x16: 993,
            packed_interleave3_u8x16: 994, packed_concat_u8x8: 995,
            packed_deinterleave4_u8x16: 996, packed_narrow_pair_i16x8_to_u8x16_saturating: 998,
            packed_interleave4_u8x16: 999, packed_interleave4_u8x8: 1000,
            packed_widen_dup_u8x4_to_i16x8: 1001, packed_rounding_shift_right_i32x4: 1002,
            packed_widen_low_i16x8_to_i32x4: 1003, packed_widen_high_i16x8_to_i32x4: 1004,
            packed_sub_i32x4_reg: 1005, packed_pack_i32x4_pair_to_i16x8_saturating_reg: 1006,
            packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg: 1006,
            packed_narrow_pair_i16x8_to_u8x16_saturating_reg: 1007,
            packed_widen_dup_u8x4_to_i16x8_reg: 1008, packed_rounding_shift_right_i32x4_reg: 1009,
            packed_widen_low_i16x8_to_i32x4_reg: 1010, packed_widen_high_i16x8_to_i32x4_reg: 1011,
            packed_cmpeq_u8x16: 1012, packed_cmpgt_i8x16: 1013, packed_bit_and_u8x16: 1014,
            packed_movemask_u8x16: 1015, packed_movemask_u32x4: 1260, packed_movemask_u64x2: 1261,
            packed_cmpeq_u8x16_reg: 1016, packed_cmpgt_i8x16_reg: 1017,
            packed_bit_and_u8x16_reg: 1018, packed_shift_left_u32x4: 1019,
            packed_shift_right_logical_u32x4: 1020, packed_bit_and_u32x4: 1021,
            packed_bit_andnot_u32x4: 1022, packed_bit_xor_u32x4: 1023, packed_bit_or_u32x4: 1024,
            packed_shift_left_u32x4_reg: 1025, packed_shift_right_logical_u32x4_reg: 1026,
            packed_bit_and_u32x4_reg: 1027, packed_bit_andnot_u32x4_reg: 1028,
            packed_bit_xor_u32x4_reg: 1029, packed_bit_or_u32x4_reg: 1030,
            packed_copy_128_reg: 1031, packed_reduce_int_reg: 1901,
            packed_shift_lanes_i16x8_reg: 1902, packed_binary_128_tied_left_reg: 2609,
            packed_extract_128_of_256_reg: 1903, packed_concat_u8x8_reg: 1032,
            packed_shuffle_general_i16x8_reg: 1033, packed_deinterleave3_u8x16_mem_to_regs: 1034,
            packed_interleave3_u8x16_regs_to_mem: 1035,
            packed_deinterleave4_u8x16_mem_to_regs: 1036,
            packed_interleave4_u8x16_regs_to_mem: 1037, packed_interleave4_u8x8_regs_to_mem: 1038,
            scalar_float_binary_reg: 1042, scalar_float_unary_reg: 1043,
            scalar_float_compare_reg: 1044, vzeroupper: 1045, packed_load_512: 2604,
            packed_load_256: 1046, packed_store_512: 2605, packed_store_256: 1047,
            packed_load_256_indexed: 2607, packed_store_256_indexed: 2608,
            packed_materialize_zero_256: 1916, packed_materialize_zero_512: 2618,
            packed_copy_512_reg: 2606, packed_insert_high_256_of_512_reg: 2611,
            packed_extract_256_of_512_reg: 2612, packed_widen_u8x32_to_i16x32_reg: 2613,
            packed_copy_256_reg: 1048, packed_splat_f32x8_reg: 1049, packed_add_f32x8_reg: 1050,
            packed_sub_f32x8_reg: 1051, packed_mul_f32x8_reg: 1052, packed_fma_f32x8_reg: 1053,
            packed_sdot_add_i8x32_to_i32x8_reg: 1908,
            packed_usdot_add_u8_i8x32_to_i32x8_reg: 1909,
            packed_avx_vnni_dot_add_u8_i8x32_reg: 1915, packed_convert_f16x8_to_f32x8_reg: 1910,
            packed_convert_f32x8_to_f16x8_reg: 1911, packed_hsum_f32x8_to_f32_reg: 1054,
            packed_binary_256_clobber_ymm0_3_reg: 1055, packed_unary_256_clobber_ymm0_3_reg: 1056,
            packed_insert_high_128_of_256_reg: 1057, packed_sub_u8x16: 1100,
            packed_min_u8x16: 1101, packed_max_u8x16: 1102, packed_cmpeq_u32x4: 1103,
            packed_cmpgt_i32x4: 1104, packed_sub_u8x16_reg: 1105, packed_min_u8x16_reg: 1106,
            packed_max_u8x16_reg: 1107, packed_cmpeq_u32x4_reg: 1108,
            packed_cmpgt_i32x4_reg: 1109, packed_div_f32x4: 1110, packed_add_f64x2: 1111,
            packed_sub_f64x2: 1112, packed_mul_f64x2: 1113, packed_div_f64x2: 1114,
            packed_div_f32x4_reg: 1115, packed_add_f64x2_reg: 1116, packed_sub_f64x2_reg: 1117,
            packed_mul_f64x2_reg: 1118, packed_div_f64x2_reg: 1119, packed_mul_high_i16x8: 1120,
            packed_mul_high_round_scale_i16x8: 1121, packed_mul_high_i16x8_reg: 1122,
            packed_mul_high_round_scale_i16x8_reg: 1123,
            packed_mul_high_round_scale_i16x16_reg: 1904, packed_add_u64x2: 1124,
            packed_sub_u64x2: 1125, packed_max_i16x8: 1126, packed_cmpeq_i16x8: 1127,
            packed_add_u64x2_reg: 1128, packed_sub_u64x2_reg: 1129, packed_max_i16x8_reg: 1130,
            packed_cmpeq_i16x8_reg: 1131, packed_saturating_add_u8x16: 1132,
            packed_saturating_sub_u8x16: 1133, packed_saturating_add_i8x16: 1134,
            packed_saturating_sub_i8x16: 1135, packed_saturating_add_i16x8: 1136,
            packed_saturating_sub_i16x8: 1137, packed_saturating_add_u16x8: 1138,
            packed_saturating_sub_u16x8: 1139, packed_saturating_add_u8x16_reg: 1140,
            packed_saturating_sub_u8x16_reg: 1141, packed_saturating_add_i8x16_reg: 1142,
            packed_saturating_sub_i8x16_reg: 1143, packed_saturating_add_i16x8_reg: 1144,
            packed_saturating_sub_i16x8_reg: 1145, packed_saturating_add_u16x8_reg: 1146,
            packed_saturating_sub_u16x8_reg: 1147, packed_min_i8x16: 1148, packed_max_i8x16: 1149,
            packed_min_u16x8: 1150, packed_max_u16x8: 1151, packed_min_i32x4: 1152,
            packed_max_i32x4: 1153, packed_min_u32x4: 1154, packed_max_u32x4: 1155,
            packed_min_i8x16_reg: 1156, packed_max_i8x16_reg: 1157, packed_min_u16x8_reg: 1158,
            packed_max_u16x8_reg: 1159, packed_min_i32x4_reg: 1160, packed_max_i32x4_reg: 1161,
            packed_min_u32x4_reg: 1162, packed_max_u32x4_reg: 1163, packed_avg_u8x16: 1164,
            packed_avg_u16x8: 1165, packed_mul_high_u16x8: 1166,
            packed_mul_add_words_to_i32x4: 1167, packed_cmpeq_u64x2: 1168,
            packed_cmpgt_i64x2: 1169, packed_avg_u8x16_reg: 1170, packed_avg_u16x8_reg: 1171,
            packed_mul_high_u16x8_reg: 1172, packed_mul_add_words_to_i32x4_reg: 1173,
            packed_cmpeq_u64x2_reg: 1174, packed_cmpgt_i64x2_reg: 1175, packed_sqrt_f32x4: 1176,
            packed_sqrt_f64x2: 1177, packed_sqrt_f32x4_reg: 1178, packed_sqrt_f64x2_reg: 1179,
            packed_shift_left_i16x8: 1180, packed_shift_right_logical_i16x8: 1181,
            packed_shift_left_u64x2: 1182, packed_shift_right_logical_u64x2: 1183,
            packed_shift_left_i16x8_reg: 1184, packed_shift_right_logical_i16x8_reg: 1185,
            packed_shift_left_u64x2_reg: 1186, packed_shift_right_logical_u64x2_reg: 1187,
            packed_cmpeq_f32x4: 1188, packed_cmplt_f32x4: 1189, packed_cmple_f32x4: 1190,
            packed_cmpeq_f64x2: 1191, packed_cmplt_f64x2: 1192, packed_cmple_f64x2: 1193,
            packed_cmpeq_f32x4_reg: 1194, packed_cmplt_f32x4_reg: 1195,
            packed_cmple_f32x4_reg: 1196, packed_cmpeq_f64x2_reg: 1197,
            packed_cmplt_f64x2_reg: 1198, packed_cmple_f64x2_reg: 1199, packed_fma_f64x2: 1200,
            packed_table_lookup_2_u8x16: 1232, packed_abs_i8x16: 1201, packed_abs_i32x4: 1202,
            packed_fma_f64x2_reg: 1203, packed_table_lookup_2_u8x16_reg: 1233,
            packed_abs_i8x16_reg: 1204, packed_abs_i32x4_reg: 1205,
            packed_shift_left_bytes_u8x16: 1206, packed_shift_right_bytes_u8x16: 1207,
            packed_shift_left_bytes_u8x16_reg: 1208, packed_shift_right_bytes_u8x16_reg: 1209,
            packed_convert_i32x4_to_f32x4: 1210, packed_convert_f32x4_to_i32x4_saturating: 1211,
            packed_convert_i32x4_to_f32x4_reg: 1212, packed_convert_f16x4_f32x4_reg: 1212,
            packed_convert_f32x4_to_i32x4_saturating_reg: 1213,
            packed_align_right_bytes_u8x16: 1214, packed_align_right_bytes_u8x16_reg: 1215,
            packed_shuffle_u32x4: 1216, packed_shuffle_u32x4_reg: 1217, packed_min_f32x4: 1219,
            packed_max_f32x4: 1220, packed_min_f64x2: 1221, packed_max_f64x2: 1222,
            packed_neg_f32x4: 1231, packed_bit_select_f32x4: 1232, packed_min_f32x4_reg: 1223,
            packed_max_f32x4_reg: 1224, packed_min_f64x2_reg: 1225, packed_max_f64x2_reg: 1226,
            packed_neg_f32x4_reg: 1233, packed_bit_select_f32x4_reg: 1234, copy_bytes: 40,
            vector_copy_bytes: 1908, streaming_copy: 1907, zero_bytes: 60,
            vector_zero_bytes: 1909, scan_byte_sequence: 41, load_encoded_scalar: 61,
            store_encoded_scalar: 62, compare_byte_sequences: 42, save_floating_control: 44,
            restore_floating_control: 45, hosted_write_byte_i32: 24, hosted_exit_process_i32: 32,
            load64: 20, load_packed: 36, store_packed: 37, load8: 34, load16: 35, load32: 27,
            load8_indexed: 23, scaled_indexed_load: 960, store: 25, load_indexed: 1227,
            store_indexed: 1228, compare_mem_i64: 1229, compare_mem_i64_immediate: 1230,
            add_mem_i64: 1231, address_offset: 26, store64: 21, frame_address: 22,
            byte_literal_image_address: 58, copy_float64: 1092, float32_to_bits: 28,
            float64_to_bits: 29, bits_to_float32: 30, bits_to_float64: 31,
            ieee_float_arithmetic: 785, ieee_float_directed_binary: 792,
            ieee_float_directed_ternary: 787, ieee_float_directed_unary: 793,
            ieee_float_unary: 786, ieee_float_conversion_control: 788, ieee_float_ternary: 787,
            float_result_trapping: 789, float_result_saturating: 790,
        }
        req {
            crash: 780, materialize_i64: 0, materialize_boolean: 0, copy_i64: 1,
            extend_integer_word: 848, add_i64: 2, subtract_i64: 4, multiply_i64: 44,
            saturating_subtract_unsigned: 4, saturating_add_u64: 4, divide_u64: 4,
            remainder_u64: 45, remainder_i64: 38, divide_i64: 46, shift_i64: 47,
            saturating_add_clamped: 40, saturating_subtract_clamped: 41,
            saturating_divide_signed: 42, saturating_multiply_clamped: 48,
            saturating_multiply_u64: 49, trapping_binary: 50, trapping_fixed_pair: 51,
            trapping_shift: 52, trapping_convert: 53, add_i64_immediate: 3,
            subtract_i64_immediate: 8, compare_i64_zero: 5, compare_i64: 15,
            compare_i64_immediate: 17, conditional_branch: 6, jump: 16,
        }
        vec {
                call_aggregate: vec![RegisterConstraintKey { family: RegisterConstraintFamily::Call, variant: 1000, }],
                return_aggregate: vec![RegisterConstraintKey { family: RegisterConstraintFamily::Return, variant: 10, }],
                call_unit: vec![RegisterConstraintKey { family: RegisterConstraintFamily::Call, variant: 2, }],
                call_scalar: vec![RegisterConstraintKey { family: RegisterConstraintFamily::Call, variant: 3, }],
                call_normalized_foreign: vec![RegisterConstraintKey { family: RegisterConstraintFamily::Call, variant: 3000, }],
                return_i64: RegisterConstraintKey { family: RegisterConstraintFamily::Return, variant: 0, },
                return_unit: RegisterConstraintKey { family: RegisterConstraintFamily::Return, variant: 1, },
        }
        empty {
            call_unit_mixed, return_float,
        }
    };
    let mut completed = SelectedConstraintKeys {
        rows,
        invoke_no_normal: Vec::new(),
    };
    completed.invoke_no_normal = completed.ordinary_call_constraints();
    completed
}

fn declaration(semantic: MachineSemanticKind) -> MachineEffectDeclaration {
    use MachineSemanticKind as K;
    let keys = keys();
    // Subset dispatch over `MachineSemanticKind` for multi-constraint call/return rows.
    #[allow(clippy::wildcard_enum_match_arm)]
    let constraint = keys
        .for_semantic(semantic)
        .or_else(|| match semantic {
            K::InvokeNoNormal => keys.invoke_no_normal.first().copied(),
            K::CallAggregate => keys.call_aggregate.first().copied(),
            K::ReturnAggregate => keys.return_aggregate.first().copied(),
            K::CallScalar | K::CallUnit | K::TailCall => Some(keys.call_scalar[0]),
            K::NormalizedForeignCall => Some(keys.call_normalized_foreign[0]),
            _ => None,
        })
        .expect("test catalog declares every semantic constraint");
    #[allow(clippy::wildcard_enum_match_arm)]
    let memory = match semantic {
        K::CopyBytes => MachineMemoryEffect::CopyBytesV1,
        K::ZeroBytes => MachineMemoryEffect::ZeroBytesV1,
        K::HostedWriteByteI32 => MachineMemoryEffect::HostedWriteByteV1,
        _ => MachineMemoryEffect::NoneV1,
    };
    #[allow(clippy::wildcard_enum_match_arm)]
    let trap = match semantic {
        K::CopyBytes | K::ZeroBytes => MachineTrapBehavior::MayArchitecturalFaultV1,
        K::HostedExitProcessI32 => MachineTrapBehavior::HostedExitReturnedV1,
        K::HostedWriteByteI32 => MachineTrapBehavior::HostedWriteFailureV1,
        _ => MachineTrapBehavior::NeverV1,
    };
    #[allow(clippy::wildcard_enum_match_arm)]
    let barrier = match semantic {
        K::HostedWriteByteI32 | K::HostedExitProcessI32 => MachineBarrier::ExternalEffect,
        K::ConditionalBranchNonZero
        | K::ConditionalBranchZero
        | K::BranchIfNonZeroI64
        | K::BranchIfZeroI64
        | K::ConditionalBranchU64LessThan
        | K::ConditionalBranchI64LessThan
        | K::ConditionalBranchU64GreaterOrEqual
        | K::ConditionalBranchI64GreaterOrEqual
        | K::ConditionalBranchU64LessOrEqual
        | K::ConditionalBranchU64GreaterThan
        | K::ReturnScalar
        | K::ReturnUnit
        | K::ReturnAggregate => MachineBarrier::ControlFlow,
        K::CallScalar | K::CallUnit | K::TailCall | K::CallAggregate | K::NormalizedForeignCall => {
            MachineBarrier::Call
        }
        _ => MachineBarrier::None,
    };
    #[allow(clippy::wildcard_enum_match_arm)]
    let call = match semantic {
        K::NormalizedForeignCall => MachineCallEffect::ExternalNormalReturnV1 {
            pre_call_stack_alignment: 16,
        },
        K::CallScalar | K::CallUnit | K::TailCall | K::CallAggregate => {
            MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment: 16,
            }
        }
        _ => MachineCallEffect::NoneV1,
    };
    #[allow(clippy::wildcard_enum_match_arm)]
    let encoded = match semantic {
        K::CopyBytes => {
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1, 2], vec![3, 4]);
            encoded.memory = MachineEncodedMemoryEffect::CopyBytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
                count_operand: 2,
            };
            encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            encoded.implicit_unit_clobbers = vec![RegisterUnitId(0)];
            encoded
        }
        K::ZeroBytes => {
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
            encoded.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
                destination_pointer_operand: 0,
                count_operand: 1,
            };
            encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
            encoded.implicit_unit_clobbers = vec![RegisterUnitId(0)];
            encoded
        }
        K::HostedExitProcessI32 => {
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![]);
            encoded.trap = MachineEncodedTrapBehavior::HostedExitReturnedV1;
            encoded.control = MachineEncodedControlEffect::HostedExitOrTrapV1;
            encoded
        }
        K::HostedWriteByteI32 => {
            let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![]);
            encoded.memory = MachineEncodedMemoryEffect::HostedWriteByteV1 {
                stack_pointer: RegisterViewId(7),
            };
            encoded.trap = MachineEncodedTrapBehavior::HostedWriteFailureV1;
            encoded.control = MachineEncodedControlEffect::HostedWriteReturnOrTrapV1;
            encoded
        }
        _ => MachineEncodedEffects::fallthrough_v1(vec![], vec![]),
    };
    MachineEffectDeclaration {
        semantic,
        constraint,
        memory,
        trap,
        barrier,
        call,
        cleanup: MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from([std::sync::Arc::new(MachineAlternative {
            key: MachineAlternativeKey {
                family: semantic.into(),
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(if semantic == K::CopyBytes { 36 } else { 4 }),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded,
        })]),
    }
}

fn catalog() -> MachineEffectCatalog {
    MachineEffectCatalog {
        target: NativeTarget::linux_x64(),
        register_constraints: RegisterConstraintCatalogIdentity::from_bytes([1; 32]),
        selected_keys: keys(),
        declarations: MachineSemanticKind::ALL
            .into_iter()
            .map(declaration)
            .collect(),
    }
}

#[test]
fn byte_copy_catalog_identity_binds_key_and_both_dynamic_pointers() {
    let source = catalog();
    let baseline = machine_effect_catalog_identity(&source);
    for mutation in 0..3 {
        let mut changed = source.clone();
        if mutation == 0 {
            changed.selected_keys.copy_bytes = None;
        } else {
            let declaration = changed
                .declaration_by_semantic_mut(MachineSemanticKind::CopyBytes)
                .unwrap();
            declaration.edit_alternatives(|alts| {
                alts[0].encoded.memory = MachineEncodedMemoryEffect::CopyBytesV1 {
                    source_pointer_operand: if mutation == 1 { 1 } else { 0 },
                    destination_pointer_operand: if mutation == 2 { 0 } else { 1 },
                    count_operand: 2,
                };
            });
        }
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    }
}

#[test]
fn zero_fill_catalog_identity_binds_key_and_dynamic_operands() {
    let source = catalog();
    let baseline = machine_effect_catalog_identity(&source);
    for mutation in 0..4 {
        let mut changed = source.clone();
        if mutation == 0 {
            changed.selected_keys.zero_bytes = None;
        } else {
            let declaration = changed
                .declarations
                .iter_mut()
                .find(|declaration| declaration.semantic == MachineSemanticKind::ZeroBytes)
                .unwrap();
            if mutation == 3 {
                declaration.memory = MachineMemoryEffect::CopyBytesV1;
            } else {
                declaration.edit_alternatives(|alts| {
                    alts[0].encoded.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
                        destination_pointer_operand: if mutation == 1 { 1 } else { 0 },
                        count_operand: if mutation == 2 { 2 } else { 1 },
                    };
                });
            }
        }
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    }
}

#[test]
fn wrapping_add_catalog_reuses_the_add_constraint_without_exact_semantics() {
    assert_eq!(semantic_kind_tag(MachineSemanticKind::WrappingAddI64), 58);
    eq!(alternative_family_tag(MachineAlternativeFamily::WrappingAddI64) => 58);
    eq!(keys().for_semantic(MachineSemanticKind::WrappingAddI64) => Some(keys().add_i64));
    let source = catalog();
    let baseline = machine_effect_catalog_identity(&source);
    let mut changed = source;
    let declaration = changed
        .declaration_by_semantic_mut(MachineSemanticKind::WrappingAddI64)
        .unwrap();
    declaration.semantic = MachineSemanticKind::ExactAddI64;
    assert_ne!(baseline, machine_effect_catalog_identity(&changed));
}

#[test]
fn remainder_catalog_identity_binds_its_key_and_distinct_semantic_family() {
    assert_eq!(semantic_kind_tag(MachineSemanticKind::ExactDivideU64), 56);
    eq!(semantic_kind_tag(MachineSemanticKind::WrappingRemainderI64) => 57);
    eq!(alternative_family_tag(MachineAlternativeFamily::ExactDivideU64) => 56);
    eq!(alternative_family_tag(MachineAlternativeFamily::WrappingRemainderI64) => 57);
    let source = catalog();
    let baseline = machine_effect_catalog_identity(&source);
    let mut changed = source.clone();
    changed.selected_keys.remainder_i64 = instruction(39);
    assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    let mut changed = source;
    let declaration = changed
        .declarations
        .iter_mut()
        .find(|declaration| declaration.semantic == MachineSemanticKind::WrappingRemainderI64)
        .unwrap();
    declaration.semantic = MachineSemanticKind::ExactDivideU64;
    assert_ne!(baseline, machine_effect_catalog_identity(&changed));
}

#[test]
fn widened_arithmetic_semantics_bind_distinct_tags_and_keys() {
    for (semantic, tag) in [
        (MachineSemanticKind::ExactRemainderU64, 89),
        (MachineSemanticKind::WrappingSubtractI64, 90),
        (MachineSemanticKind::WrappingMultiplyI64, 91),
        (MachineSemanticKind::WrappingDivideI64, 92),
        (MachineSemanticKind::BitwiseOrI64, 93),
        (MachineSemanticKind::BitwiseNotI64, 94),
        (MachineSemanticKind::WrappingShiftLeftI64, 105),
        (MachineSemanticKind::WrappingShiftRightI64, 106),
        (MachineSemanticKind::WrappingShiftRightU64, 107),
        (MachineSemanticKind::ExactShiftLeftI64, 108),
        (MachineSemanticKind::ExactShiftRightI64, 109),
        (MachineSemanticKind::ExactShiftRightU64, 110),
        (MachineSemanticKind::ExactDivideI64, 112),
        (MachineSemanticKind::ExactRemainderI64, 113),
    ] {
        assert_eq!(semantic_kind_tag(semantic), tag);
        eq!(alternative_family_tag(MachineAlternativeFamily::from(semantic)) => tag);
        assert!(MachineSemanticKind::ALL.contains(&semantic));
    }
    let keys = keys();
    eq!(keys.for_semantic(MachineSemanticKind::ExactRemainderU64) => Some(keys.remainder_u64));
    eq!(keys.for_semantic(MachineSemanticKind::WrappingDivideI64) => Some(keys.divide_i64));
    eq!(keys.for_semantic(MachineSemanticKind::WrappingSubtractI64) => Some(keys.subtract_i64));
    eq!(keys.for_semantic(MachineSemanticKind::ExactMultiplyI64Immediate) => keys.multiply_i64_immediate);
    eq!(keys.for_semantic(MachineSemanticKind::WrappingMultiplyI64Immediate) => keys.multiply_i64_immediate);
    eq!(keys.for_semantic(MachineSemanticKind::WrappingMultiplyI64) => Some(keys.multiply_i64));
    eq!(keys.for_semantic(MachineSemanticKind::BitwiseOrI64) => Some(keys.subtract_i64));
    eq!(keys.for_semantic(MachineSemanticKind::BitwiseNotI64) => Some(keys.copy_i64));
    eq!(keys.for_semantic(MachineSemanticKind::ExtendIntegerWord) => Some(keys.extend_integer_word));
    for semantic in [
        MachineSemanticKind::WrappingShiftLeftI64,
        MachineSemanticKind::WrappingShiftRightI64,
        MachineSemanticKind::WrappingShiftRightU64,
        MachineSemanticKind::ExactShiftLeftI64,
        MachineSemanticKind::ExactShiftRightI64,
        MachineSemanticKind::ExactShiftRightU64,
    ] {
        assert_eq!(keys.for_semantic(semantic), Some(keys.shift_i64));
    }
    let source = catalog();
    let baseline = machine_effect_catalog_identity(&source);
    for mutation in 0..4 {
        let mut changed = source.clone();
        match mutation {
            0 => changed.selected_keys.remainder_u64 = instruction(47),
            1 => changed.selected_keys.divide_i64 = instruction(47),
            2 => {
                changed
                    .declaration_by_semantic_mut(MachineSemanticKind::ExactRemainderU64)
                    .unwrap()
                    .semantic = MachineSemanticKind::ExactDivideU64
            }
            _ => {
                changed
                    .declaration_by_semantic_mut(MachineSemanticKind::WrappingDivideI64)
                    .unwrap()
                    .semantic = MachineSemanticKind::WrappingRemainderI64
            }
        }
        assert_ne!(
            baseline,
            machine_effect_catalog_identity(&changed),
            "mutation {mutation}"
        );
    }
}

#[test]
fn integer_float_conversions_select_their_exact_control_constraint() {
    use crate::{
        IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, IeeeFloatFormat,
        IeeeFloatIntegerCarrier, IeeeFloatToIntegerDomain,
    };

    let keys = keys();
    let semantic = |operation| {
        MachineSemanticKind::NearestIeeeFloatArithmetic(IeeeFloatArithmeticForm {
            operation,
            format: IeeeFloatFormat::Binary64,
        })
    };
    for operation in [
        IeeeFloatArithmeticOperation::FromInteger(IeeeFloatIntegerCarrier::U64),
        IeeeFloatArithmeticOperation::TruncateToInteger {
            target: IeeeFloatIntegerCarrier::U64,
            domain: IeeeFloatToIntegerDomain::Exact,
        },
        IeeeFloatArithmeticOperation::TruncateToInteger {
            target: IeeeFloatIntegerCarrier::I32,
            domain: IeeeFloatToIntegerDomain::Trapping,
        },
    ] {
        eq!(keys.for_semantic(semantic(operation)) => keys.ieee_float_conversion_control);
    }
    for operation in [
        IeeeFloatArithmeticOperation::Negate,
        IeeeFloatArithmeticOperation::FromInteger(IeeeFloatIntegerCarrier::I64),
        IeeeFloatArithmeticOperation::TruncateToInteger {
            target: IeeeFloatIntegerCarrier::I32,
            domain: IeeeFloatToIntegerDomain::Exact,
        },
        IeeeFloatArithmeticOperation::TruncateToInteger {
            target: IeeeFloatIntegerCarrier::I32,
            domain: IeeeFloatToIntegerDomain::Saturating,
        },
    ] {
        eq!(keys.for_semantic(semantic(operation)) => keys.ieee_float_unary);
    }

    let mut aliased = keys;
    aliased.ieee_float_conversion_control = aliased.ieee_float_unary;
    let inventory = aliased.in_identity_order();
    assert_eq!(
        inventory
            .iter()
            .filter(|key| Some(**key) == aliased.ieee_float_unary)
            .count(),
        1
    );
}

#[test]
fn saturating_catalog_identity_binds_keys_and_gives_every_carrier_a_distinct_family() {
    use crate::{SaturatingCarrier, SaturatingOperation, saturating_family_tag};
    eq!(saturating_family_tag(SaturatingOperation::Subtract, SaturatingCarrier::U64) => 54);
    eq!(saturating_family_tag(SaturatingOperation::Add, SaturatingCarrier::U64) => 55);
    eq!(saturating_family_tag(SaturatingOperation::Add, SaturatingCarrier::I32) => 60);
    eq!(saturating_family_tag(SaturatingOperation::Subtract, SaturatingCarrier::I32) => 61);
    eq!(saturating_family_tag(SaturatingOperation::Divide, SaturatingCarrier::I32) => 62);
    let mut tags = Vec::new();
    for carrier in SaturatingCarrier::ALL {
        for (semantic, family, operation) in [
            (
                MachineSemanticKind::SaturatingAdd(carrier),
                MachineAlternativeFamily::SaturatingAdd(carrier),
                SaturatingOperation::Add,
            ),
            (
                MachineSemanticKind::SaturatingSubtract(carrier),
                MachineAlternativeFamily::SaturatingSubtract(carrier),
                SaturatingOperation::Subtract,
            ),
            (
                MachineSemanticKind::SaturatingDivide(carrier),
                MachineAlternativeFamily::SaturatingDivide(carrier),
                SaturatingOperation::Divide,
            ),
            (
                MachineSemanticKind::SaturatingRemainder(carrier),
                MachineAlternativeFamily::SaturatingRemainder(carrier),
                SaturatingOperation::Remainder,
            ),
            (
                MachineSemanticKind::SaturatingMultiply(carrier),
                MachineAlternativeFamily::SaturatingMultiply(carrier),
                SaturatingOperation::Multiply,
            ),
        ] {
            let tag = saturating_family_tag(operation, carrier);
            assert_eq!(semantic_kind_tag(semantic), u16::from(tag));
            assert_eq!(alternative_family_tag(family), u16::from(tag));
            assert_eq!(MachineAlternativeFamily::from(semantic), family);
            assert!(MachineSemanticKind::ALL.contains(&semantic));
            tags.push(tag);
        }
    }
    let every_tag: std::collections::BTreeSet<(u16, Option<u8>)> = MachineSemanticKind::ALL
        .iter()
        .map(|semantic| {
            (
                semantic_kind_tag(*semantic),
                super::semantic_kind_payload(*semantic),
            )
        })
        .collect();
    assert_eq!(every_tag.len(), MachineSemanticKind::ALL.len());
    tags.sort_unstable();
    tags.dedup();
    assert_eq!(tags.len(), 40);
    let source = catalog();
    let baseline = machine_effect_catalog_identity(&source);
    for mutation in 0..9 {
        let mut changed = source.clone();
        match mutation {
            0 => changed.selected_keys.saturating_add_clamped = instruction(43),
            1 => changed.selected_keys.saturating_subtract_clamped = instruction(43),
            2 => changed.selected_keys.saturating_divide_signed = instruction(43),
            7 => changed.selected_keys.saturating_multiply_clamped = instruction(43),
            8 => changed.selected_keys.saturating_multiply_u64 = instruction(43),
            _ => {
                let (from, to) = match mutation {
                    3 => (
                        MachineSemanticKind::SaturatingAdd(SaturatingCarrier::I32),
                        MachineSemanticKind::SaturatingAdd(SaturatingCarrier::U64),
                    ),
                    4 => (
                        MachineSemanticKind::SaturatingSubtract(SaturatingCarrier::I32),
                        MachineSemanticKind::SaturatingAdd(SaturatingCarrier::I32),
                    ),
                    5 => (
                        MachineSemanticKind::SaturatingDivide(SaturatingCarrier::I32),
                        MachineSemanticKind::ExactDivideU64,
                    ),
                    _ => (
                        MachineSemanticKind::SaturatingAdd(SaturatingCarrier::I8),
                        MachineSemanticKind::SaturatingAdd(SaturatingCarrier::I16),
                    ),
                };
                changed
                    .declarations
                    .iter_mut()
                    .find(|declaration| declaration.semantic == from)
                    .unwrap()
                    .semantic = to;
            }
        }
        assert_ne!(
            baseline,
            machine_effect_catalog_identity(&changed),
            "mutation {mutation}"
        );
    }
}

#[test]
fn identity_binds_memory_call_and_subtraction_alternatives() {
    let source = catalog();
    let baseline = machine_effect_catalog_identity(&source);
    assert_eq!(baseline, machine_effect_catalog_identity(&source));

    let mut changed = source.clone();
    changed.target = NativeTarget::linux_arm64();
    assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    let mut changed = source.clone();
    changed.register_constraints = RegisterConstraintCatalogIdentity::from_bytes([2; 32]);
    assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    let mut changed = source.clone();
    changed.selected_keys.subtract_i64 = instruction(99);
    assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    let mut changed = source.clone();
    changed.selected_keys.call_unit.clear();
    assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    let mut changed = source.clone();
    let call = changed
        .declaration_by_semantic_mut(MachineSemanticKind::CallUnit)
        .unwrap();
    call.call = MachineCallEffect::InternalNormalReturnV1 {
        pre_call_stack_alignment: 32,
    };
    assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    let mut changed = source.clone();
    let subtract = changed
        .declaration_by_semantic_mut(MachineSemanticKind::ExactSubtractI64)
        .unwrap();
    subtract.edit_alternatives(|alts| {
        alts[0].applicability = MachineAlternativeApplicability::ResultAliasesOperand {
            result: 2,
            operand: 0,
        };
    });
    assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    let mut changed = source;
    changed.declarations[0].barrier = MachineBarrier::ControlFlow;
    assert_ne!(baseline, machine_effect_catalog_identity(&changed));
}

#[test]
fn identity_distinguishes_call_arity_order_and_role_boundaries() {
    let mut source = catalog();
    source
        .selected_keys
        .call_scalar
        .push(RegisterConstraintKey {
            family: RegisterConstraintFamily::Call,
            variant: 4,
        });
    let baseline = machine_effect_catalog_identity(&source);
    let mut reordered = source.clone();
    reordered.selected_keys.call_scalar.swap(0, 1);
    assert_ne!(baseline, machine_effect_catalog_identity(&reordered));
    let mut relabeled = source.clone();
    let structural_key = relabeled.selected_keys.call_unit.remove(0);
    relabeled
        .selected_keys
        .call_scalar
        .insert(0, structural_key);
    eq!(source.selected_keys.in_identity_order() => relabeled.selected_keys.in_identity_order());
    assert_ne!(baseline, machine_effect_catalog_identity(&relabeled));
}

#[test]
fn identity_distinguishes_foreign_call_and_return_role_boundaries() {
    let source = catalog();
    let mut relabeled = source.clone();
    let call_key = relabeled.selected_keys.call_normalized_foreign.remove(0);
    relabeled.selected_keys.return_aggregate.insert(0, call_key);
    eq!(source.selected_keys.in_identity_order() => relabeled.selected_keys.in_identity_order());
    assert_ne!(
        machine_effect_catalog_identity(&source),
        machine_effect_catalog_identity(&relabeled)
    );
}

#[test]
fn identity_distinguishes_narrow_load_keys_and_semantics() {
    let source = catalog();
    let baseline = machine_effect_catalog_identity(&source);
    for mutation in 0..3 {
        let mut changed = source.clone();
        match mutation {
            0 => changed.selected_keys.load8 = None,
            1 => changed.selected_keys.load16 = None,
            _ => {
                let load = changed
                    .declaration_by_semantic_mut(MachineSemanticKind::Load8)
                    .unwrap();
                load.semantic = MachineSemanticKind::Load16;
            }
        }
        assert_ne!(baseline, machine_effect_catalog_identity(&changed));
    }
}

macro_rules! pinned_family_tags {
    (
        unit { $( $u_var:ident => $u_tag:literal ),* $(,)? }
        sat { $( $s_var:ident ( $s_carrier:ident ) => $s_tag:literal ),* $(,)? }
    ) => {
        [
            $( (MachineAlternativeFamily::$u_var, $u_tag), )*
            $( (MachineAlternativeFamily::$s_var(SaturatingCarrier::$s_carrier), $s_tag), )*
        ]
    };
}

const PINNED_ALTERNATIVE_FAMILY_TAGS: [(MachineAlternativeFamily, u16); 726] = pinned_family_tags! {
    unit {
        InterruptControl => 256, MemoryFence => 257, CpuPause => 1902, PrefetchRead => 1903,
        InvokeNoNormal => 258, GlobalDescriptorTableLoad => 259,
        GlobalDescriptorTableStore => 260, FxStateSave => 419, FxStateRestore => 420,
        PrivilegeInterruptReturn => 421, PrivilegeSystemReturn => 422, SwapGsBase => 423,
        SoftwareInterrupt => 426, CpuFeatureProbe => 1948, TimeStampCounterRead => 507,
        PrivilegeInterruptReturnFullContext => 424, PrivilegeSystemReturnFullContext => 425,
        TaskRegisterActivate => 261, TaskRegisterRead => 262, CodeSegmentReload => 263,
        DataSegmentReload => 264, SegmentSelectorRead => 265, PortWrite => 239,
        SystemRegisterRead => 247, SystemRegisterWrite => 248, PortRegisterRead => 249,
        PortRegisterWrite => 250, ModelSpecificRead => 251, ModelSpecificWrite => 252,
        ProcessorHalt => 253, ControlRegisterRead => 254, ControlRegisterWrite => 255,
        AtomicFence => 238, Crash => 111, InstalledInterruptCpuCheck => 266,
        InstalledInterruptTaskCommit => 267, InstalledInterruptTablePublication => 268,
        PrivilegedCrash => 269, PackedAddI16x8 => 273, PackedSubI16x8 => 274,
        PackedShuffleI16x8 => 275, PackedShuffleGeneralI16x8 => 276,
        PackedShiftRightArithmeticI16x8 => 277, PackedWidenU8x8ToI16x8 => 278,
        PackedNarrowI16x8ToU8x8Saturating => 279, PackedLoadI16x4ZeroExtend => 280,
        PackedWidenU8x4ToI16x8 => 281, PackedNarrowI16x8ToU8x4Saturating => 282,
        PackedLoad128 => 283, PackedStore128 => 284, PackedLoad64ZeroExtend => 285,
        PackedStore64 => 286, PackedLoad32ZeroExtend => 287, PackedStore32 => 288,
        PackedMaterializeZero => 289, PackedFromGpr64ZeroExtend => 290, PackedBroadcastGpr => 605,
        PackedFromGpr64Pair => 291, PackedAddI16x8Reg => 292, PackedSubI16x8Reg => 293,
        PackedShiftRightArithmeticI16x8Reg => 294, PackedShuffleI16x8Reg => 295,
        PackedWidenU8x8ToI16x8Reg => 296, PackedNarrowI16x8ToU8x8SaturatingReg => 297,
        PackedAddU8x16 => 298, PackedMinI16x8 => 299, PackedCmpGtI16x8 => 300,
        PackedBitAndI16x8 => 301, PackedBitAndNotI16x8 => 302, PackedAbsI16x8 => 303,
        PackedAddU8x16Reg => 304, PackedMinI16x8Reg => 305, PackedCmpGtI16x8Reg => 306,
        PackedBitAndI16x8Reg => 307, PackedBitAndNotI16x8Reg => 308, PackedAbsI16x8Reg => 309,
        PackedAddU32x4 => 311, PackedUdotU8x16ToU32x4 => 312, PackedBitXorU64x2 => 313,
        PackedClmulStepU64x2 => 314, PackedAesEncryptRound => 1931,
        PackedAesEncryptLastRound => 1932, PackedAesDecryptRound => 1933,
        PackedAesDecryptLastRound => 1934, PackedSha256Message1 => 1935,
        PackedSha256Message2 => 1936, PackedSha256Rounds2 => 1937, PackedAddU32x4Reg => 315,
        PackedUdotU8x16ToU32x4Reg => 316, PackedBitXorU64x2Reg => 317,
        PackedClmulStepU64x2Reg => 318, PackedClmulXorU64x2Reg => 319, PackedAddF32x4 => 320,
        PackedIntegerBinary512 => 1993, PackedIntegerUnary512 => 1994,
        PackedInsertHigh256Of512Reg => 1996, PackedVexShiftLeftUniformI16x8Reg => 1999,
        PackedExtract256Of512Reg => 1997, PackedWidenU8x32ToI16x32Reg => 1998,
        PackedBroadcastGpr512 => 1995, PackedAddF32x16 => 1941, PackedSubF32x4 => 321,
        PackedMulF32x4 => 322, PackedMulF32x16 => 1942, PackedFmaF32x4 => 323,
        PackedUsdotAddU8I8x64ToI32x16 => 1944, Vpternlogd128 => 2019, Vpternlogd256 => 2020,
        Vpternlogd512 => 2021, PackedFmaF32x16 => 1943, PackedAddF32x4Reg => 324,
        PackedSubF32x4Reg => 325, PackedMulF32x4Reg => 326, PackedFmaF32x4Reg => 327,
        PackedAbsDiffI16x8 => 328, PackedMulI16x8 => 329, PackedTblU8x16 => 330,
        PackedBitOrU8x16 => 331, PackedMulI32x4 => 332, PackedShiftRightArithmeticI32x4 => 333,
        PackedWidenI16x4ToI32x4 => 334, PackedNarrowI32x4ToI16x4Saturating => 335,
        PackedSubI32x4 => 345, PackedPackI32x4PairToI16x8Saturating => 346,
        PackedDeinterleave3U8x16 => 347, PackedInterleave3U8x16 => 348, PackedConcatU8x8 => 349,
        PackedDeinterleave4U8x16 => 350, PackedAbsDiffI16x8Reg => 336,
        PackedDifferenceReg => 1955, PackedBitSelectI16x8Reg => 337, PackedMulI16x8Reg => 338,
        PackedTblU8x16Reg => 339, PackedSanitizeTblIndicesU8x16Reg => 608,
        PackedTblU8x16RawReg => 609, PackedBitOrU8x16Reg => 340, PackedMulI32x4Reg => 341,
        PackedShiftRightArithmeticI32x4Reg => 342, PackedWidenI16x4ToI32x4Reg => 343,
        PackedNarrowI32x4ToI16x4SaturatingReg => 344, PackedNarrowI32x4ToI16x4WrappingReg => 1954,
        PackedSubI32x4Reg => 351, PackedPackI32x4PairToI16x8SaturatingReg => 352,
        PackedNarrowPairI16x8ToU8x16Saturating => 353, PackedInterleave4U8x16 => 354,
        PackedInterleave4U8x8 => 355, PackedWidenDupU8x4ToI16x8 => 356,
        PackedRoundingShiftRightArithmeticI32x4 => 357,
        PackedNarrowPairI16x8ToU8x16SaturatingReg => 358, PackedWidenDupU8x4ToI16x8Reg => 359,
        PackedRoundingShiftRightArithmeticI32x4Reg => 360, PackedWidenLowI16x8ToI32x4 => 361,
        PackedWidenHighI16x8ToI32x4 => 362, PackedWidenLowI16x8ToI32x4Reg => 363,
        PackedWidenHighI16x8ToI32x4Reg => 364, ShiftLeftI64Immediate => 367,
        ShiftRightU64Immediate => 368, ShiftRightI64Immediate => 369,
        RotateRightI64Immediate => 588, RotateRightI32Immediate => 688, BitwiseAndI64Mask => 370,
        ExtractBitsU64 => 623, WrappingAddI64Immediate => 610, BitwiseAndI64Immediate => 611,
        BitwiseOrI64Immediate => 622, BitwiseXorI64Immediate => 612, PackedMulAddI32x4Reg => 371,
        PackedMulSubI32x4Reg => 2032, PackedMulAddI16x8Reg => 615, PackedMulSubI16x8Reg => 616,
        PackedWidenAddU8x8ToI16x8 => 617, PackedWidenAddLowU8x16ToI16x8 => 618,
        PackedWidenAddHighU8x16ToI16x8 => 619, PackedWidenAddU8x8ToI16x8Reg => 620,
        PackedWidenAddHighU8x16ToI16x8Reg => 621, PackedWidenMulU8x8ToU16x8Reg => 630,
        PackedWidenMulAddU8x8ToU16x8Reg => 631,
        PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg => 632,
        PackedLoad128FramePair => 662, PackedStore128FramePair => 663,
        PackedUdotAddU8x16ToU32x4 => 664, PackedUdotAddU8x16ToU32x4Reg => 665,
        PackedSdotAddI8x16ToI32x4 => 666, PackedSdotAddI8x16ToI32x4Reg => 667,
        PackedCmpGeU16x8Reg => 673, PackedCmpGtU16x8Reg => 674, PackedSubHalvingU16x8Reg => 675,
        PackedShiftLanesI16x8Reg => 676, PackedShiftLeftUniformI16x8Reg => 1962,
        PackedSseBinary128Reg => 1964, PackedSseUnary128Reg => 1979,
        PackedSseMaterializeZero => 1980, PackedSadU8x32Reg => 1982,
        PackedSaturatingAddI8x32Reg => 2000, PackedSaturatingAddU16x16Reg => 2012,
        PackedSaturatingSubU16x16Reg => 2013, PackedCmpEqI16x16Reg => 2014,
        PackedAddI64x4Reg => 2015, PackedSubI64x4Reg => 2016, PackedCmpEqI64x4Reg => 2017,
        PackedCmpGtI64x4Reg => 2018, PackedSaturatingSubI8x32Reg => 2001,
        PackedMinI8x32Reg => 2002, PackedMaxI8x32Reg => 2003, PackedCmpGtI8x32Reg => 2004,
        PackedAbsI8x32Reg => 2005, PackedAbsI16x16Reg => 1983, PackedAbsI32x8Reg => 1984,
        PackedMinU16x16Reg => 1985, PackedMaxU16x16Reg => 1986, PackedMinU32x8Reg => 1987,
        PackedMaxU32x8Reg => 1988, PackedShiftLanesU16x8Reg => 677,
        PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => 678,
        PackedAbsF32x4Reg => 679, PackedAbsF64x2Reg => 680, PackedNegF64x2Reg => 681,
        PackedReduceIntReg => 682, PackedReduceFloatReg => 683,
        PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg => 372,
        PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg => 562,
        PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg => 2043,
        PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => 563, PackedCmpEqU8x16 => 373,
        PackedCmpGtI8x16 => 374, PackedBitAndU8x16 => 375, PackedMovemaskU8x16 => 376,
        PackedMovemaskU32x4 => 624, PackedMovemaskU64x2 => 626, PackedCmpEqU8x16Reg => 377,
        PackedCmpGtI8x16Reg => 378, PackedBitAndU8x16Reg => 379, PackedShiftLeftU32x4 => 380,
        PackedShiftRightLogicalU32x4 => 381, PackedBitAndU32x4 => 382,
        PackedBitAndNotU32x4 => 383, PackedBitXorU32x4 => 384, PackedBitOrU32x4 => 385,
        PackedShiftLeftU32x4Reg => 386, PackedShiftRightLogicalU32x4Reg => 387,
        PackedBitAndU32x4Reg => 388, PackedBitAndNotU32x4Reg => 389, PackedBitXorU32x4Reg => 390,
        PackedBitOrU32x4Reg => 391, PackedCopy128Reg => 392, PackedConcatU8x8Reg => 393,
        PackedShuffleGeneralI16x8Reg => 394, PackedDeinterleave3U8x16MemToRegs => 395,
        PackedInterleave3U8x16RegsToMem => 396, PackedDeinterleave4U8x16MemToRegs => 397,
        PackedInterleave4U8x16RegsToMem => 398, PackedInterleave4U8x8RegsToMem => 399,
        ScalarFloatBinaryReg => 403, ScalarFloatUnaryReg => 404, ScalarFloatCompareReg => 405,
        VZeroUpper => 406, PackedLoad512 => 1945, PackedLoad256 => 407, PackedStore512 => 1946,
        PackedStore256 => 408, PackedCopy512Reg => 1947, PackedCopy256Reg => 409,
        PackedMaterializeZero256 => 1938, PackedMaterializeZero512 => 2024,
        PackedBroadcastGpr256 => 1939, PackedSplatF32x8Reg => 410, PackedAddF32x8Reg => 411,
        PackedSubF32x8Reg => 412, PackedMulF32x8Reg => 413, PackedFmaF32x8Reg => 414,
        PackedSdotAddI8x32ToI32x8Reg => 720, PackedUsdotAddU8I8x32ToI32x8Reg => 721,
        PackedAvxVnniDotAddU8I8x32Reg => 1930, PackedConvertF16x8ToF32x8Reg => 722,
        PackedConvertF32x8ToF16x8Reg => 723, PackedHsumF32x8ToF32Reg => 415,
        PackedAddI16x16Reg => 635, PackedSubI16x16Reg => 636, PackedMaddI16x16ToI32x8Reg => 637,
        PackedAddI32x8Reg => 638, PackedSubI32x8Reg => 639, PackedMulI32x8Reg => 640,
        PackedPackI32x8ToI16x16Reg => 641, PackedNarrowI16x16ToU8x32Reg => 642,
        PackedSraI16x16Reg => 643, PackedSraI32x8Reg => 644, PackedSllI32x8Reg => 1963,
        PackedWidenU8x16ToI16x16Reg => 645, PackedWidenI16x8ToI32x8Reg => 646,
        PackedAddU8x32Reg => 651, PackedSubU8x32Reg => 652, PackedSaturatingAddU8x32Reg => 739,
        PackedSaturatingSubU8x32Reg => 740, PackedSaturatingAddI16x16Reg => 2010,
        PackedSaturatingSubI16x16Reg => 2011, PackedMulHighRoundScaleI16x8RawReg => 741,
        PackedMulHighRoundScaleI16x16RawReg => 742, PackedXorU8x32Reg => 653,
        PackedAndU8x32Reg => 654, PackedOrU8x32Reg => 655, PackedMinU8x32Reg => 656,
        PackedShuffleBytesU8x32Reg => 708, PackedMaxU8x32Reg => 657, PackedEqualU8x32Reg => 658,
        PackedUnpackLowWordsI16x16Reg => 659, PackedUnpackHighWordsI16x16Reg => 660,
        PackedPackInLanesI32x8ToI16x16Reg => 661, PackedUnpackLowDoublewordsI16x16Reg => 668,
        PackedUnpackHighDoublewordsI16x16Reg => 669, PackedUnpackLowQuadwordsI16x16Reg => 670,
        PackedUnpackHighQuadwordsI16x16Reg => 671, PackedNarrowPairInLanesI16x16ToU8x32Reg => 672,
        PackedBroadcastLoad64To256 => 689, PackedBroadcastLoad128To256 => 690,
        PackedExtractLow128Of256Reg => 691, PackedExtractHigh128Of256Reg => 692,
        PackedBlendHalvesI256Reg => 693, PackedInsertHigh128Of256Reg => 731,
        PackedWidenLowInLanesU8x32Reg => 694, PackedWidenHighInLanesU8x32Reg => 695,
        PackedToGpr64 => 418, PackedHighToGpr64 => 460, PackedLaneToGpr => 2033,
        PackedMovemaskU8x16Reg => 606, PackedMovemaskU32x4Reg => 625,
        PackedMovemaskU64x2Reg => 627, Float64ToVector128 => 427, Vector128ToFloat64 => 428,
        MaterializeScalarFloatImmediate => 430, ScalarFloatCompareFlags => 431, SelectI64 => 564,
        LoadIndexed8 => 595, LoadIndexed16 => 591, LoadIndexed32 => 592, LoadIndexed64 => 593,
        StoreIndexed => 596, CompareMemI64 => 597, CompareMemByteImmediate => 594,
        CompareMemI64Immediate => 589, AddMemI64 => 590, CopyFloat64 => 432,
        PackedSubU8x16 => 436, PackedMinU8x16 => 437, PackedMaxU8x16 => 438,
        PackedCmpEqU32x4 => 439, PackedCmpGtI32x4 => 440, PackedSubU8x16Reg => 441,
        PackedMinU8x16Reg => 442, PackedMaxU8x16Reg => 443, PackedCmpEqU32x4Reg => 444,
        PackedCmpGtI32x4Reg => 445, PackedDivF32x4 => 446, PackedAddF64x2 => 447,
        PackedSubF64x2 => 448, PackedMulF64x2 => 449, PackedDivF64x2 => 450,
        PackedDivF32x4Reg => 451, PackedAddF64x2Reg => 452, PackedSubF64x2Reg => 453,
        PackedMulF64x2Reg => 454, PackedDivF64x2Reg => 455, PackedMulHighI16x8 => 456,
        PackedMulHighRoundScaleI16x8 => 457, PackedMulHighI16x8Reg => 458,
        PackedMulHighRoundScaleI16x8Reg => 459, PackedAddU64x2 => 461, PackedSubU64x2 => 462,
        PackedMaxI16x8 => 463, PackedCmpEqI16x8 => 464, PackedAddU64x2Reg => 465,
        PackedSubU64x2Reg => 466, PackedMaxI16x8Reg => 467, PackedCmpEqI16x8Reg => 468,
        PackedSaturatingAddU8x16 => 475, PackedSaturatingSubU8x16 => 476,
        PackedSaturatingAddI8x16 => 477, PackedSaturatingSubI8x16 => 478,
        PackedSaturatingAddI16x8 => 479, PackedSaturatingSubI16x8 => 480,
        PackedSaturatingAddU16x8 => 481, PackedSaturatingSubU16x8 => 482,
        PackedSaturatingAddU8x16Reg => 483, PackedSaturatingSubU8x16Reg => 484,
        PackedSaturatingAddI8x16Reg => 485, PackedSaturatingSubI8x16Reg => 486,
        PackedSaturatingAddI16x8Reg => 487, PackedSaturatingSubI16x8Reg => 488,
        PackedSaturatingAddU16x8Reg => 489, PackedSaturatingSubU16x8Reg => 490,
        PackedMinI8x16 => 491, PackedMaxI8x16 => 492, PackedMinU16x8 => 493,
        PackedMaxU16x8 => 494, PackedMinI32x4 => 495, PackedMaxI32x4 => 496,
        PackedMinU32x4 => 497, PackedMaxU32x4 => 498, PackedMinI8x16Reg => 499,
        PackedMaxI8x16Reg => 500, PackedMinU16x8Reg => 501, PackedMaxU16x8Reg => 502,
        PackedMinI32x4Reg => 503, PackedMaxI32x4Reg => 504, PackedMinU32x4Reg => 505,
        PackedMaxU32x4Reg => 506, PackedAvgU8x16 => 508, PackedAvgU16x8 => 509,
        PackedMulHighU16x8 => 510, PackedMulAddWordsToI32x4 => 511, PackedCmpEqU64x2 => 512,
        PackedCmpGtI64x2 => 513, PackedAvgU8x16Reg => 514, PackedAvgU16x8Reg => 515,
        PackedMulHighU16x8Reg => 516, PackedMulAddWordsToI32x4Reg => 517,
        PackedCmpEqU64x2Reg => 518, PackedCmpGtI64x2Reg => 519, PackedSqrtF32x4 => 520,
        PackedSqrtF64x2 => 521, PackedSqrtF32x4Reg => 522, PackedSqrtF64x2Reg => 523,
        PackedShiftLeftI16x8 => 524, PackedShiftRightLogicalI16x8 => 525,
        PackedShiftLeftU64x2 => 526, PackedShiftRightLogicalU64x2 => 527,
        PackedShiftLeftI16x8Reg => 528, PackedShiftRightLogicalI16x8Reg => 529,
        PackedShiftLeftU64x2Reg => 530, PackedShiftRightLogicalU64x2Reg => 531,
        PackedCmpEqF32x4 => 532, PackedCmpLtF32x4 => 533, PackedCmpLeF32x4 => 534,
        PackedCmpEqF64x2 => 535, PackedCmpLtF64x2 => 536, PackedCmpLeF64x2 => 537,
        PackedCmpEqF32x4Reg => 538, PackedCmpLtF32x4Reg => 539, PackedCmpLeF32x4Reg => 540,
        PackedCmpEqF64x2Reg => 541, PackedCmpLtF64x2Reg => 542, PackedCmpLeF64x2Reg => 543,
        PackedFmaF64x2 => 544, PackedTableLookup2U8x16 => 586, PackedAbsI8x16 => 545,
        PackedAbsI32x4 => 546, PackedFmaF64x2Reg => 547, PackedTableLookup2U8x16Reg => 587,
        PackedAbsI8x16Reg => 548, PackedAbsI32x4Reg => 549, PackedShiftLeftBytesU8x16 => 550,
        PackedShiftRightBytesU8x16 => 551, PackedShiftLeftBytesU8x16Reg => 552,
        PackedShiftRightBytesU8x16Reg => 553, PackedConvertI32x4ToF32x4 => 554,
        PackedConvertF32x4ToI32x4Saturating => 555, PackedConvertI32x4ToF32x4Reg => 556,
        PackedConvertF32x4ToI32x4SaturatingReg => 557, PackedAlignRightBytesU8x16 => 558,
        PackedAlignRightBytesU8x16Reg => 559, PackedShuffleU32x4 => 560,
        PackedShuffleU32x4Reg => 561, PackedMinF32x4 => 577, PackedMaxF32x4 => 578,
        PackedMinF64x2 => 579, PackedMaxF64x2 => 580, PackedMinF32x4Reg => 581,
        PackedMaxF32x4Reg => 582, PackedMinF64x2Reg => 583, PackedMaxF64x2Reg => 584,
        PackedNegF32x4 => 598, PackedNegF32x4Reg => 599, PackedBitSelectF32x4 => 600,
        PackedBitSelectF32x4Reg => 601, PackedLoad32ZeroExtendIndexed => 602,
        PackedLoad32ScaledIndexed => 1981, PackedStore32Indexed => 603,
        PackedLoad128Indexed => 633, PackedStore128Indexed => 634, PackedLoad256Indexed => 1960,
        PackedStore256Indexed => 1961, PackedStore64Indexed => 1953,
        PackedLoad64ZeroExtendIndexed => 1971, PackedWidenMulI16x4ToI32x4Reg => 1972,
        PackedWidenMulAddI16x4ToI32x4Reg => 1973, PackedWidenMulI32x2ToI64x2Reg => 2034,
        PackedWidenMulHighI32x4ToI64x2Reg => 2035, PackedWidenMulU32x2ToU64x2Reg => 2036,
        PackedWidenMulHighU32x4ToU64x2Reg => 2037, PackedWidenMulAddI32x2ToI64x2Reg => 2038,
        PackedWidenMulAddHighI32x4ToI64x2Reg => 2039, PackedWidenMulAddU32x2ToU64x2Reg => 2040,
        PackedWidenMulAddHighU32x4ToU64x2Reg => 2041, PackedWidenHighU8x16ToI16x8Reg => 1974,
        PackedWidenMulHighU8x16ToU16x8Reg => 1975, PackedWidenMulAddHighU8x16ToU16x8Reg => 1976,
        PackedWidenMulHighI16x8ToI32x4Reg => 1977, PackedWidenMulAddHighI16x8ToI32x4Reg => 1978,
        Load64Pair => 647, Store64Pair => 648, PackedLoad128Pair => 649,
        PackedStore128Pair => 650, PackedStore128Streaming => 2042, CopyBytes => 59,
        VectorCopyBytes => 1949, StreamingCopy => 1904, Bmi1AndnI64 => 2022, Bmi1BlsrI64 => 2031,
        Bmi2BzhiU64 => 2023, BitwiseAndI64 => 51, BitwiseXorI64 => 52, CallAggregate => 35,
        ReturnAggregate => 36, HostedExitProcessI32 => 31, LoadPacked3 => 46, LoadPacked5 => 47,
        LoadPacked6 => 48, LoadPacked7 => 49, StorePacked => 50, Load8 => 33, Load16 => 34,
        Load32 => 30, Float32ToBits => 26, Float64ToBits => 27, BitsToFloat32 => 28,
        BitsToFloat64 => 29, Load8Indexed => 21, Load16Indexed => 270, Load32Indexed => 271,
        Load64Indexed => 272, CompareI64Zero => 0, MaterializeI64 => 1, CopyI64 => 2,
        ExactAddI64 => 3, ExactAddI64Immediate => 4, ExactSubtractI64 => 5, ExactDivideU64 => 56,
        MultiplyHighU64 => 684, MultiplyHighI64 => 685, ExactMultiplyI64Immediate => 1951,
        WrappingMultiplyI64Immediate => 1952, ExactSubtractI64Immediate => 8,
        WrappingSubtractI64Immediate => 607, ConditionalBranchNonZero => 6,
        ConditionalBranchZero => 429, BranchIfNonZeroI64 => 566, BranchIfZeroI64 => 567,
        ReturnScalar => 7, ReturnUnit => 9, CompareI64 => 10, CompareI64Immediate => 53,
        ConditionalCompareI64 => 613, ConditionalCompareI64Immediate => 614,
        ConditionalBranchU64LessThan => 11, ConditionalBranchI64LessThan => 12,
        ConditionalBranchU64GreaterOrEqual => 434, ConditionalBranchI64GreaterOrEqual => 435,
        ConditionalBranchU64LessOrEqual => 686, ConditionalBranchU64GreaterThan => 687,
        CallScalar => 13, Jump => 14, ZeroExtendU8 => 15, ZeroExtendU32 => 20,
        ZeroExtendU16 => 37, ExtendIntegerWord => 310, SignExtendI8 => 38, SignExtendI16 => 39,
        SignExtendI32 => 40, Load64 => 16, Store64 => 17, Load8Frame => 568, Load16Frame => 569,
        Load32Frame => 570, Load64Frame => 571, Store8Frame => 572, Store16Frame => 573,
        Store32Frame => 574, PackedLoad256Frame => 2006, PackedLoad512Frame => 2008,
        PackedLoad128Frame => 575, PackedStore256Frame => 2007, PackedStore512Frame => 2009,
        PackedStore128Frame => 576, LoadFloat64Frame => 628, StoreFloat64Frame => 629,
        FrameAddress => 18, ImageAddress => 232, ScanByteSequence => 233,
        CompareByteSequences => 234, ZeroBytes => 235, VectorZeroBytes => 1950,
        LoadEncodedScalar => 236, StoreEncodedScalar => 237, CallUnit => 19, TailCall => 433,
        ByteViewAddress => 22, AddShiftedLeftI64 => 565, MultiplyAddI64 => 585,
        CompareShiftedI64 => 696, CompareShiftedI32 => 699, TestShiftedI64 => 697,
        TestShiftedI32 => 700, PackedMulI16x16Reg => 701, PackedMulHighRoundScaleI16x16Reg => 702,
        PackedWidenU8x8ToI32x8Reg => 703, PackedUnpackLowBytesU8x32Reg => 704,
        PackedUnpackHighBytesU8x32Reg => 705, PackedUnpackLowBytesU8x16Reg => 706,
        PackedUnpackHighBytesU8x16Reg => 707, PackedUsdotAddU8I8x16ToI32x4 => 709,
        PackedUsdotAddU8I8x16ToI32x4Reg => 710, PackedConvertF16x4ToF32x4Reg => 711,
        PackedConvertF32x4ToF16x4Reg => 712, PackedMinI32x8Reg => 713, PackedMaxI32x8Reg => 714,
        PackedSrlI32x8Reg => 715, PackedPermuteVarI32x8Reg => 716, PackedMinI16x16Reg => 717,
        PackedMaxI16x16Reg => 718, PackedSllI16x16Reg => 719, PackedMinF32x8Reg => 724,
        PackedMaxF32x8Reg => 725, PackedConvertF32x8ToI32x8SaturatingReg => 726,
        PackedConvertI32x8ToF32x8Reg => 727, PackedCmpGtI16x16Reg => 728,
        PackedCmpF32x8Reg => 738, PackedAndNotU8x32Reg => 729, PackedAbsDiffI16x16Reg => 730,
        PackedMulHighI16x16Reg => 732, PackedMulAddBytesU8I8SatToI16x8 => 733,
        PackedMulAddBytesU8I8SatToI16x8Reg => 734, PackedMulAddBytesU8I8SatToI16x16Reg => 735,
        PackedAlignRightBytesU8x32Reg => 736, PackedPermute2x128I16x16Reg => 737,
        ShiftedAluI64 => 604, ShiftedAluI32 => 698, HostedWriteByteI32 => 23, Store => 24,
        AddressOffset => 25, MaterializeBooleanEqual => 41, MaterializeBooleanNotEqual => 1940,
        MaterializeBooleanU64LessThan => 42, MaterializeBooleanI64LessThan => 43,
        MaterializeBooleanU64LessOrEqual => 44, MaterializeBooleanI64LessOrEqual => 45,
        WrappingRemainderI64 => 57, WrappingAddI64 => 58, NormalizedForeignCall => 87,
        ExactMultiplyI64 => 88, ExactRemainderU64 => 89, WrappingSubtractI64 => 90,
        WrappingMultiplyI64 => 91, WrappingDivideI64 => 92, BitwiseOrI64 => 93,
        LzcntU64 => 2050,
        LzcntU32 => 2051,
        LeadingZerosNonZeroU64 => 2052,
        LeadingZerosNonZeroU32 => 2053,
        TrailingZerosNonZeroU64 => 2054,
        TrailingZerosNonZeroU32 => 2055,
        BitwiseNotI64 => 94, Bmi1TrailingZerosU64 => 1991, Bmi1TrailingZerosU32 => 1992,
        PackedMovemaskU8x32Reg => 2025, PackedSrlI16x16Reg => 2026, CountOnesU64 => 2027,
        CountOnesU32 => 2028, Sse42CountOnesU64 => 2029, Sse42CountOnesU32 => 2030,
        TrailingZerosU64 => 469, TrailingZerosU32 => 470, LeadingZerosU64 => 471,
        LeadingZerosU32 => 472, SwapBytesU64 => 473, SwapBytesU32 => 474,
        SaveFloatingControl => 103, RestoreFloatingControl => 104, WrappingShiftLeftI64 => 105,
        WrappingShiftRightI64 => 106, WrappingShiftRightU64 => 107, ExactShiftLeftI64 => 108,
        ExactShiftRightI64 => 109, ExactShiftRightU64 => 110, Bmi2WrappingShiftI64 => 1989,
        Bmi2ExactShiftI64 => 1990, ExactDivideI64 => 112, ExactRemainderI64 => 113,
    }
    sat {
        SaturatingAdd(I8) => 63, SaturatingAdd(I16) => 64, SaturatingAdd(I32) => 60,
        SaturatingAdd(I64) => 66, SaturatingAdd(U8) => 67, SaturatingAdd(U16) => 68,
        SaturatingAdd(U32) => 69, SaturatingAdd(U64) => 55, SaturatingSubtract(I8) => 71,
        SaturatingSubtract(I16) => 72, SaturatingSubtract(I32) => 61,
        SaturatingSubtract(I64) => 74, SaturatingSubtract(U8) => 75,
        SaturatingSubtract(U16) => 76, SaturatingSubtract(U32) => 77,
        SaturatingSubtract(U64) => 54, SaturatingDivide(I8) => 79, SaturatingDivide(I16) => 80,
        SaturatingDivide(I32) => 62, SaturatingDivide(I64) => 82, SaturatingDivide(U8) => 83,
        SaturatingDivide(U16) => 84, SaturatingDivide(U32) => 85, SaturatingDivide(U64) => 86,
        SaturatingRemainder(I8) => 95, SaturatingRemainder(I16) => 96,
        SaturatingRemainder(I32) => 97, SaturatingRemainder(I64) => 98,
        SaturatingRemainder(U8) => 99, SaturatingRemainder(U16) => 100,
        SaturatingRemainder(U32) => 101, SaturatingRemainder(U64) => 102,
        SaturatingMultiply(I8) => 114, SaturatingMultiply(I16) => 115,
        SaturatingMultiply(I32) => 116, SaturatingMultiply(I64) => 117,
        SaturatingMultiply(U8) => 118, SaturatingMultiply(U16) => 119,
        SaturatingMultiply(U32) => 120, SaturatingMultiply(U64) => 121,
    }
};

#[test]
fn alternative_family_tag_is_pinned_for_every_family() {
    for (family, expected) in PINNED_ALTERNATIVE_FAMILY_TAGS {
        assert_eq!(alternative_family_tag(family), expected, "{family:?}");
    }
    for semantic in MachineSemanticKind::ALL {
        let family = MachineAlternativeFamily::from(semantic);
        if matches!(
            family,
            MachineAlternativeFamily::AccessorScalarAccess(_)
                | MachineAlternativeFamily::TrappingInteger(_)
                | MachineAlternativeFamily::AtomicAccess(_)
                | MachineAlternativeFamily::NearestIeeeFloatArithmetic(_)
                | MachineAlternativeFamily::FloatResultPolicy(_)
        ) {
            continue;
        }
        assert!(
            PINNED_ALTERNATIVE_FAMILY_TAGS
                .iter()
                .any(|(pinned, _)| *pinned == family),
            "{family:?} has no pinned identity tag",
        );
    }
}

const PINNED_TRAPPING_FAMILY_TAGS: [(TrappingOperation, SaturatingCarrier, u16); 7] = [
    (TrappingOperation::Add, SaturatingCarrier::I8, 122),
    (TrappingOperation::Add, SaturatingCarrier::U64, 129),
    (TrappingOperation::Subtract, SaturatingCarrier::I8, 130),
    (TrappingOperation::Remainder, SaturatingCarrier::I64, 157),
    (TrappingOperation::ShiftLeft, SaturatingCarrier::U8, 166),
    (
        TrappingOperation::Convert { source: Signed },
        SaturatingCarrier::I8,
        178,
    ),
    (
        TrappingOperation::Convert { source: Unsigned },
        SaturatingCarrier::U64,
        193,
    ),
];

#[test]
fn trapping_family_tags_are_dense_distinct_and_pinned() {
    for (operation, carrier, expected) in PINNED_TRAPPING_FAMILY_TAGS {
        let form = TrappingForm { operation, carrier };
        let family = MachineAlternativeFamily::TrappingInteger(form);
        assert_eq!(alternative_family_tag(family), expected, "{form:?}");
        eq!(semantic_kind_tag(MachineSemanticKind::TrappingInteger(form)) => expected);
    }
    let fixed = PINNED_ALTERNATIVE_FAMILY_TAGS
        .iter()
        .map(|(_, tag)| *tag)
        .collect::<std::collections::BTreeSet<_>>();
    for form in TrappingForm::ALL {
        let tag = alternative_family_tag(MachineAlternativeFamily::TrappingInteger(form));
        assert_eq!(tag, 122 + u16::from(form.ordinal()));
        assert!(!fixed.contains(&tag), "{form:?} aliases a fixed family tag");
        assert!(MachineSemanticKind::ALL.contains(&MachineSemanticKind::TrappingInteger(form)));
    }
    let every_tag = MachineSemanticKind::ALL
        .iter()
        .map(|semantic| {
            (
                semantic_kind_tag(*semantic),
                super::semantic_kind_payload(*semantic),
            )
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(every_tag.len(), MachineSemanticKind::ALL.len());
}

#[test]
fn atomic_family_tags_and_encoded_widths_are_pinned() {
    for (ordinal, form) in crate::AtomicForm::ALL.into_iter().enumerate() {
        assert_eq!(usize::from(form.ordinal()), ordinal);
        let once = matches!(form.operation, crate::AtomicOperation::CompareExchangeOnce);
        let tag = if form.width == crate::AtomicWidth::Bits128 {
            246
        } else if once {
            u16::from(crate::AtomicForm::ONCE_FAMILY_TAG)
        } else {
            194 + u16::from(form.ordinal())
        };
        assert!(tag < 230 || matches!(tag, 240 | 246), "{form:?} {tag}");
        assert_eq!(
            alternative_family_tag(MachineAlternativeFamily::AtomicAccess(form)),
            tag,
            "{form:?}"
        );
        eq!(semantic_kind_tag(MachineSemanticKind::AtomicAccess(form)) => tag);
        assert_eq!(
            super::semantic_kind_payload(MachineSemanticKind::AtomicAccess(form)),
            once.then(|| form.width.ordinal())
        );
        let encoded = pinned_effects(
            MachineEncodedMemoryEffect::AtomicPointerV1 {
                pointer_operand: 0x0201,
                form,
            },
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
            MachineEncodedControlEffect::FallThroughV1,
        );
        let mut expected = EMPTY_LIST_PREFIX.to_vec();
        expected.extend_from_slice(&[11, 1, 2, ordinal as u8, 0, 1, 0]);
        assert_eq!(encoded_identity(&encoded), expected);
    }
}

#[test]
fn machine_alternative_key_identity_bytes_are_pinned() {
    for (family, tag) in PINNED_ALTERNATIVE_FAMILY_TAGS {
        let mut bytes = Vec::new();
        encode_machine_alternative_key_identity(
            &mut bytes,
            MachineAlternativeKey {
                family,
                variant: 0x0403_0201,
            },
        );
        let mut expected = tag.to_le_bytes().to_vec();
        expected.extend([0x01, 0x02, 0x03, 0x04]);
        assert_eq!(bytes, expected, "{family:?}");
    }
}

fn pinned_effects(
    memory: MachineEncodedMemoryEffect,
    stack: MachineEncodedStackEffect,
    trap: MachineEncodedTrapBehavior,
    control: MachineEncodedControlEffect,
) -> MachineEncodedEffects {
    MachineEncodedEffects {
        external_operand_reads: Vec::new(),
        external_operand_writes: Vec::new(),
        implicit_state: crate::ImplicitMachineState::None,
        implicit_unit_uses: Vec::new(),
        implicit_unit_defs: Vec::new(),
        implicit_unit_clobbers: Vec::new(),
        memory,
        stack,
        trap,
        control,
    }
}

const EMPTY_LIST_PREFIX: [u8; 41] = [0; 41];

fn encoded_identity(effects: &MachineEncodedEffects) -> Vec<u8> {
    let mut bytes = Vec::new();
    encode_machine_encoded_effects_identity(&mut bytes, effects);
    bytes
}

#[test]
fn encoded_effect_lists_are_length_prefixed_in_pinned_order() {
    let mut effects = pinned_effects(
        MachineEncodedMemoryEffect::NoneV1,
        MachineEncodedStackEffect::UnchangedV1,
        MachineEncodedTrapBehavior::NeverV1,
        MachineEncodedControlEffect::FallThroughV1,
    );
    effects.external_operand_reads = vec![0x0201];
    effects.external_operand_writes = vec![0x0403, 0x0605];
    effects.implicit_unit_uses = vec![RegisterUnitId(0x0807)];
    effects.implicit_unit_defs = vec![RegisterUnitId(0x0a09)];
    effects.implicit_unit_clobbers = vec![RegisterUnitId(0x0c0b)];
    effects.implicit_state = crate::ImplicitMachineState::SegmentWrite;
    assert_eq!(
        encoded_identity(&effects),
        vec![
            1, 0, 0, 0, 0, 0, 0, 0, 0x01, 0x02, 2, 0, 0, 0, 0, 0, 0, 0, 0x03, 0x04, 0x05, 0x06, 1,
            0, 0, 0, 0, 0, 0, 0, 0x07, 0x08, 1, 0, 0, 0, 0, 0, 0, 0, 0x09, 0x0a, 1, 0, 0, 0, 0, 0,
            0, 0, 0x0b, 0x0c, 4, 0, 0, 0, 0,
        ],
    );
}

fn assert_encoded_tail(effects: MachineEncodedEffects, tail: &[u8], label: impl std::fmt::Debug) {
    let mut wanted = EMPTY_LIST_PREFIX.to_vec();
    wanted.extend_from_slice(tail);
    assert_eq!(encoded_identity(&effects), wanted, "{label:?}");
}

#[test]
fn encoded_memory_effect_identity_bytes_are_pinned() {
    use MachineEncodedMemoryEffect as Mem;
    let cases: [(Mem, &[u8]); 12] = [
        (Mem::NoneV1, &[0]),
        (Mem::CatalogFenceV1, &[28]),
        (
            Mem::ReadTableFieldV1 {
                pointer_operand: 0x0102,
                byte_offset: 0x03040506,
            },
            &[19, 2, 1, 6, 5, 4, 3],
        ),
        (
            Mem::ReadActivationStackV1 {
                stack_pointer: RegisterViewId(0x0201),
                byte_count: 0x0403,
            },
            &[1, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            Mem::WriteReturnAddressBelowStackPointerV1 {
                stack_pointer: RegisterViewId(0x0201),
                byte_count: 0x0403,
            },
            &[2, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            Mem::ReadPointerV1 {
                pointer_operand: 0x0201,
                byte_count: 0x0403,
            },
            &[3, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            Mem::WriteFrameStorageV1 {
                stack_pointer: RegisterViewId(0x0201),
                byte_count: 0x0403,
            },
            &[4, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            Mem::ReadIndexedPointerV1 {
                pointer_operand: 0x0201,
                index_operand: 0x0403,
                byte_count: 0x0605,
            },
            &[5, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
        ),
        (
            Mem::HostedWriteByteV1 {
                stack_pointer: RegisterViewId(0x0201),
            },
            &[6, 0x01, 0x02],
        ),
        (
            Mem::WritePointerV1 {
                pointer_operand: 0x0201,
            },
            &[7, 0x01, 0x02],
        ),
        (
            Mem::CopyBytesV1 {
                source_pointer_operand: 0x0201,
                destination_pointer_operand: 0x0403,
                count_operand: 0x0605,
            },
            &[9, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
        ),
        (
            Mem::ReadFrameStorageV1 {
                stack_pointer: RegisterViewId(0x0201),
                byte_count: 0x0403,
            },
            &[10, 0x01, 0x02, 0x03, 0x04],
        ),
    ];
    for (memory, expected) in cases {
        let mut tail = expected.to_vec();
        tail.extend_from_slice(&[0, 0, 0]);
        assert_encoded_tail(
            pinned_effects(
                memory,
                MachineEncodedStackEffect::UnchangedV1,
                MachineEncodedTrapBehavior::NeverV1,
                MachineEncodedControlEffect::FallThroughV1,
            ),
            &tail,
            memory,
        );
    }
}

#[test]
fn encoded_stack_effect_identity_bytes_are_pinned() {
    use MachineEncodedStackEffect as Stack;
    let cases: [(Stack, &[u8]); 3] = [
        (Stack::UnchangedV1, &[0]),
        (
            Stack::PopBytesV1 {
                stack_pointer: RegisterViewId(0x0201),
                byte_count: 0x0403,
            },
            &[1, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            Stack::CallReturnAddressLifecycleV1 {
                stack_pointer: RegisterViewId(0x0201),
                return_address_byte_count: 0x0403,
            },
            &[2, 0x01, 0x02, 0x03, 0x04],
        ),
    ];
    for (stack, expected) in cases {
        let mut tail = vec![0];
        tail.extend_from_slice(expected);
        tail.extend_from_slice(&[0, 0]);
        assert_encoded_tail(
            pinned_effects(
                MachineEncodedMemoryEffect::NoneV1,
                stack,
                MachineEncodedTrapBehavior::NeverV1,
                MachineEncodedControlEffect::FallThroughV1,
            ),
            &tail,
            stack,
        );
    }
}

#[test]
fn encoded_trap_behavior_identity_bytes_are_pinned() {
    use MachineEncodedTrapBehavior as Trap;
    let cases: [(Trap, u8); 6] = [
        (Trap::NeverV1, 0),
        (Trap::MayArchitecturalFaultV1, 1),
        (Trap::HostedWriteFailureV1, 2),
        (Trap::HostedExitReturnedV1, 3),
        (Trap::ExplicitCrashV1, 5),
        (Trap::TrappingIntegerV1, 6),
    ];
    for (trap, expected) in cases {
        assert_encoded_tail(
            pinned_effects(
                MachineEncodedMemoryEffect::NoneV1,
                MachineEncodedStackEffect::UnchangedV1,
                trap,
                MachineEncodedControlEffect::FallThroughV1,
            ),
            &[0, 0, expected, 0],
            trap,
        );
    }
}

#[test]
fn encoded_control_effect_identity_bytes_are_pinned() {
    use MachineEncodedControlEffect as Ctrl;
    let cases: [(Ctrl, &[u8]); 14] = [
        (Ctrl::FallThroughV1, &[0]),
        (Ctrl::ConditionalRelativeBranchV1, &[1]),
        (Ctrl::ReturnFromActivationStackV1, &[2]),
        (
            Ctrl::ReturnIndirectRegisterV1 {
                target: RegisterViewId(0x0201),
            },
            &[3, 0x01, 0x02],
        ),
        (Ctrl::DirectRelativeCallV1, &[4]),
        (Ctrl::UnconditionalRelativeBranchV1, &[5]),
        (Ctrl::HostedWriteReturnOrTrapV1, &[6]),
        (Ctrl::HostedExitOrTrapV1, &[7]),
        (Ctrl::CrashV1, &[9]),
        (Ctrl::FallThroughOrTrapV1, &[10]),
        (Ctrl::FallThroughOrStopV1, &[15]),
        (Ctrl::PrivilegedStopV1, &[16]),
        (Ctrl::SupervisorCallV1, &[11]),
        (Ctrl::AtomicRetryUntilCommitV1, &[12]),
    ];
    for (control, expected) in cases {
        let mut tail = vec![0, 0, 0];
        tail.extend_from_slice(expected);
        assert_encoded_tail(
            pinned_effects(
                MachineEncodedMemoryEffect::NoneV1,
                MachineEncodedStackEffect::UnchangedV1,
                MachineEncodedTrapBehavior::NeverV1,
                control,
            ),
            &tail,
            control,
        );
    }
}

fn pinned_neutral_effects_tail() -> Vec<u8> {
    let mut tail = EMPTY_LIST_PREFIX.to_vec();
    tail.extend_from_slice(&[0, 0, 0, 0]);
    tail
}

fn pinned_alternative(
    applicability: MachineAlternativeApplicability,
    size: MachineSizeKnowledge,
) -> MachineAlternative {
    MachineAlternative {
        key: MachineAlternativeKey {
            family: MachineAlternativeFamily::CompareI64Zero,
            variant: 0x0403_0201,
        },
        applicability,
        size,
        latency: MachineLatencyKnowledge::StableBaselineUnavailable,
        encoded: pinned_effects(
            MachineEncodedMemoryEffect::NoneV1,
            MachineEncodedStackEffect::UnchangedV1,
            MachineEncodedTrapBehavior::NeverV1,
            MachineEncodedControlEffect::FallThroughV1,
        ),
    }
}

#[test]
fn machine_alternative_identity_bytes_are_pinned_for_every_variant() {
    let applicabilities: [(MachineAlternativeApplicability, &[u8]); 6] = [
        (MachineAlternativeApplicability::Always, &[0]),
        (
            MachineAlternativeApplicability::ResultAliasesOperand {
                result: 0x0201,
                operand: 0x0403,
            },
            &[1, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
                result: 0x0201,
                aliased_operand: 0x0403,
                distinct_operand: 0x0605,
            },
            &[2, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
        ),
        (
            MachineAlternativeApplicability::ResultAliasesOperands {
                result: 0x0201,
                left: 0x0403,
                right: 0x0605,
            },
            &[3, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
        ),
        (
            MachineAlternativeApplicability::ResultDistinctFromOperands {
                result: 0x0201,
                left: 0x0403,
                right: 0x0605,
            },
            &[4, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
        ),
        (
            MachineAlternativeApplicability::AtLeastOneOperandDoesNotAliasView {
                left: 0x0201,
                right: 0x0403,
                excluded_view: RegisterViewId(0x0605),
            },
            &[5, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
        ),
    ];
    let sizes: [(MachineSizeKnowledge, &[u8]); 3] = [
        (MachineSizeKnowledge::ExactBytes(0x0201), &[0, 0x01, 0x02]),
        (
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 0x0201,
                maximum_bytes: None,
            },
            &[1, 0x01, 0x02, 0],
        ),
        (
            MachineSizeKnowledge::EncoderResolved {
                minimum_bytes: 0x0201,
                maximum_bytes: Some(0x0403),
            },
            &[1, 0x01, 0x02, 1, 0x03, 0x04],
        ),
    ];
    for (applicability, applicability_bytes) in applicabilities {
        for (size, size_bytes) in sizes {
            let mut expected = alternative_family_tag(MachineAlternativeFamily::CompareI64Zero)
                .to_le_bytes()
                .to_vec();
            expected.extend([0x01, 0x02, 0x03, 0x04]);
            expected.extend_from_slice(applicability_bytes);
            expected.extend_from_slice(size_bytes);
            expected.push(0);
            expected.extend_from_slice(&pinned_neutral_effects_tail());
            let mut bytes = Vec::new();
            encode_machine_alternative_identity(
                &mut bytes,
                &pinned_alternative(applicability, size),
            );
            assert_eq!(bytes, expected, "{applicability:?} {size:?}");
        }
    }
}

#[test]
fn float_forms_share_one_tag_and_pin_their_payload_ordinals() {
    use crate::{IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, IeeeFloatFormat};
    let pinned = [
        (
            IeeeFloatArithmeticOperation::Add,
            IeeeFloatFormat::Binary32,
            0,
        ),
        (
            IeeeFloatArithmeticOperation::Add,
            IeeeFloatFormat::Binary64,
            1,
        ),
        (
            IeeeFloatArithmeticOperation::Subtract,
            IeeeFloatFormat::Binary64,
            3,
        ),
        (
            IeeeFloatArithmeticOperation::Divide,
            IeeeFloatFormat::Binary64,
            7,
        ),
        (
            IeeeFloatArithmeticOperation::Minimum,
            IeeeFloatFormat::Binary32,
            8,
        ),
        (
            IeeeFloatArithmeticOperation::SquareRoot,
            IeeeFloatFormat::Binary64,
            15,
        ),
    ];
    for (operation, format, payload) in pinned {
        let form = IeeeFloatArithmeticForm { operation, format };
        let family = MachineAlternativeFamily::NearestIeeeFloatArithmetic(form);
        let semantic = MachineSemanticKind::NearestIeeeFloatArithmetic(form);
        assert_eq!(alternative_family_tag(family), 230);
        assert_eq!(semantic_kind_tag(semantic), 230);
        assert_eq!(super::alternative_family_payload(family), Some(payload));
        assert_eq!(super::semantic_kind_payload(semantic), Some(payload));
    }
    let dense_atomic = crate::AtomicForm::ALL
        .iter()
        .filter(|form| {
            form.width != crate::AtomicWidth::Bits128
                && !matches!(form.operation, crate::AtomicOperation::CompareExchangeOnce)
        })
        .map(|form| form.machine_tag())
        .max()
        .unwrap();
    assert_eq!(dense_atomic, 229);
    assert_eq!(IeeeFloatArithmeticForm::FAMILY_TAG, 230);
    assert!(IeeeFloatArithmeticForm::FAMILY_TAG > dense_atomic);
    assert_eq!(crate::AtomicForm::ONCE_FAMILY_TAG, 240);
    for semantic in MachineSemanticKind::ALL {
        let float = matches!(semantic, MachineSemanticKind::NearestIeeeFloatArithmetic(_));
        let policy = matches!(semantic, MachineSemanticKind::FloatResultPolicy(_));
        let once = matches!(
            semantic,
            MachineSemanticKind::AtomicAccess(form)
                if matches!(form.operation, crate::AtomicOperation::CompareExchangeOnce)
        );
        assert_eq!(
            super::semantic_kind_payload(semantic).is_some(),
            float
                || policy
                || once
                || matches!(semantic, MachineSemanticKind::AccessorScalarAccess(_))
        );
        assert_eq!(semantic_kind_tag(semantic) == 230, float, "{semantic:?}");
    }
    let form = IeeeFloatArithmeticForm::ALL[9];
    let mut bytes = Vec::new();
    crate::encode_machine_alternative_key_identity(
        &mut bytes,
        crate::MachineAlternativeKey {
            family: MachineAlternativeFamily::NearestIeeeFloatArithmetic(form),
            variant: 0,
        },
    );
    assert_eq!(bytes[..3], [230, 0, 9]);
}

#[test]
fn float_result_policy_identities_and_constraint_selection_are_exact() {
    use crate::{FloatResultPolicyForm, FloatResultPolicyKind};
    let mut selected_keys = keys();
    let mut identities = Vec::new();
    for form in FloatResultPolicyForm::ALL {
        let semantic = MachineSemanticKind::FloatResultPolicy(form);
        let family = MachineAlternativeFamily::from(semantic);
        assert_eq!(semantic_kind_tag(semantic), 231);
        assert_eq!(alternative_family_tag(family), 231);
        assert_eq!(super::semantic_kind_payload(semantic), Some(form.ordinal()));
        eq!(super::alternative_family_payload(family) => Some(form.ordinal()));
        let mut bytes = Vec::new();
        encode_machine_alternative_key_identity(
            &mut bytes,
            MachineAlternativeKey { family, variant: 0 },
        );
        assert_eq!(&bytes[..3], &[231, 0, form.ordinal()]);
        identities.push(bytes);
        let expected = match form.policy {
            FloatResultPolicyKind::Trapping => selected_keys.float_result_trapping,
            FloatResultPolicyKind::Saturating => selected_keys.float_result_saturating,
        };
        assert_eq!(selected_keys.for_semantic(semantic), expected);
    }
    identities.sort();
    identities.dedup();
    assert_eq!(identities.len(), FloatResultPolicyForm::COUNT);
    let extended_inventory = selected_keys.in_identity_order();
    selected_keys.float_result_trapping = None;
    selected_keys.float_result_saturating = None;
    eq!(&extended_inventory[..extended_inventory.len() - 2] => selected_keys.in_identity_order());
    for form in FloatResultPolicyForm::ALL {
        eq!(selected_keys.for_semantic(MachineSemanticKind::FloatResultPolicy(form)) => None);
    }
    assert!(MachineSemanticKind::ALL.is_sorted());
    let mut trapping_only = catalog();
    trapping_only.selected_keys.float_result_saturating = None;
    let mut saturating_only = trapping_only.clone();
    saturating_only.selected_keys.float_result_saturating =
        saturating_only.selected_keys.float_result_trapping.take();
    assert_eq!(
        trapping_only.selected_keys.in_identity_order(),
        saturating_only.selected_keys.in_identity_order()
    );
    assert_ne!(
        machine_effect_catalog_identity(&trapping_only),
        machine_effect_catalog_identity(&saturating_only)
    );
}

#[test]
fn atomic_fence_identity_tags_do_not_alias_other_instruction_families() {
    for semantic in MachineSemanticKind::ALL {
        if semantic == MachineSemanticKind::AtomicFence {
            continue;
        }
        assert_ne!(
            semantic_kind_tag(MachineSemanticKind::AtomicFence),
            semantic_kind_tag(semantic),
            "{semantic:?}"
        );
        assert_ne!(
            alternative_family_tag(MachineAlternativeFamily::AtomicFence),
            alternative_family_tag(semantic.into()),
            "{semantic:?}"
        );
    }
}
