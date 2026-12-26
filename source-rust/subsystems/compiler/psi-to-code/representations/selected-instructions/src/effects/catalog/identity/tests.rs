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
    {
        let rows = TargetRegisterEnvironmentConstraintKeys {
            port_write: Some(instruction(803)),
            system_register_read: Some(instruction(804)),
            system_register_write: Some(instruction(805)),
            control_register_read: Some(instruction(812)),
            control_register_write: Some(instruction(813)),
            port_register_read: Some(instruction(806)),
            port_register_write: Some(instruction(807)),
            model_specific_read: Some(instruction(808)),
            model_specific_write: Some(instruction(809)),
            processor_halt: Some(instruction(810)),
            swap_gs_base: Some(instruction(920)),
            cpu_feature_probe: Some(instruction(2100)),
            time_stamp_counter_read: Some(instruction(1164)),
            software_interrupt: Some(instruction(923)),
            interrupt_control: Some(instruction(811)),
            global_descriptor_table: Some(instruction(906)),
            fx_state_save: Some(instruction(915)),
            fx_state_restore: Some(instruction(916)),
            privilege_interrupt_return: Some(instruction(917)),
            privilege_interrupt_return_full_context: Some(instruction(921)),
            privilege_system_return: Some(instruction(918)),
            privilege_system_return_full_context: Some(instruction(922)),
            task_register_activate: Some(instruction(907)),
            task_register_read: Some(instruction(908)),
            installed_interrupt_cpu_check: Some(instruction(912)),
            installed_interrupt_task_commit: Some(instruction(913)),
            installed_interrupt_table_publication: Some(instruction(914)),
            code_segment_reload: Some(instruction(909)),
            data_segment_reload: Some(instruction(910)),
            segment_selector_read: Some(instruction(911)),
            memory_fence: Some(instruction(812)),
            cpu_pause: Some(instruction(1905)),
            prefetch_read: Some(instruction(1906)),
            atomic_fence: Some(instruction(800)),
            access_read: Some(instruction(806)),
            access_write: Some(instruction(807)),
            atomic_load: Some(instruction(54)),
            atomic_store: Some(instruction(55)),
            atomic_update: Some(instruction(56)),
            atomic_compare_exchange: Some(instruction(57)),
            atomic_compare_exchange_once: Some(instruction(59)),
            atomic_compare_exchange_wide: Some(instruction(1917)),
            atomic_bitwise_update: Some(instruction(58)),
            crash: instruction(780),
            privileged_crash: Some(instruction(915)),
            packed_add_i16x8: Some(instruction(920)),
            packed_sub_i16x8: Some(instruction(921)),
            packed_shuffle_i16x8: Some(instruction(922)),
            packed_shuffle_general_i16x8: Some(instruction(923)),
            packed_shift_right_i16x8: Some(instruction(924)),
            packed_widen_u8x8_to_i16x8: Some(instruction(925)),
            packed_narrow_i16x8_to_u8x8_saturating: Some(instruction(926)),
            packed_load_i16x4_zero_extend: Some(instruction(927)),
            packed_widen_u8x4_to_i16x8: Some(instruction(928)),
            packed_narrow_i16x8_to_u8x4_saturating: Some(instruction(929)),
            packed_load_128: Some(instruction(930)),
            packed_store_128: Some(instruction(931)),
            packed_load_64_zero_extend: Some(instruction(932)),
            packed_store_64: Some(instruction(933)),
            packed_load_32_zero_extend: Some(instruction(934)),
            packed_store_32: Some(instruction(935)),
            packed_materialize_zero: Some(instruction(936)),
            packed_from_gpr64_zero_extend: Some(instruction(937)),
            packed_broadcast_gpr: Some(instruction(1237)),
            packed_to_gpr64: Some(instruction(1057)),
            packed_high_to_gpr64: Some(instruction(1120)),
            packed_movemask_u8x16_reg: Some(instruction(1255)),
            packed_movemask_u8x32_reg: Some(instruction(2619)),
            count_ones_u64: Some(instruction(2620)),
            count_ones_u32: Some(instruction(2621)),
            packed_movemask_u32x4_reg: Some(instruction(1258)),
            packed_movemask_u64x2_reg: Some(instruction(1259)),
            float64_to_vector128: Some(instruction(1058)),
            vector128_to_float64: Some(instruction(1059)),
            materialize_scalar_float_immediate: Some(instruction(1060)),
            scalar_float_compare_flags: Some(instruction(1061)),
            select_i64: Some(instruction(1218)),
            conditional_compare_i64: Some(instruction(1256)),
            conditional_compare_i64_immediate: Some(instruction(1257)),
            branch_if_zero: Some(instruction(1219)),
            load8_frame: Some(instruction(1220)),
            load16_frame: Some(instruction(1221)),
            load32_frame: Some(instruction(1222)),
            load64_frame: Some(instruction(1223)),
            store8_frame: Some(instruction(1224)),
            store16_frame: Some(instruction(1225)),
            store32_frame: Some(instruction(1226)),
            packed_load_256_frame: Some(instruction(2614)),
            packed_load_512_frame: Some(instruction(2616)),
            packed_load_128_frame: Some(instruction(1227)),
            packed_store_256_frame: Some(instruction(2615)),
            packed_store_512_frame: Some(instruction(2617)),
            packed_store_128_frame: Some(instruction(1228)),
            packed_load_128_frame_pair: Some(instruction(1263)),
            packed_store_128_frame_pair: Some(instruction(1264)),
            packed_dot_add_u8x16_to_u32x4: Some(instruction(1265)),
            packed_dot_add_u8x16_to_u32x4_reg: Some(instruction(1266)),
            packed_usdot_add_u8_i8x16_to_i32x4: Some(instruction(1265)),
            packed_usdot_add_u8_i8x16_to_i32x4_reg: Some(instruction(1266)),
            load_float64_frame: Some(instruction(1259)),
            store_float64_frame: Some(instruction(1260)),
            packed_load32_indexed: Some(instruction(1235)),
            packed_load64_zero_extend_indexed: Some(instruction(1235)),
            packed_store32_indexed: Some(instruction(1236)),
            packed_store64_indexed: Some(instruction(1236)),
            load64_pair: Some(instruction(1261)),
            store64_pair: Some(instruction(1262)),
            packed_load128_pair: Some(instruction(1263)),
            packed_store128_pair: Some(instruction(1264)),
            packed_store_128_streaming: Some(instruction(2042)),
            multiply_i64_immediate: Some(instruction(848)),
            multiply_add_i64: Some(instruction(1229)),
            packed_from_gpr64_pair: Some(instruction(938)),
            packed_add_i16x8_reg: Some(instruction(939)),
            packed_sub_i16x8_reg: Some(instruction(940)),
            packed_shift_right_i16x8_reg: Some(instruction(941)),
            packed_shuffle_i16x8_reg: Some(instruction(942)),
            packed_widen_u8x8_to_i16x8_reg: Some(instruction(943)),
            packed_widen_high_u8x16_to_i16x8_reg: Some(instruction(943)),
            packed_narrow_i16x8_to_u8x8_saturating_reg: Some(instruction(944)),
            packed_add_u8x16: Some(instruction(945)),
            packed_min_i16x8: Some(instruction(946)),
            packed_cmpgt_i16x8: Some(instruction(947)),
            packed_bit_and_i16x8: Some(instruction(948)),
            packed_bit_andnot_i16x8: Some(instruction(949)),
            packed_abs_i16x8: Some(instruction(950)),
            packed_add_u8x16_reg: Some(instruction(951)),
            packed_min_i16x8_reg: Some(instruction(952)),
            packed_cmpgt_i16x8_reg: Some(instruction(953)),
            packed_bit_and_i16x8_reg: Some(instruction(954)),
            packed_bit_andnot_i16x8_reg: Some(instruction(955)),
            packed_abs_i16x8_reg: Some(instruction(956)),
            packed_add_u32x4: Some(instruction(957)),
            packed_udot_u8x16_to_u32x4: Some(instruction(958)),
            packed_bit_xor_u64x2: Some(instruction(959)),
            packed_clmul_step_u64x2: Some(instruction(960)),
            packed_aes_encrypt_round: Some(instruction(1500)),
            packed_aes_encrypt_last_round: Some(instruction(1501)),
            packed_aes_decrypt_round: Some(instruction(1502)),
            packed_aes_decrypt_last_round: Some(instruction(1503)),
            packed_sha256_message1: Some(instruction(1504)),
            packed_sha256_message2: Some(instruction(1505)),
            packed_sha256_rounds2: Some(instruction(1506)),
            packed_add_f32x4: Some(instruction(966)),
            packed_add_f32x16: Some(instruction(2600)),
            packed_mul_f32x16: Some(instruction(2601)),
            packed_fma_f32x16: Some(instruction(2602)),
            packed_usdot_add_u8_i8x64_to_i32x16: Some(instruction(2603)),
            packed_sub_f32x4: Some(instruction(967)),
            packed_mul_f32x4: Some(instruction(968)),
            packed_fma_f32x4: Some(instruction(969)),
            packed_add_u32x4_reg: Some(instruction(961)),
            packed_udot_u8x16_to_u32x4_reg: Some(instruction(962)),
            packed_bit_xor_u64x2_reg: Some(instruction(963)),
            packed_clmul_step_u64x2_reg: Some(instruction(964)),
            packed_clmul_xor_u64x2_reg: Some(instruction(965)),
            packed_add_f32x4_reg: Some(instruction(970)),
            packed_sub_f32x4_reg: Some(instruction(971)),
            packed_mul_f32x4_reg: Some(instruction(972)),
            packed_fma_f32x4_reg: Some(instruction(973)),
            packed_mul_add_i16x8_reg: Some(instruction(1258)),
            packed_widen_mul_add_i16x4_to_i32x4_reg: Some(instruction(1258)),
            packed_widen_mul_add_high_u8x16_to_u16x8_reg: Some(instruction(1258)),
            packed_abs_diff_i16x8: Some(instruction(974)),
            packed_mul_i16x8: Some(instruction(975)),
            packed_tbl_u8x16: Some(instruction(976)),
            packed_bit_or_u8x16: Some(instruction(977)),
            packed_mul_i32x4: Some(instruction(978)),
            packed_shift_right_i32x4: Some(instruction(979)),
            packed_widen_i16x4_to_i32x4: Some(instruction(980)),
            packed_narrow_i32x4_to_i16x4_saturating: Some(instruction(981)),
            packed_abs_diff_i16x8_reg: Some(instruction(982)),
            packed_difference_reg: Some(instruction(982)),
            packed_widen_mul_i16x4_to_i32x4_reg: Some(instruction(982)),
            packed_widen_mul_high_u8x16_to_u16x8_reg: Some(instruction(982)),
            packed_bit_select_i16x8_reg: Some(instruction(983)),
            packed_mul_i16x8_reg: Some(instruction(984)),
            packed_tbl_u8x16_reg: Some(instruction(985)),
            packed_sanitize_tbl_indices_u8x16_reg: Some(instruction(1237)),
            packed_tbl_u8x16_raw_reg: Some(instruction(1238)),
            packed_bit_or_u8x16_reg: Some(instruction(986)),
            packed_mul_i32x4_reg: Some(instruction(987)),
            packed_shift_right_i32x4_reg: Some(instruction(988)),
            packed_widen_i16x4_to_i32x4_reg: Some(instruction(989)),
            packed_narrow_i32x4_to_i16x4_saturating_reg: Some(instruction(990)),
            packed_narrow_i32x4_to_i16x4_wrapping_reg: Some(instruction(990)),
            packed_sub_i32x4: Some(instruction(991)),
            packed_pack_i32x4_pair_to_i16x8_saturating: Some(instruction(992)),
            packed_deinterleave3_u8x16: Some(instruction(993)),
            packed_interleave3_u8x16: Some(instruction(994)),
            packed_concat_u8x8: Some(instruction(995)),
            packed_deinterleave4_u8x16: Some(instruction(996)),
            packed_narrow_pair_i16x8_to_u8x16_saturating: Some(instruction(998)),
            packed_interleave4_u8x16: Some(instruction(999)),
            packed_interleave4_u8x8: Some(instruction(1000)),
            packed_widen_dup_u8x4_to_i16x8: Some(instruction(1001)),
            packed_rounding_shift_right_i32x4: Some(instruction(1002)),
            packed_widen_low_i16x8_to_i32x4: Some(instruction(1003)),
            packed_widen_high_i16x8_to_i32x4: Some(instruction(1004)),
            packed_sub_i32x4_reg: Some(instruction(1005)),
            packed_pack_i32x4_pair_to_i16x8_saturating_reg: Some(instruction(1006)),
            packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg: Some(instruction(1006)),
            packed_narrow_pair_i16x8_to_u8x16_saturating_reg: Some(instruction(1007)),
            packed_widen_dup_u8x4_to_i16x8_reg: Some(instruction(1008)),
            packed_rounding_shift_right_i32x4_reg: Some(instruction(1009)),
            packed_widen_low_i16x8_to_i32x4_reg: Some(instruction(1010)),
            packed_widen_high_i16x8_to_i32x4_reg: Some(instruction(1011)),
            packed_cmpeq_u8x16: Some(instruction(1012)),
            packed_cmpgt_i8x16: Some(instruction(1013)),
            packed_bit_and_u8x16: Some(instruction(1014)),
            packed_movemask_u8x16: Some(instruction(1015)),
            packed_movemask_u32x4: Some(instruction(1260)),
            packed_movemask_u64x2: Some(instruction(1261)),
            packed_cmpeq_u8x16_reg: Some(instruction(1016)),
            packed_cmpgt_i8x16_reg: Some(instruction(1017)),
            packed_bit_and_u8x16_reg: Some(instruction(1018)),
            packed_shift_left_u32x4: Some(instruction(1019)),
            packed_shift_right_logical_u32x4: Some(instruction(1020)),
            packed_bit_and_u32x4: Some(instruction(1021)),
            packed_bit_andnot_u32x4: Some(instruction(1022)),
            packed_bit_xor_u32x4: Some(instruction(1023)),
            packed_bit_or_u32x4: Some(instruction(1024)),
            packed_shift_left_u32x4_reg: Some(instruction(1025)),
            packed_shift_right_logical_u32x4_reg: Some(instruction(1026)),
            packed_bit_and_u32x4_reg: Some(instruction(1027)),
            packed_bit_andnot_u32x4_reg: Some(instruction(1028)),
            packed_bit_xor_u32x4_reg: Some(instruction(1029)),
            packed_bit_or_u32x4_reg: Some(instruction(1030)),
            packed_copy_128_reg: Some(instruction(1031)),
            packed_reduce_int_reg: Some(instruction(1901)),
            packed_shift_lanes_i16x8_reg: Some(instruction(1902)),
            packed_binary_128_tied_left_reg: Some(instruction(2609)),
            packed_extract_128_of_256_reg: Some(instruction(1903)),
            packed_concat_u8x8_reg: Some(instruction(1032)),
            packed_shuffle_general_i16x8_reg: Some(instruction(1033)),
            packed_deinterleave3_u8x16_mem_to_regs: Some(instruction(1034)),
            packed_interleave3_u8x16_regs_to_mem: Some(instruction(1035)),
            packed_deinterleave4_u8x16_mem_to_regs: Some(instruction(1036)),
            packed_interleave4_u8x16_regs_to_mem: Some(instruction(1037)),
            packed_interleave4_u8x8_regs_to_mem: Some(instruction(1038)),
            scalar_float_binary_reg: Some(instruction(1042)),
            scalar_float_unary_reg: Some(instruction(1043)),
            scalar_float_compare_reg: Some(instruction(1044)),
            vzeroupper: Some(instruction(1045)),
            packed_load_512: Some(instruction(2604)),
            packed_load_256: Some(instruction(1046)),
            packed_store_512: Some(instruction(2605)),
            packed_store_256: Some(instruction(1047)),
            packed_load_256_indexed: Some(instruction(2607)),
            packed_store_256_indexed: Some(instruction(2608)),
            packed_materialize_zero_256: Some(instruction(1916)),
            packed_materialize_zero_512: Some(instruction(2618)),
            packed_copy_512_reg: Some(instruction(2606)),
            packed_insert_high_256_of_512_reg: Some(instruction(2611)),
            packed_extract_256_of_512_reg: Some(instruction(2612)),
            packed_widen_u8x32_to_i16x32_reg: Some(instruction(2613)),
            packed_copy_256_reg: Some(instruction(1048)),
            packed_splat_f32x8_reg: Some(instruction(1049)),
            packed_add_f32x8_reg: Some(instruction(1050)),
            packed_sub_f32x8_reg: Some(instruction(1051)),
            packed_mul_f32x8_reg: Some(instruction(1052)),
            packed_fma_f32x8_reg: Some(instruction(1053)),
            packed_sdot_add_i8x32_to_i32x8_reg: Some(instruction(1908)),
            packed_usdot_add_u8_i8x32_to_i32x8_reg: Some(instruction(1909)),
            packed_avx_vnni_dot_add_u8_i8x32_reg: Some(instruction(1915)),
            packed_convert_f16x8_to_f32x8_reg: Some(instruction(1910)),
            packed_convert_f32x8_to_f16x8_reg: Some(instruction(1911)),
            packed_hsum_f32x8_to_f32_reg: Some(instruction(1054)),
            packed_binary_256_clobber_ymm0_3_reg: Some(instruction(1055)),
            packed_unary_256_clobber_ymm0_3_reg: Some(instruction(1056)),
            packed_insert_high_128_of_256_reg: Some(instruction(1057)),
            packed_sub_u8x16: Some(instruction(1100)),
            packed_min_u8x16: Some(instruction(1101)),
            packed_max_u8x16: Some(instruction(1102)),
            packed_cmpeq_u32x4: Some(instruction(1103)),
            packed_cmpgt_i32x4: Some(instruction(1104)),
            packed_sub_u8x16_reg: Some(instruction(1105)),
            packed_min_u8x16_reg: Some(instruction(1106)),
            packed_max_u8x16_reg: Some(instruction(1107)),
            packed_cmpeq_u32x4_reg: Some(instruction(1108)),
            packed_cmpgt_i32x4_reg: Some(instruction(1109)),
            packed_div_f32x4: Some(instruction(1110)),
            packed_add_f64x2: Some(instruction(1111)),
            packed_sub_f64x2: Some(instruction(1112)),
            packed_mul_f64x2: Some(instruction(1113)),
            packed_div_f64x2: Some(instruction(1114)),
            packed_div_f32x4_reg: Some(instruction(1115)),
            packed_add_f64x2_reg: Some(instruction(1116)),
            packed_sub_f64x2_reg: Some(instruction(1117)),
            packed_mul_f64x2_reg: Some(instruction(1118)),
            packed_div_f64x2_reg: Some(instruction(1119)),
            packed_mul_high_i16x8: Some(instruction(1120)),
            packed_mul_high_round_scale_i16x8: Some(instruction(1121)),
            packed_mul_high_i16x8_reg: Some(instruction(1122)),
            packed_mul_high_round_scale_i16x8_reg: Some(instruction(1123)),
            packed_mul_high_round_scale_i16x16_reg: Some(instruction(1904)),
            packed_add_u64x2: Some(instruction(1124)),
            packed_sub_u64x2: Some(instruction(1125)),
            packed_max_i16x8: Some(instruction(1126)),
            packed_cmpeq_i16x8: Some(instruction(1127)),
            packed_add_u64x2_reg: Some(instruction(1128)),
            packed_sub_u64x2_reg: Some(instruction(1129)),
            packed_max_i16x8_reg: Some(instruction(1130)),
            packed_cmpeq_i16x8_reg: Some(instruction(1131)),
            packed_saturating_add_u8x16: Some(instruction(1132)),
            packed_saturating_sub_u8x16: Some(instruction(1133)),
            packed_saturating_add_i8x16: Some(instruction(1134)),
            packed_saturating_sub_i8x16: Some(instruction(1135)),
            packed_saturating_add_i16x8: Some(instruction(1136)),
            packed_saturating_sub_i16x8: Some(instruction(1137)),
            packed_saturating_add_u16x8: Some(instruction(1138)),
            packed_saturating_sub_u16x8: Some(instruction(1139)),
            packed_saturating_add_u8x16_reg: Some(instruction(1140)),
            packed_saturating_sub_u8x16_reg: Some(instruction(1141)),
            packed_saturating_add_i8x16_reg: Some(instruction(1142)),
            packed_saturating_sub_i8x16_reg: Some(instruction(1143)),
            packed_saturating_add_i16x8_reg: Some(instruction(1144)),
            packed_saturating_sub_i16x8_reg: Some(instruction(1145)),
            packed_saturating_add_u16x8_reg: Some(instruction(1146)),
            packed_saturating_sub_u16x8_reg: Some(instruction(1147)),
            packed_min_i8x16: Some(instruction(1148)),
            packed_max_i8x16: Some(instruction(1149)),
            packed_min_u16x8: Some(instruction(1150)),
            packed_max_u16x8: Some(instruction(1151)),
            packed_min_i32x4: Some(instruction(1152)),
            packed_max_i32x4: Some(instruction(1153)),
            packed_min_u32x4: Some(instruction(1154)),
            packed_max_u32x4: Some(instruction(1155)),
            packed_min_i8x16_reg: Some(instruction(1156)),
            packed_max_i8x16_reg: Some(instruction(1157)),
            packed_min_u16x8_reg: Some(instruction(1158)),
            packed_max_u16x8_reg: Some(instruction(1159)),
            packed_min_i32x4_reg: Some(instruction(1160)),
            packed_max_i32x4_reg: Some(instruction(1161)),
            packed_min_u32x4_reg: Some(instruction(1162)),
            packed_max_u32x4_reg: Some(instruction(1163)),
            packed_avg_u8x16: Some(instruction(1164)),
            packed_avg_u16x8: Some(instruction(1165)),
            packed_mul_high_u16x8: Some(instruction(1166)),
            packed_mul_add_words_to_i32x4: Some(instruction(1167)),
            packed_cmpeq_u64x2: Some(instruction(1168)),
            packed_cmpgt_i64x2: Some(instruction(1169)),
            packed_avg_u8x16_reg: Some(instruction(1170)),
            packed_avg_u16x8_reg: Some(instruction(1171)),
            packed_mul_high_u16x8_reg: Some(instruction(1172)),
            packed_mul_add_words_to_i32x4_reg: Some(instruction(1173)),
            packed_cmpeq_u64x2_reg: Some(instruction(1174)),
            packed_cmpgt_i64x2_reg: Some(instruction(1175)),
            packed_sqrt_f32x4: Some(instruction(1176)),
            packed_sqrt_f64x2: Some(instruction(1177)),
            packed_sqrt_f32x4_reg: Some(instruction(1178)),
            packed_sqrt_f64x2_reg: Some(instruction(1179)),
            packed_shift_left_i16x8: Some(instruction(1180)),
            packed_shift_right_logical_i16x8: Some(instruction(1181)),
            packed_shift_left_u64x2: Some(instruction(1182)),
            packed_shift_right_logical_u64x2: Some(instruction(1183)),
            packed_shift_left_i16x8_reg: Some(instruction(1184)),
            packed_shift_right_logical_i16x8_reg: Some(instruction(1185)),
            packed_shift_left_u64x2_reg: Some(instruction(1186)),
            packed_shift_right_logical_u64x2_reg: Some(instruction(1187)),
            packed_cmpeq_f32x4: Some(instruction(1188)),
            packed_cmplt_f32x4: Some(instruction(1189)),
            packed_cmple_f32x4: Some(instruction(1190)),
            packed_cmpeq_f64x2: Some(instruction(1191)),
            packed_cmplt_f64x2: Some(instruction(1192)),
            packed_cmple_f64x2: Some(instruction(1193)),
            packed_cmpeq_f32x4_reg: Some(instruction(1194)),
            packed_cmplt_f32x4_reg: Some(instruction(1195)),
            packed_cmple_f32x4_reg: Some(instruction(1196)),
            packed_cmpeq_f64x2_reg: Some(instruction(1197)),
            packed_cmplt_f64x2_reg: Some(instruction(1198)),
            packed_cmple_f64x2_reg: Some(instruction(1199)),
            packed_fma_f64x2: Some(instruction(1200)),
            packed_table_lookup_2_u8x16: Some(instruction(1232)),
            packed_abs_i8x16: Some(instruction(1201)),
            packed_abs_i32x4: Some(instruction(1202)),
            packed_fma_f64x2_reg: Some(instruction(1203)),
            packed_table_lookup_2_u8x16_reg: Some(instruction(1233)),
            packed_abs_i8x16_reg: Some(instruction(1204)),
            packed_abs_i32x4_reg: Some(instruction(1205)),
            packed_shift_left_bytes_u8x16: Some(instruction(1206)),
            packed_shift_right_bytes_u8x16: Some(instruction(1207)),
            packed_shift_left_bytes_u8x16_reg: Some(instruction(1208)),
            packed_shift_right_bytes_u8x16_reg: Some(instruction(1209)),
            packed_convert_i32x4_to_f32x4: Some(instruction(1210)),
            packed_convert_f32x4_to_i32x4_saturating: Some(instruction(1211)),
            packed_convert_i32x4_to_f32x4_reg: Some(instruction(1212)),
            packed_convert_f16x4_f32x4_reg: Some(instruction(1212)),
            packed_convert_f32x4_to_i32x4_saturating_reg: Some(instruction(1213)),
            packed_align_right_bytes_u8x16: Some(instruction(1214)),
            packed_align_right_bytes_u8x16_reg: Some(instruction(1215)),
            packed_shuffle_u32x4: Some(instruction(1216)),
            packed_shuffle_u32x4_reg: Some(instruction(1217)),
            packed_min_f32x4: Some(instruction(1219)),
            packed_max_f32x4: Some(instruction(1220)),
            packed_min_f64x2: Some(instruction(1221)),
            packed_max_f64x2: Some(instruction(1222)),
            packed_neg_f32x4: Some(instruction(1231)),
            packed_bit_select_f32x4: Some(instruction(1232)),
            packed_min_f32x4_reg: Some(instruction(1223)),
            packed_max_f32x4_reg: Some(instruction(1224)),
            packed_min_f64x2_reg: Some(instruction(1225)),
            packed_max_f64x2_reg: Some(instruction(1226)),
            packed_neg_f32x4_reg: Some(instruction(1233)),
            packed_bit_select_f32x4_reg: Some(instruction(1234)),
            copy_bytes: Some(instruction(40)),
            vector_copy_bytes: Some(instruction(1908)),
            streaming_copy: Some(instruction(1907)),
            zero_bytes: Some(instruction(60)),
            vector_zero_bytes: Some(instruction(1909)),
            scan_byte_sequence: Some(instruction(41)),
            load_encoded_scalar: Some(instruction(61)),
            store_encoded_scalar: Some(instruction(62)),
            compare_byte_sequences: Some(instruction(42)),
            save_floating_control: Some(instruction(44)),
            restore_floating_control: Some(instruction(45)),
            call_aggregate: vec![RegisterConstraintKey {
                family: RegisterConstraintFamily::Call,
                variant: 1000,
            }],
            return_aggregate: vec![RegisterConstraintKey {
                family: RegisterConstraintFamily::Return,
                variant: 10,
            }],
            hosted_write_byte_i32: Some(instruction(24)),
            hosted_exit_process_i32: Some(instruction(32)),
            load64: Some(instruction(20)),
            load_packed: Some(instruction(36)),
            store_packed: Some(instruction(37)),
            load8: Some(instruction(34)),
            load16: Some(instruction(35)),
            load32: Some(instruction(27)),
            load8_indexed: Some(instruction(23)),
            scaled_indexed_load: Some(instruction(960)),
            store: Some(instruction(25)),
            load_indexed: Some(instruction(1227)),
            store_indexed: Some(instruction(1228)),
            compare_mem_i64: Some(instruction(1229)),
            compare_mem_i64_immediate: Some(instruction(1230)),
            add_mem_i64: Some(instruction(1231)),
            address_offset: Some(instruction(26)),
            store64: Some(instruction(21)),
            frame_address: Some(instruction(22)),
            byte_literal_image_address: Some(instruction(58)),
            call_unit: vec![RegisterConstraintKey {
                family: RegisterConstraintFamily::Call,
                variant: 2,
            }],
            call_unit_mixed: Vec::new(),
            call_scalar: vec![RegisterConstraintKey {
                family: RegisterConstraintFamily::Call,
                variant: 3,
            }],
            call_normalized_foreign: vec![RegisterConstraintKey {
                family: RegisterConstraintFamily::Call,
                variant: 3000,
            }],
            materialize_i64: instruction(0),
            materialize_boolean: instruction(0),
            copy_i64: instruction(1),
            copy_float64: Some(instruction(1092)),
            extend_integer_word: instruction(848),
            float32_to_bits: Some(instruction(28)),
            float64_to_bits: Some(instruction(29)),
            bits_to_float32: Some(instruction(30)),
            bits_to_float64: Some(instruction(31)),
            ieee_float_arithmetic: Some(instruction(785)),
            ieee_float_directed_binary: Some(instruction(792)),
            ieee_float_directed_ternary: Some(instruction(787)),
            ieee_float_directed_unary: Some(instruction(793)),
            ieee_float_unary: Some(instruction(786)),
            ieee_float_conversion_control: Some(instruction(788)),
            ieee_float_ternary: Some(instruction(787)),
            float_result_trapping: Some(instruction(789)),
            float_result_saturating: Some(instruction(790)),
            add_i64: instruction(2),
            subtract_i64: instruction(4),
            multiply_i64: instruction(44),
            saturating_subtract_unsigned: instruction(4),
            saturating_add_u64: instruction(4),
            divide_u64: instruction(4),
            remainder_u64: instruction(45),
            remainder_i64: instruction(38),
            divide_i64: instruction(46),
            shift_i64: instruction(47),
            saturating_add_clamped: instruction(40),
            saturating_subtract_clamped: instruction(41),
            saturating_divide_signed: instruction(42),
            saturating_multiply_clamped: instruction(48),
            saturating_multiply_u64: instruction(49),
            trapping_binary: instruction(50),
            trapping_fixed_pair: instruction(51),
            trapping_shift: instruction(52),
            trapping_convert: instruction(53),
            add_i64_immediate: instruction(3),
            subtract_i64_immediate: instruction(8),
            compare_i64_zero: instruction(5),
            compare_i64: instruction(15),
            compare_i64_immediate: instruction(17),
            conditional_branch: instruction(6),
            jump: instruction(16),
            return_float: Vec::new(),
            return_i64: RegisterConstraintKey {
                family: RegisterConstraintFamily::Return,
                variant: 0,
            },
            return_unit: RegisterConstraintKey {
                family: RegisterConstraintFamily::Return,
                variant: 1,
            },
        };
        let mut completed = SelectedConstraintKeys {
            rows,
            invoke_no_normal: Vec::new(),
        };
        completed.invoke_no_normal = completed.ordinary_call_constraints();
        completed
    }
}

fn declaration(semantic: MachineSemanticKind) -> MachineEffectDeclaration {
    let keys = keys();
    let constraint = keys
        .for_semantic(semantic)
        .or_else(|| {
            if semantic == MachineSemanticKind::InvokeNoNormal {
                return keys.invoke_no_normal.first().copied();
            }
            if semantic == MachineSemanticKind::CallAggregate {
                return keys.call_aggregate.first().copied();
            }
            if semantic == MachineSemanticKind::ReturnAggregate {
                return keys.return_aggregate.first().copied();
            }
            (matches!(
                semantic,
                MachineSemanticKind::CallScalar
                    | MachineSemanticKind::CallUnit
                    | MachineSemanticKind::TailCall
            ))
            .then_some(keys.call_scalar[0])
            .or_else(|| {
                (semantic == MachineSemanticKind::NormalizedForeignCall)
                    .then(|| keys.call_normalized_foreign[0])
            })
        })
        .expect("test catalog declares every semantic constraint");
    MachineEffectDeclaration {
        semantic,
        constraint,
        memory: if semantic == MachineSemanticKind::CopyBytes {
            MachineMemoryEffect::CopyBytesV1
        } else if semantic == MachineSemanticKind::ZeroBytes {
            MachineMemoryEffect::ZeroBytesV1
        } else if semantic == MachineSemanticKind::HostedWriteByteI32 {
            MachineMemoryEffect::HostedWriteByteV1
        } else {
            MachineMemoryEffect::NoneV1
        },
        trap: if matches!(
            semantic,
            MachineSemanticKind::CopyBytes | MachineSemanticKind::ZeroBytes
        ) {
            MachineTrapBehavior::MayArchitecturalFaultV1
        } else if semantic == MachineSemanticKind::HostedExitProcessI32 {
            MachineTrapBehavior::HostedExitReturnedV1
        } else if semantic == MachineSemanticKind::HostedWriteByteI32 {
            MachineTrapBehavior::HostedWriteFailureV1
        } else {
            MachineTrapBehavior::NeverV1
        },
        barrier: if matches!(
            semantic,
            MachineSemanticKind::HostedWriteByteI32 | MachineSemanticKind::HostedExitProcessI32
        ) {
            MachineBarrier::ExternalEffect
        } else if matches!(
            semantic,
            MachineSemanticKind::ConditionalBranchNonZero
                | MachineSemanticKind::ConditionalBranchZero
                | MachineSemanticKind::BranchIfNonZeroI64
                | MachineSemanticKind::BranchIfZeroI64
                | MachineSemanticKind::ConditionalBranchU64LessThan
                | MachineSemanticKind::ConditionalBranchI64LessThan
                | MachineSemanticKind::ConditionalBranchU64GreaterOrEqual
                | MachineSemanticKind::ConditionalBranchI64GreaterOrEqual
                | MachineSemanticKind::ConditionalBranchU64LessOrEqual
                | MachineSemanticKind::ConditionalBranchU64GreaterThan
                | MachineSemanticKind::ReturnScalar
                | MachineSemanticKind::ReturnUnit
                | MachineSemanticKind::ReturnAggregate
        ) {
            MachineBarrier::ControlFlow
        } else if matches!(
            semantic,
            MachineSemanticKind::CallScalar
                | MachineSemanticKind::CallUnit
                | MachineSemanticKind::TailCall
                | MachineSemanticKind::CallAggregate
                | MachineSemanticKind::NormalizedForeignCall
        ) {
            MachineBarrier::Call
        } else {
            MachineBarrier::None
        },
        call: if semantic == MachineSemanticKind::NormalizedForeignCall {
            MachineCallEffect::ExternalNormalReturnV1 {
                pre_call_stack_alignment: 16,
            }
        } else if matches!(
            semantic,
            MachineSemanticKind::CallScalar
                | MachineSemanticKind::CallUnit
                | MachineSemanticKind::TailCall
                | MachineSemanticKind::CallAggregate
        ) {
            MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment: 16,
            }
        } else {
            MachineCallEffect::NoneV1
        },
        cleanup: MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from([std::sync::Arc::new(MachineAlternative {
            key: MachineAlternativeKey {
                family: semantic.into(),
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(if semantic == MachineSemanticKind::CopyBytes {
                36
            } else {
                4
            }),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: if semantic == MachineSemanticKind::CopyBytes {
                let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1, 2], vec![3, 4]);
                encoded.memory = MachineEncodedMemoryEffect::CopyBytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                    count_operand: 2,
                };
                encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
                encoded.implicit_unit_clobbers = vec![register_model::RegisterUnitId(0)];
                encoded
            } else if semantic == MachineSemanticKind::ZeroBytes {
                let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
                encoded.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
                    destination_pointer_operand: 0,
                    count_operand: 1,
                };
                encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
                encoded.implicit_unit_clobbers = vec![register_model::RegisterUnitId(0)];
                encoded
            } else if semantic == MachineSemanticKind::HostedExitProcessI32 {
                let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![]);
                encoded.trap = MachineEncodedTrapBehavior::HostedExitReturnedV1;
                encoded.control = MachineEncodedControlEffect::HostedExitOrTrapV1;
                encoded
            } else if semantic == MachineSemanticKind::HostedWriteByteI32 {
                let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![]);
                encoded.memory = MachineEncodedMemoryEffect::HostedWriteByteV1 {
                    stack_pointer: register_model::RegisterViewId(7),
                };
                encoded.trap = MachineEncodedTrapBehavior::HostedWriteFailureV1;
                encoded.control = MachineEncodedControlEffect::HostedWriteReturnOrTrapV1;
                encoded
            } else {
                MachineEncodedEffects::fallthrough_v1(vec![], vec![])
            },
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

macro_rules! row {
    ($a:expr => $b:expr) => {
        ($a, $b)
    };
}

const PINNED_ALTERNATIVE_FAMILY_TAGS: [(MachineAlternativeFamily, u16); 720] = [
    (MachineAlternativeFamily::InterruptControl, 256),
    (MachineAlternativeFamily::MemoryFence, 257),
    (MachineAlternativeFamily::CpuPause, 1902),
    (MachineAlternativeFamily::PrefetchRead, 1903),
    (MachineAlternativeFamily::InvokeNoNormal, 258),
    (MachineAlternativeFamily::GlobalDescriptorTableLoad, 259),
    (MachineAlternativeFamily::GlobalDescriptorTableStore, 260),
    (MachineAlternativeFamily::FxStateSave, 419),
    (MachineAlternativeFamily::FxStateRestore, 420),
    (MachineAlternativeFamily::PrivilegeInterruptReturn, 421),
    (MachineAlternativeFamily::PrivilegeSystemReturn, 422),
    (MachineAlternativeFamily::SwapGsBase, 423),
    (MachineAlternativeFamily::SoftwareInterrupt, 426),
    (MachineAlternativeFamily::CpuFeatureProbe, 1948),
    (MachineAlternativeFamily::TimeStampCounterRead, 507),
    (
        MachineAlternativeFamily::PrivilegeInterruptReturnFullContext,
        424,
    ),
    (
        MachineAlternativeFamily::PrivilegeSystemReturnFullContext,
        425,
    ),
    (MachineAlternativeFamily::TaskRegisterActivate, 261),
    (MachineAlternativeFamily::TaskRegisterRead, 262),
    (MachineAlternativeFamily::CodeSegmentReload, 263),
    (MachineAlternativeFamily::DataSegmentReload, 264),
    (MachineAlternativeFamily::SegmentSelectorRead, 265),
    (MachineAlternativeFamily::PortWrite, 239),
    (MachineAlternativeFamily::SystemRegisterRead, 247),
    (MachineAlternativeFamily::SystemRegisterWrite, 248),
    (MachineAlternativeFamily::PortRegisterRead, 249),
    (MachineAlternativeFamily::PortRegisterWrite, 250),
    (MachineAlternativeFamily::ModelSpecificRead, 251),
    (MachineAlternativeFamily::ModelSpecificWrite, 252),
    (MachineAlternativeFamily::ProcessorHalt, 253),
    (MachineAlternativeFamily::ControlRegisterRead, 254),
    (MachineAlternativeFamily::ControlRegisterWrite, 255),
    (MachineAlternativeFamily::AtomicFence, 238),
    (MachineAlternativeFamily::Crash, 111),
    (MachineAlternativeFamily::InstalledInterruptCpuCheck, 266),
    (MachineAlternativeFamily::InstalledInterruptTaskCommit, 267),
    (
        MachineAlternativeFamily::InstalledInterruptTablePublication,
        268,
    ),
    (MachineAlternativeFamily::PrivilegedCrash, 269),
    (MachineAlternativeFamily::PackedAddI16x8, 273),
    (MachineAlternativeFamily::PackedSubI16x8, 274),
    (MachineAlternativeFamily::PackedShuffleI16x8, 275),
    (MachineAlternativeFamily::PackedShuffleGeneralI16x8, 276),
    (
        MachineAlternativeFamily::PackedShiftRightArithmeticI16x8,
        277,
    ),
    (MachineAlternativeFamily::PackedWidenU8x8ToI16x8, 278),
    (
        MachineAlternativeFamily::PackedNarrowI16x8ToU8x8Saturating,
        279,
    ),
    (MachineAlternativeFamily::PackedLoadI16x4ZeroExtend, 280),
    (MachineAlternativeFamily::PackedWidenU8x4ToI16x8, 281),
    (
        MachineAlternativeFamily::PackedNarrowI16x8ToU8x4Saturating,
        282,
    ),
    (MachineAlternativeFamily::PackedLoad128, 283),
    (MachineAlternativeFamily::PackedStore128, 284),
    (MachineAlternativeFamily::PackedLoad64ZeroExtend, 285),
    (MachineAlternativeFamily::PackedStore64, 286),
    (MachineAlternativeFamily::PackedLoad32ZeroExtend, 287),
    (MachineAlternativeFamily::PackedStore32, 288),
    (MachineAlternativeFamily::PackedMaterializeZero, 289),
    (MachineAlternativeFamily::PackedFromGpr64ZeroExtend, 290),
    (MachineAlternativeFamily::PackedBroadcastGpr, 605),
    (MachineAlternativeFamily::PackedFromGpr64Pair, 291),
    (MachineAlternativeFamily::PackedAddI16x8Reg, 292),
    (MachineAlternativeFamily::PackedSubI16x8Reg, 293),
    (
        MachineAlternativeFamily::PackedShiftRightArithmeticI16x8Reg,
        294,
    ),
    (MachineAlternativeFamily::PackedShuffleI16x8Reg, 295),
    (MachineAlternativeFamily::PackedWidenU8x8ToI16x8Reg, 296),
    (
        MachineAlternativeFamily::PackedNarrowI16x8ToU8x8SaturatingReg,
        297,
    ),
    (MachineAlternativeFamily::PackedAddU8x16, 298),
    (MachineAlternativeFamily::PackedMinI16x8, 299),
    (MachineAlternativeFamily::PackedCmpGtI16x8, 300),
    (MachineAlternativeFamily::PackedBitAndI16x8, 301),
    (MachineAlternativeFamily::PackedBitAndNotI16x8, 302),
    (MachineAlternativeFamily::PackedAbsI16x8, 303),
    (MachineAlternativeFamily::PackedAddU8x16Reg, 304),
    (MachineAlternativeFamily::PackedMinI16x8Reg, 305),
    (MachineAlternativeFamily::PackedCmpGtI16x8Reg, 306),
    (MachineAlternativeFamily::PackedBitAndI16x8Reg, 307),
    (MachineAlternativeFamily::PackedBitAndNotI16x8Reg, 308),
    (MachineAlternativeFamily::PackedAbsI16x8Reg, 309),
    (MachineAlternativeFamily::PackedAddU32x4, 311),
    (MachineAlternativeFamily::PackedUdotU8x16ToU32x4, 312),
    (MachineAlternativeFamily::PackedBitXorU64x2, 313),
    (MachineAlternativeFamily::PackedClmulStepU64x2, 314),
    (MachineAlternativeFamily::PackedAesEncryptRound, 1931),
    (MachineAlternativeFamily::PackedAesEncryptLastRound, 1932),
    (MachineAlternativeFamily::PackedAesDecryptRound, 1933),
    (MachineAlternativeFamily::PackedAesDecryptLastRound, 1934),
    (MachineAlternativeFamily::PackedSha256Message1, 1935),
    (MachineAlternativeFamily::PackedSha256Message2, 1936),
    (MachineAlternativeFamily::PackedSha256Rounds2, 1937),
    (MachineAlternativeFamily::PackedAddU32x4Reg, 315),
    (MachineAlternativeFamily::PackedUdotU8x16ToU32x4Reg, 316),
    (MachineAlternativeFamily::PackedBitXorU64x2Reg, 317),
    (MachineAlternativeFamily::PackedClmulStepU64x2Reg, 318),
    (MachineAlternativeFamily::PackedClmulXorU64x2Reg, 319),
    (MachineAlternativeFamily::PackedAddF32x4, 320),
    (MachineAlternativeFamily::PackedIntegerBinary512, 1993),
    (MachineAlternativeFamily::PackedIntegerUnary512, 1994),
    (MachineAlternativeFamily::PackedInsertHigh256Of512Reg, 1996),
    (
        MachineAlternativeFamily::PackedVexShiftLeftUniformI16x8Reg,
        1999,
    ),
    (MachineAlternativeFamily::PackedExtract256Of512Reg, 1997),
    (MachineAlternativeFamily::PackedWidenU8x32ToI16x32Reg, 1998),
    (MachineAlternativeFamily::PackedBroadcastGpr512, 1995),
    (MachineAlternativeFamily::PackedAddF32x16, 1941),
    (MachineAlternativeFamily::PackedSubF32x4, 321),
    (MachineAlternativeFamily::PackedMulF32x4, 322),
    (MachineAlternativeFamily::PackedMulF32x16, 1942),
    (MachineAlternativeFamily::PackedFmaF32x4, 323),
    (
        MachineAlternativeFamily::PackedUsdotAddU8I8x64ToI32x16,
        1944,
    ),
    (MachineAlternativeFamily::Vpternlogd128, 2019),
    (MachineAlternativeFamily::Vpternlogd256, 2020),
    (MachineAlternativeFamily::Vpternlogd512, 2021),
    (MachineAlternativeFamily::PackedFmaF32x16, 1943),
    (MachineAlternativeFamily::PackedAddF32x4Reg, 324),
    (MachineAlternativeFamily::PackedSubF32x4Reg, 325),
    (MachineAlternativeFamily::PackedMulF32x4Reg, 326),
    (MachineAlternativeFamily::PackedFmaF32x4Reg, 327),
    (MachineAlternativeFamily::PackedAbsDiffI16x8, 328),
    (MachineAlternativeFamily::PackedMulI16x8, 329),
    (MachineAlternativeFamily::PackedTblU8x16, 330),
    (MachineAlternativeFamily::PackedBitOrU8x16, 331),
    (MachineAlternativeFamily::PackedMulI32x4, 332),
    (
        MachineAlternativeFamily::PackedShiftRightArithmeticI32x4,
        333,
    ),
    (MachineAlternativeFamily::PackedWidenI16x4ToI32x4, 334),
    (
        MachineAlternativeFamily::PackedNarrowI32x4ToI16x4Saturating,
        335,
    ),
    (MachineAlternativeFamily::PackedSubI32x4, 345),
    (
        MachineAlternativeFamily::PackedPackI32x4PairToI16x8Saturating,
        346,
    ),
    (MachineAlternativeFamily::PackedDeinterleave3U8x16, 347),
    (MachineAlternativeFamily::PackedInterleave3U8x16, 348),
    (MachineAlternativeFamily::PackedConcatU8x8, 349),
    (MachineAlternativeFamily::PackedDeinterleave4U8x16, 350),
    (MachineAlternativeFamily::PackedAbsDiffI16x8Reg, 336),
    (MachineAlternativeFamily::PackedDifferenceReg, 1955),
    (MachineAlternativeFamily::PackedBitSelectI16x8Reg, 337),
    (MachineAlternativeFamily::PackedMulI16x8Reg, 338),
    (MachineAlternativeFamily::PackedTblU8x16Reg, 339),
    (
        MachineAlternativeFamily::PackedSanitizeTblIndicesU8x16Reg,
        608,
    ),
    (MachineAlternativeFamily::PackedTblU8x16RawReg, 609),
    (MachineAlternativeFamily::PackedBitOrU8x16Reg, 340),
    (MachineAlternativeFamily::PackedMulI32x4Reg, 341),
    (
        MachineAlternativeFamily::PackedShiftRightArithmeticI32x4Reg,
        342,
    ),
    (MachineAlternativeFamily::PackedWidenI16x4ToI32x4Reg, 343),
    (
        MachineAlternativeFamily::PackedNarrowI32x4ToI16x4SaturatingReg,
        344,
    ),
    (
        MachineAlternativeFamily::PackedNarrowI32x4ToI16x4WrappingReg,
        1954,
    ),
    (MachineAlternativeFamily::PackedSubI32x4Reg, 351),
    (
        MachineAlternativeFamily::PackedPackI32x4PairToI16x8SaturatingReg,
        352,
    ),
    (
        MachineAlternativeFamily::PackedNarrowPairI16x8ToU8x16Saturating,
        353,
    ),
    (MachineAlternativeFamily::PackedInterleave4U8x16, 354),
    (MachineAlternativeFamily::PackedInterleave4U8x8, 355),
    (MachineAlternativeFamily::PackedWidenDupU8x4ToI16x8, 356),
    (
        MachineAlternativeFamily::PackedRoundingShiftRightArithmeticI32x4,
        357,
    ),
    (
        MachineAlternativeFamily::PackedNarrowPairI16x8ToU8x16SaturatingReg,
        358,
    ),
    (MachineAlternativeFamily::PackedWidenDupU8x4ToI16x8Reg, 359),
    (
        MachineAlternativeFamily::PackedRoundingShiftRightArithmeticI32x4Reg,
        360,
    ),
    (MachineAlternativeFamily::PackedWidenLowI16x8ToI32x4, 361),
    (MachineAlternativeFamily::PackedWidenHighI16x8ToI32x4, 362),
    (MachineAlternativeFamily::PackedWidenLowI16x8ToI32x4Reg, 363),
    (
        MachineAlternativeFamily::PackedWidenHighI16x8ToI32x4Reg,
        364,
    ),
    (MachineAlternativeFamily::ShiftLeftI64Immediate, 367),
    (MachineAlternativeFamily::ShiftRightU64Immediate, 368),
    (MachineAlternativeFamily::ShiftRightI64Immediate, 369),
    (MachineAlternativeFamily::RotateRightI64Immediate, 588),
    (MachineAlternativeFamily::RotateRightI32Immediate, 688),
    (MachineAlternativeFamily::BitwiseAndI64Mask, 370),
    (MachineAlternativeFamily::ExtractBitsU64, 623),
    (MachineAlternativeFamily::WrappingAddI64Immediate, 610),
    (MachineAlternativeFamily::BitwiseAndI64Immediate, 611),
    (MachineAlternativeFamily::BitwiseOrI64Immediate, 622),
    (MachineAlternativeFamily::BitwiseXorI64Immediate, 612),
    (MachineAlternativeFamily::PackedMulAddI32x4Reg, 371),
    (MachineAlternativeFamily::PackedMulSubI32x4Reg, 2032),
    (MachineAlternativeFamily::PackedMulAddI16x8Reg, 615),
    (MachineAlternativeFamily::PackedMulSubI16x8Reg, 616),
    (MachineAlternativeFamily::PackedWidenAddU8x8ToI16x8, 617),
    (MachineAlternativeFamily::PackedWidenAddLowU8x16ToI16x8, 618),
    (
        MachineAlternativeFamily::PackedWidenAddHighU8x16ToI16x8,
        619,
    ),
    (MachineAlternativeFamily::PackedWidenAddU8x8ToI16x8Reg, 620),
    (
        MachineAlternativeFamily::PackedWidenAddHighU8x16ToI16x8Reg,
        621,
    ),
    (MachineAlternativeFamily::PackedWidenMulU8x8ToU16x8Reg, 630),
    (
        MachineAlternativeFamily::PackedWidenMulAddU8x8ToU16x8Reg,
        631,
    ),
    (
        MachineAlternativeFamily::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg,
        632,
    ),
    (MachineAlternativeFamily::PackedLoad128FramePair, 662),
    (MachineAlternativeFamily::PackedStore128FramePair, 663),
    (MachineAlternativeFamily::PackedUdotAddU8x16ToU32x4, 664),
    (MachineAlternativeFamily::PackedUdotAddU8x16ToU32x4Reg, 665),
    (MachineAlternativeFamily::PackedSdotAddI8x16ToI32x4, 666),
    (MachineAlternativeFamily::PackedSdotAddI8x16ToI32x4Reg, 667),
    (MachineAlternativeFamily::PackedCmpGeU16x8Reg, 673),
    (MachineAlternativeFamily::PackedCmpGtU16x8Reg, 674),
    (MachineAlternativeFamily::PackedSubHalvingU16x8Reg, 675),
    (MachineAlternativeFamily::PackedShiftLanesI16x8Reg, 676),
    (
        MachineAlternativeFamily::PackedShiftLeftUniformI16x8Reg,
        1962,
    ),
    (MachineAlternativeFamily::PackedSseBinary128Reg, 1964),
    (MachineAlternativeFamily::PackedSseUnary128Reg, 1979),
    (MachineAlternativeFamily::PackedSseMaterializeZero, 1980),
    (MachineAlternativeFamily::PackedSadU8x32Reg, 1982),
    (MachineAlternativeFamily::PackedSaturatingAddI8x32Reg, 2000),
    (MachineAlternativeFamily::PackedSaturatingAddU16x16Reg, 2012),
    (MachineAlternativeFamily::PackedSaturatingSubU16x16Reg, 2013),
    (MachineAlternativeFamily::PackedCmpEqI16x16Reg, 2014),
    (MachineAlternativeFamily::PackedAddI64x4Reg, 2015),
    (MachineAlternativeFamily::PackedSubI64x4Reg, 2016),
    (MachineAlternativeFamily::PackedCmpEqI64x4Reg, 2017),
    (MachineAlternativeFamily::PackedCmpGtI64x4Reg, 2018),
    (MachineAlternativeFamily::PackedSaturatingSubI8x32Reg, 2001),
    (MachineAlternativeFamily::PackedMinI8x32Reg, 2002),
    (MachineAlternativeFamily::PackedMaxI8x32Reg, 2003),
    (MachineAlternativeFamily::PackedCmpGtI8x32Reg, 2004),
    (MachineAlternativeFamily::PackedAbsI8x32Reg, 2005),
    (MachineAlternativeFamily::PackedAbsI16x16Reg, 1983),
    (MachineAlternativeFamily::PackedAbsI32x8Reg, 1984),
    (MachineAlternativeFamily::PackedMinU16x16Reg, 1985),
    (MachineAlternativeFamily::PackedMaxU16x16Reg, 1986),
    (MachineAlternativeFamily::PackedMinU32x8Reg, 1987),
    (MachineAlternativeFamily::PackedMaxU32x8Reg, 1988),
    (MachineAlternativeFamily::PackedShiftLanesU16x8Reg, 677),
    (
        MachineAlternativeFamily::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
        678,
    ),
    (MachineAlternativeFamily::PackedAbsF32x4Reg, 679),
    (MachineAlternativeFamily::PackedAbsF64x2Reg, 680),
    (MachineAlternativeFamily::PackedNegF64x2Reg, 681),
    (MachineAlternativeFamily::PackedReduceIntReg, 682),
    (MachineAlternativeFamily::PackedReduceFloatReg, 683),
    (
        MachineAlternativeFamily::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
        372,
    ),
    (
        MachineAlternativeFamily::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
        562,
    ),
    (
        MachineAlternativeFamily::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
        2043,
    ),
    (
        MachineAlternativeFamily::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg,
        563,
    ),
    (MachineAlternativeFamily::PackedCmpEqU8x16, 373),
    (MachineAlternativeFamily::PackedCmpGtI8x16, 374),
    (MachineAlternativeFamily::PackedBitAndU8x16, 375),
    (MachineAlternativeFamily::PackedMovemaskU8x16, 376),
    (MachineAlternativeFamily::PackedMovemaskU32x4, 624),
    (MachineAlternativeFamily::PackedMovemaskU64x2, 626),
    (MachineAlternativeFamily::PackedCmpEqU8x16Reg, 377),
    (MachineAlternativeFamily::PackedCmpGtI8x16Reg, 378),
    (MachineAlternativeFamily::PackedBitAndU8x16Reg, 379),
    (MachineAlternativeFamily::PackedShiftLeftU32x4, 380),
    (MachineAlternativeFamily::PackedShiftRightLogicalU32x4, 381),
    (MachineAlternativeFamily::PackedBitAndU32x4, 382),
    (MachineAlternativeFamily::PackedBitAndNotU32x4, 383),
    (MachineAlternativeFamily::PackedBitXorU32x4, 384),
    (MachineAlternativeFamily::PackedBitOrU32x4, 385),
    (MachineAlternativeFamily::PackedShiftLeftU32x4Reg, 386),
    (
        MachineAlternativeFamily::PackedShiftRightLogicalU32x4Reg,
        387,
    ),
    (MachineAlternativeFamily::PackedBitAndU32x4Reg, 388),
    (MachineAlternativeFamily::PackedBitAndNotU32x4Reg, 389),
    (MachineAlternativeFamily::PackedBitXorU32x4Reg, 390),
    (MachineAlternativeFamily::PackedBitOrU32x4Reg, 391),
    (MachineAlternativeFamily::PackedCopy128Reg, 392),
    (MachineAlternativeFamily::PackedConcatU8x8Reg, 393),
    (MachineAlternativeFamily::PackedShuffleGeneralI16x8Reg, 394),
    (
        MachineAlternativeFamily::PackedDeinterleave3U8x16MemToRegs,
        395,
    ),
    (
        MachineAlternativeFamily::PackedInterleave3U8x16RegsToMem,
        396,
    ),
    (
        MachineAlternativeFamily::PackedDeinterleave4U8x16MemToRegs,
        397,
    ),
    (
        MachineAlternativeFamily::PackedInterleave4U8x16RegsToMem,
        398,
    ),
    (
        MachineAlternativeFamily::PackedInterleave4U8x8RegsToMem,
        399,
    ),
    (MachineAlternativeFamily::ScalarFloatBinaryReg, 403),
    (MachineAlternativeFamily::ScalarFloatUnaryReg, 404),
    (MachineAlternativeFamily::ScalarFloatCompareReg, 405),
    (MachineAlternativeFamily::VZeroUpper, 406),
    (MachineAlternativeFamily::PackedLoad512, 1945),
    (MachineAlternativeFamily::PackedLoad256, 407),
    (MachineAlternativeFamily::PackedStore512, 1946),
    (MachineAlternativeFamily::PackedStore256, 408),
    (MachineAlternativeFamily::PackedCopy512Reg, 1947),
    (MachineAlternativeFamily::PackedCopy256Reg, 409),
    (MachineAlternativeFamily::PackedMaterializeZero256, 1938),
    (MachineAlternativeFamily::PackedMaterializeZero512, 2024),
    (MachineAlternativeFamily::PackedBroadcastGpr256, 1939),
    (MachineAlternativeFamily::PackedSplatF32x8Reg, 410),
    (MachineAlternativeFamily::PackedAddF32x8Reg, 411),
    (MachineAlternativeFamily::PackedSubF32x8Reg, 412),
    (MachineAlternativeFamily::PackedMulF32x8Reg, 413),
    (MachineAlternativeFamily::PackedFmaF32x8Reg, 414),
    (MachineAlternativeFamily::PackedSdotAddI8x32ToI32x8Reg, 720),
    (
        MachineAlternativeFamily::PackedUsdotAddU8I8x32ToI32x8Reg,
        721,
    ),
    (
        MachineAlternativeFamily::PackedAvxVnniDotAddU8I8x32Reg,
        1930,
    ),
    (MachineAlternativeFamily::PackedConvertF16x8ToF32x8Reg, 722),
    (MachineAlternativeFamily::PackedConvertF32x8ToF16x8Reg, 723),
    (MachineAlternativeFamily::PackedHsumF32x8ToF32Reg, 415),
    (MachineAlternativeFamily::PackedAddI16x16Reg, 635),
    (MachineAlternativeFamily::PackedSubI16x16Reg, 636),
    (MachineAlternativeFamily::PackedMaddI16x16ToI32x8Reg, 637),
    (MachineAlternativeFamily::PackedAddI32x8Reg, 638),
    (MachineAlternativeFamily::PackedSubI32x8Reg, 639),
    (MachineAlternativeFamily::PackedMulI32x8Reg, 640),
    (MachineAlternativeFamily::PackedPackI32x8ToI16x16Reg, 641),
    (MachineAlternativeFamily::PackedNarrowI16x16ToU8x32Reg, 642),
    (MachineAlternativeFamily::PackedSraI16x16Reg, 643),
    (MachineAlternativeFamily::PackedSraI32x8Reg, 644),
    (MachineAlternativeFamily::PackedSllI32x8Reg, 1963),
    (MachineAlternativeFamily::PackedWidenU8x16ToI16x16Reg, 645),
    (MachineAlternativeFamily::PackedWidenI16x8ToI32x8Reg, 646),
    (MachineAlternativeFamily::PackedAddU8x32Reg, 651),
    (MachineAlternativeFamily::PackedSubU8x32Reg, 652),
    (MachineAlternativeFamily::PackedSaturatingAddU8x32Reg, 739),
    (MachineAlternativeFamily::PackedSaturatingSubU8x32Reg, 740),
    (MachineAlternativeFamily::PackedSaturatingAddI16x16Reg, 2010),
    (MachineAlternativeFamily::PackedSaturatingSubI16x16Reg, 2011),
    (
        MachineAlternativeFamily::PackedMulHighRoundScaleI16x8RawReg,
        741,
    ),
    (
        MachineAlternativeFamily::PackedMulHighRoundScaleI16x16RawReg,
        742,
    ),
    (MachineAlternativeFamily::PackedXorU8x32Reg, 653),
    (MachineAlternativeFamily::PackedAndU8x32Reg, 654),
    (MachineAlternativeFamily::PackedOrU8x32Reg, 655),
    (MachineAlternativeFamily::PackedMinU8x32Reg, 656),
    (MachineAlternativeFamily::PackedShuffleBytesU8x32Reg, 708),
    (MachineAlternativeFamily::PackedMaxU8x32Reg, 657),
    (MachineAlternativeFamily::PackedEqualU8x32Reg, 658),
    (MachineAlternativeFamily::PackedUnpackLowWordsI16x16Reg, 659),
    (
        MachineAlternativeFamily::PackedUnpackHighWordsI16x16Reg,
        660,
    ),
    (
        MachineAlternativeFamily::PackedPackInLanesI32x8ToI16x16Reg,
        661,
    ),
    (
        MachineAlternativeFamily::PackedUnpackLowDoublewordsI16x16Reg,
        668,
    ),
    (
        MachineAlternativeFamily::PackedUnpackHighDoublewordsI16x16Reg,
        669,
    ),
    (
        MachineAlternativeFamily::PackedUnpackLowQuadwordsI16x16Reg,
        670,
    ),
    (
        MachineAlternativeFamily::PackedUnpackHighQuadwordsI16x16Reg,
        671,
    ),
    (
        MachineAlternativeFamily::PackedNarrowPairInLanesI16x16ToU8x32Reg,
        672,
    ),
    (MachineAlternativeFamily::PackedBroadcastLoad64To256, 689),
    (MachineAlternativeFamily::PackedBroadcastLoad128To256, 690),
    (MachineAlternativeFamily::PackedExtractLow128Of256Reg, 691),
    (MachineAlternativeFamily::PackedExtractHigh128Of256Reg, 692),
    (MachineAlternativeFamily::PackedBlendHalvesI256Reg, 693),
    (MachineAlternativeFamily::PackedInsertHigh128Of256Reg, 731),
    (MachineAlternativeFamily::PackedWidenLowInLanesU8x32Reg, 694),
    (
        MachineAlternativeFamily::PackedWidenHighInLanesU8x32Reg,
        695,
    ),
    (MachineAlternativeFamily::PackedToGpr64, 418),
    (MachineAlternativeFamily::PackedHighToGpr64, 460),
    (MachineAlternativeFamily::PackedLaneToGpr, 2033),
    (MachineAlternativeFamily::PackedMovemaskU8x16Reg, 606),
    (MachineAlternativeFamily::PackedMovemaskU32x4Reg, 625),
    (MachineAlternativeFamily::PackedMovemaskU64x2Reg, 627),
    (MachineAlternativeFamily::Float64ToVector128, 427),
    (MachineAlternativeFamily::Vector128ToFloat64, 428),
    (
        MachineAlternativeFamily::MaterializeScalarFloatImmediate,
        430,
    ),
    (MachineAlternativeFamily::ScalarFloatCompareFlags, 431),
    (MachineAlternativeFamily::SelectI64, 564),
    (MachineAlternativeFamily::LoadIndexed8, 595),
    (MachineAlternativeFamily::LoadIndexed16, 591),
    (MachineAlternativeFamily::LoadIndexed32, 592),
    (MachineAlternativeFamily::LoadIndexed64, 593),
    (MachineAlternativeFamily::StoreIndexed, 596),
    (MachineAlternativeFamily::CompareMemI64, 597),
    (MachineAlternativeFamily::CompareMemByteImmediate, 594),
    (MachineAlternativeFamily::CompareMemI64Immediate, 589),
    (MachineAlternativeFamily::AddMemI64, 590),
    (MachineAlternativeFamily::CopyFloat64, 432),
    (MachineAlternativeFamily::PackedSubU8x16, 436),
    (MachineAlternativeFamily::PackedMinU8x16, 437),
    (MachineAlternativeFamily::PackedMaxU8x16, 438),
    (MachineAlternativeFamily::PackedCmpEqU32x4, 439),
    (MachineAlternativeFamily::PackedCmpGtI32x4, 440),
    (MachineAlternativeFamily::PackedSubU8x16Reg, 441),
    (MachineAlternativeFamily::PackedMinU8x16Reg, 442),
    (MachineAlternativeFamily::PackedMaxU8x16Reg, 443),
    (MachineAlternativeFamily::PackedCmpEqU32x4Reg, 444),
    (MachineAlternativeFamily::PackedCmpGtI32x4Reg, 445),
    (MachineAlternativeFamily::PackedDivF32x4, 446),
    (MachineAlternativeFamily::PackedAddF64x2, 447),
    (MachineAlternativeFamily::PackedSubF64x2, 448),
    (MachineAlternativeFamily::PackedMulF64x2, 449),
    (MachineAlternativeFamily::PackedDivF64x2, 450),
    (MachineAlternativeFamily::PackedDivF32x4Reg, 451),
    (MachineAlternativeFamily::PackedAddF64x2Reg, 452),
    (MachineAlternativeFamily::PackedSubF64x2Reg, 453),
    (MachineAlternativeFamily::PackedMulF64x2Reg, 454),
    (MachineAlternativeFamily::PackedDivF64x2Reg, 455),
    (MachineAlternativeFamily::PackedMulHighI16x8, 456),
    (MachineAlternativeFamily::PackedMulHighRoundScaleI16x8, 457),
    (MachineAlternativeFamily::PackedMulHighI16x8Reg, 458),
    (
        MachineAlternativeFamily::PackedMulHighRoundScaleI16x8Reg,
        459,
    ),
    (MachineAlternativeFamily::PackedAddU64x2, 461),
    (MachineAlternativeFamily::PackedSubU64x2, 462),
    (MachineAlternativeFamily::PackedMaxI16x8, 463),
    (MachineAlternativeFamily::PackedCmpEqI16x8, 464),
    (MachineAlternativeFamily::PackedAddU64x2Reg, 465),
    (MachineAlternativeFamily::PackedSubU64x2Reg, 466),
    (MachineAlternativeFamily::PackedMaxI16x8Reg, 467),
    (MachineAlternativeFamily::PackedCmpEqI16x8Reg, 468),
    (MachineAlternativeFamily::PackedSaturatingAddU8x16, 475),
    (MachineAlternativeFamily::PackedSaturatingSubU8x16, 476),
    (MachineAlternativeFamily::PackedSaturatingAddI8x16, 477),
    (MachineAlternativeFamily::PackedSaturatingSubI8x16, 478),
    (MachineAlternativeFamily::PackedSaturatingAddI16x8, 479),
    (MachineAlternativeFamily::PackedSaturatingSubI16x8, 480),
    (MachineAlternativeFamily::PackedSaturatingAddU16x8, 481),
    (MachineAlternativeFamily::PackedSaturatingSubU16x8, 482),
    (MachineAlternativeFamily::PackedSaturatingAddU8x16Reg, 483),
    (MachineAlternativeFamily::PackedSaturatingSubU8x16Reg, 484),
    (MachineAlternativeFamily::PackedSaturatingAddI8x16Reg, 485),
    (MachineAlternativeFamily::PackedSaturatingSubI8x16Reg, 486),
    (MachineAlternativeFamily::PackedSaturatingAddI16x8Reg, 487),
    (MachineAlternativeFamily::PackedSaturatingSubI16x8Reg, 488),
    (MachineAlternativeFamily::PackedSaturatingAddU16x8Reg, 489),
    (MachineAlternativeFamily::PackedSaturatingSubU16x8Reg, 490),
    (MachineAlternativeFamily::PackedMinI8x16, 491),
    (MachineAlternativeFamily::PackedMaxI8x16, 492),
    (MachineAlternativeFamily::PackedMinU16x8, 493),
    (MachineAlternativeFamily::PackedMaxU16x8, 494),
    (MachineAlternativeFamily::PackedMinI32x4, 495),
    (MachineAlternativeFamily::PackedMaxI32x4, 496),
    (MachineAlternativeFamily::PackedMinU32x4, 497),
    (MachineAlternativeFamily::PackedMaxU32x4, 498),
    (MachineAlternativeFamily::PackedMinI8x16Reg, 499),
    (MachineAlternativeFamily::PackedMaxI8x16Reg, 500),
    (MachineAlternativeFamily::PackedMinU16x8Reg, 501),
    (MachineAlternativeFamily::PackedMaxU16x8Reg, 502),
    (MachineAlternativeFamily::PackedMinI32x4Reg, 503),
    (MachineAlternativeFamily::PackedMaxI32x4Reg, 504),
    (MachineAlternativeFamily::PackedMinU32x4Reg, 505),
    (MachineAlternativeFamily::PackedMaxU32x4Reg, 506),
    (MachineAlternativeFamily::PackedAvgU8x16, 508),
    (MachineAlternativeFamily::PackedAvgU16x8, 509),
    (MachineAlternativeFamily::PackedMulHighU16x8, 510),
    (MachineAlternativeFamily::PackedMulAddWordsToI32x4, 511),
    (MachineAlternativeFamily::PackedCmpEqU64x2, 512),
    (MachineAlternativeFamily::PackedCmpGtI64x2, 513),
    (MachineAlternativeFamily::PackedAvgU8x16Reg, 514),
    (MachineAlternativeFamily::PackedAvgU16x8Reg, 515),
    (MachineAlternativeFamily::PackedMulHighU16x8Reg, 516),
    (MachineAlternativeFamily::PackedMulAddWordsToI32x4Reg, 517),
    (MachineAlternativeFamily::PackedCmpEqU64x2Reg, 518),
    (MachineAlternativeFamily::PackedCmpGtI64x2Reg, 519),
    (MachineAlternativeFamily::PackedSqrtF32x4, 520),
    (MachineAlternativeFamily::PackedSqrtF64x2, 521),
    (MachineAlternativeFamily::PackedSqrtF32x4Reg, 522),
    (MachineAlternativeFamily::PackedSqrtF64x2Reg, 523),
    (MachineAlternativeFamily::PackedShiftLeftI16x8, 524),
    (MachineAlternativeFamily::PackedShiftRightLogicalI16x8, 525),
    (MachineAlternativeFamily::PackedShiftLeftU64x2, 526),
    (MachineAlternativeFamily::PackedShiftRightLogicalU64x2, 527),
    (MachineAlternativeFamily::PackedShiftLeftI16x8Reg, 528),
    (
        MachineAlternativeFamily::PackedShiftRightLogicalI16x8Reg,
        529,
    ),
    (MachineAlternativeFamily::PackedShiftLeftU64x2Reg, 530),
    (
        MachineAlternativeFamily::PackedShiftRightLogicalU64x2Reg,
        531,
    ),
    (MachineAlternativeFamily::PackedCmpEqF32x4, 532),
    (MachineAlternativeFamily::PackedCmpLtF32x4, 533),
    (MachineAlternativeFamily::PackedCmpLeF32x4, 534),
    (MachineAlternativeFamily::PackedCmpEqF64x2, 535),
    (MachineAlternativeFamily::PackedCmpLtF64x2, 536),
    (MachineAlternativeFamily::PackedCmpLeF64x2, 537),
    (MachineAlternativeFamily::PackedCmpEqF32x4Reg, 538),
    (MachineAlternativeFamily::PackedCmpLtF32x4Reg, 539),
    (MachineAlternativeFamily::PackedCmpLeF32x4Reg, 540),
    (MachineAlternativeFamily::PackedCmpEqF64x2Reg, 541),
    (MachineAlternativeFamily::PackedCmpLtF64x2Reg, 542),
    (MachineAlternativeFamily::PackedCmpLeF64x2Reg, 543),
    (MachineAlternativeFamily::PackedFmaF64x2, 544),
    (MachineAlternativeFamily::PackedTableLookup2U8x16, 586),
    (MachineAlternativeFamily::PackedAbsI8x16, 545),
    (MachineAlternativeFamily::PackedAbsI32x4, 546),
    (MachineAlternativeFamily::PackedFmaF64x2Reg, 547),
    (MachineAlternativeFamily::PackedTableLookup2U8x16Reg, 587),
    (MachineAlternativeFamily::PackedAbsI8x16Reg, 548),
    (MachineAlternativeFamily::PackedAbsI32x4Reg, 549),
    (MachineAlternativeFamily::PackedShiftLeftBytesU8x16, 550),
    (MachineAlternativeFamily::PackedShiftRightBytesU8x16, 551),
    (MachineAlternativeFamily::PackedShiftLeftBytesU8x16Reg, 552),
    (MachineAlternativeFamily::PackedShiftRightBytesU8x16Reg, 553),
    (MachineAlternativeFamily::PackedConvertI32x4ToF32x4, 554),
    (
        MachineAlternativeFamily::PackedConvertF32x4ToI32x4Saturating,
        555,
    ),
    (MachineAlternativeFamily::PackedConvertI32x4ToF32x4Reg, 556),
    (
        MachineAlternativeFamily::PackedConvertF32x4ToI32x4SaturatingReg,
        557,
    ),
    (MachineAlternativeFamily::PackedAlignRightBytesU8x16, 558),
    (MachineAlternativeFamily::PackedAlignRightBytesU8x16Reg, 559),
    (MachineAlternativeFamily::PackedShuffleU32x4, 560),
    (MachineAlternativeFamily::PackedShuffleU32x4Reg, 561),
    (MachineAlternativeFamily::PackedMinF32x4, 577),
    (MachineAlternativeFamily::PackedMaxF32x4, 578),
    (MachineAlternativeFamily::PackedMinF64x2, 579),
    (MachineAlternativeFamily::PackedMaxF64x2, 580),
    (MachineAlternativeFamily::PackedMinF32x4Reg, 581),
    (MachineAlternativeFamily::PackedMaxF32x4Reg, 582),
    (MachineAlternativeFamily::PackedMinF64x2Reg, 583),
    (MachineAlternativeFamily::PackedMaxF64x2Reg, 584),
    (MachineAlternativeFamily::PackedNegF32x4, 598),
    (MachineAlternativeFamily::PackedNegF32x4Reg, 599),
    (MachineAlternativeFamily::PackedBitSelectF32x4, 600),
    (MachineAlternativeFamily::PackedBitSelectF32x4Reg, 601),
    (MachineAlternativeFamily::PackedLoad32ZeroExtendIndexed, 602),
    (MachineAlternativeFamily::PackedLoad32ScaledIndexed, 1981),
    (MachineAlternativeFamily::PackedStore32Indexed, 603),
    (MachineAlternativeFamily::PackedLoad128Indexed, 633),
    (MachineAlternativeFamily::PackedStore128Indexed, 634),
    (MachineAlternativeFamily::PackedLoad256Indexed, 1960),
    (MachineAlternativeFamily::PackedStore256Indexed, 1961),
    (MachineAlternativeFamily::PackedStore64Indexed, 1953),
    (
        MachineAlternativeFamily::PackedLoad64ZeroExtendIndexed,
        1971,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulI16x4ToI32x4Reg,
        1972,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulAddI16x4ToI32x4Reg,
        1973,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulI32x2ToI64x2Reg,
        2034,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulHighI32x4ToI64x2Reg,
        2035,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulU32x2ToU64x2Reg,
        2036,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulHighU32x4ToU64x2Reg,
        2037,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulAddI32x2ToI64x2Reg,
        2038,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulAddHighI32x4ToI64x2Reg,
        2039,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulAddU32x2ToU64x2Reg,
        2040,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulAddHighU32x4ToU64x2Reg,
        2041,
    ),
    (
        MachineAlternativeFamily::PackedWidenHighU8x16ToI16x8Reg,
        1974,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulHighU8x16ToU16x8Reg,
        1975,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulAddHighU8x16ToU16x8Reg,
        1976,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulHighI16x8ToI32x4Reg,
        1977,
    ),
    (
        MachineAlternativeFamily::PackedWidenMulAddHighI16x8ToI32x4Reg,
        1978,
    ),
    (MachineAlternativeFamily::Load64Pair, 647),
    (MachineAlternativeFamily::Store64Pair, 648),
    (MachineAlternativeFamily::PackedLoad128Pair, 649),
    (MachineAlternativeFamily::PackedStore128Pair, 650),
    (MachineAlternativeFamily::PackedStore128Streaming, 2042),
    (MachineAlternativeFamily::CopyBytes, 59),
    (MachineAlternativeFamily::VectorCopyBytes, 1949),
    (MachineAlternativeFamily::StreamingCopy, 1904),
    (MachineAlternativeFamily::Bmi1AndnI64, 2022),
    (MachineAlternativeFamily::Bmi1BlsrI64, 2031),
    (MachineAlternativeFamily::Bmi2BzhiU64, 2023),
    (MachineAlternativeFamily::BitwiseAndI64, 51),
    (MachineAlternativeFamily::BitwiseXorI64, 52),
    (MachineAlternativeFamily::CallAggregate, 35),
    (MachineAlternativeFamily::ReturnAggregate, 36),
    (MachineAlternativeFamily::HostedExitProcessI32, 31),
    (MachineAlternativeFamily::LoadPacked3, 46),
    (MachineAlternativeFamily::LoadPacked5, 47),
    (MachineAlternativeFamily::LoadPacked6, 48),
    (MachineAlternativeFamily::LoadPacked7, 49),
    (MachineAlternativeFamily::StorePacked, 50),
    (MachineAlternativeFamily::Load8, 33),
    (MachineAlternativeFamily::Load16, 34),
    (MachineAlternativeFamily::Load32, 30),
    (MachineAlternativeFamily::Float32ToBits, 26),
    (MachineAlternativeFamily::Float64ToBits, 27),
    (MachineAlternativeFamily::BitsToFloat32, 28),
    (MachineAlternativeFamily::BitsToFloat64, 29),
    (MachineAlternativeFamily::Load8Indexed, 21),
    (MachineAlternativeFamily::Load16Indexed, 270),
    (MachineAlternativeFamily::Load32Indexed, 271),
    (MachineAlternativeFamily::Load64Indexed, 272),
    (MachineAlternativeFamily::CompareI64Zero, 0),
    (MachineAlternativeFamily::MaterializeI64, 1),
    (MachineAlternativeFamily::CopyI64, 2),
    (MachineAlternativeFamily::ExactAddI64, 3),
    (MachineAlternativeFamily::ExactAddI64Immediate, 4),
    (MachineAlternativeFamily::ExactSubtractI64, 5),
    (MachineAlternativeFamily::ExactDivideU64, 56),
    (MachineAlternativeFamily::MultiplyHighU64, 684),
    (MachineAlternativeFamily::MultiplyHighI64, 685),
    (MachineAlternativeFamily::ExactMultiplyI64Immediate, 1951),
    (MachineAlternativeFamily::WrappingMultiplyI64Immediate, 1952),
    (MachineAlternativeFamily::ExactSubtractI64Immediate, 8),
    (MachineAlternativeFamily::WrappingSubtractI64Immediate, 607),
    (MachineAlternativeFamily::ConditionalBranchNonZero, 6),
    (MachineAlternativeFamily::ConditionalBranchZero, 429),
    (MachineAlternativeFamily::BranchIfNonZeroI64, 566),
    (MachineAlternativeFamily::BranchIfZeroI64, 567),
    (MachineAlternativeFamily::ReturnScalar, 7),
    (MachineAlternativeFamily::ReturnUnit, 9),
    (MachineAlternativeFamily::CompareI64, 10),
    (MachineAlternativeFamily::CompareI64Immediate, 53),
    (MachineAlternativeFamily::ConditionalCompareI64, 613),
    (
        MachineAlternativeFamily::ConditionalCompareI64Immediate,
        614,
    ),
    (MachineAlternativeFamily::ConditionalBranchU64LessThan, 11),
    (MachineAlternativeFamily::ConditionalBranchI64LessThan, 12),
    (
        MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual,
        434,
    ),
    (
        MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual,
        435,
    ),
    (
        MachineAlternativeFamily::ConditionalBranchU64LessOrEqual,
        686,
    ),
    (
        MachineAlternativeFamily::ConditionalBranchU64GreaterThan,
        687,
    ),
    (MachineAlternativeFamily::CallScalar, 13),
    (MachineAlternativeFamily::Jump, 14),
    (MachineAlternativeFamily::ZeroExtendU8, 15),
    (MachineAlternativeFamily::ZeroExtendU32, 20),
    (MachineAlternativeFamily::ZeroExtendU16, 37),
    (MachineAlternativeFamily::ExtendIntegerWord, 310),
    (MachineAlternativeFamily::SignExtendI8, 38),
    (MachineAlternativeFamily::SignExtendI16, 39),
    (MachineAlternativeFamily::SignExtendI32, 40),
    (MachineAlternativeFamily::Load64, 16),
    (MachineAlternativeFamily::Store64, 17),
    (MachineAlternativeFamily::Load8Frame, 568),
    (MachineAlternativeFamily::Load16Frame, 569),
    (MachineAlternativeFamily::Load32Frame, 570),
    (MachineAlternativeFamily::Load64Frame, 571),
    (MachineAlternativeFamily::Store8Frame, 572),
    (MachineAlternativeFamily::Store16Frame, 573),
    (MachineAlternativeFamily::Store32Frame, 574),
    (MachineAlternativeFamily::PackedLoad256Frame, 2006),
    (MachineAlternativeFamily::PackedLoad512Frame, 2008),
    (MachineAlternativeFamily::PackedLoad128Frame, 575),
    (MachineAlternativeFamily::PackedStore256Frame, 2007),
    (MachineAlternativeFamily::PackedStore512Frame, 2009),
    (MachineAlternativeFamily::PackedStore128Frame, 576),
    (MachineAlternativeFamily::LoadFloat64Frame, 628),
    (MachineAlternativeFamily::StoreFloat64Frame, 629),
    (MachineAlternativeFamily::FrameAddress, 18),
    (MachineAlternativeFamily::ImageAddress, 232),
    (MachineAlternativeFamily::ScanByteSequence, 233),
    (MachineAlternativeFamily::CompareByteSequences, 234),
    (MachineAlternativeFamily::ZeroBytes, 235),
    (MachineAlternativeFamily::VectorZeroBytes, 1950),
    (MachineAlternativeFamily::LoadEncodedScalar, 236),
    (MachineAlternativeFamily::StoreEncodedScalar, 237),
    (MachineAlternativeFamily::CallUnit, 19),
    (MachineAlternativeFamily::TailCall, 433),
    (MachineAlternativeFamily::ByteViewAddress, 22),
    (MachineAlternativeFamily::AddShiftedLeftI64, 565),
    (MachineAlternativeFamily::MultiplyAddI64, 585),
    (MachineAlternativeFamily::CompareShiftedI64, 696),
    (MachineAlternativeFamily::CompareShiftedI32, 699),
    (MachineAlternativeFamily::TestShiftedI64, 697),
    (MachineAlternativeFamily::TestShiftedI32, 700),
    (MachineAlternativeFamily::PackedMulI16x16Reg, 701),
    (
        MachineAlternativeFamily::PackedMulHighRoundScaleI16x16Reg,
        702,
    ),
    (MachineAlternativeFamily::PackedWidenU8x8ToI32x8Reg, 703),
    (MachineAlternativeFamily::PackedUnpackLowBytesU8x32Reg, 704),
    (MachineAlternativeFamily::PackedUnpackHighBytesU8x32Reg, 705),
    (MachineAlternativeFamily::PackedUnpackLowBytesU8x16Reg, 706),
    (MachineAlternativeFamily::PackedUnpackHighBytesU8x16Reg, 707),
    (MachineAlternativeFamily::PackedUsdotAddU8I8x16ToI32x4, 709),
    (
        MachineAlternativeFamily::PackedUsdotAddU8I8x16ToI32x4Reg,
        710,
    ),
    (MachineAlternativeFamily::PackedConvertF16x4ToF32x4Reg, 711),
    (MachineAlternativeFamily::PackedConvertF32x4ToF16x4Reg, 712),
    (MachineAlternativeFamily::PackedMinI32x8Reg, 713),
    (MachineAlternativeFamily::PackedMaxI32x8Reg, 714),
    (MachineAlternativeFamily::PackedSrlI32x8Reg, 715),
    (MachineAlternativeFamily::PackedPermuteVarI32x8Reg, 716),
    (MachineAlternativeFamily::PackedMinI16x16Reg, 717),
    (MachineAlternativeFamily::PackedMaxI16x16Reg, 718),
    (MachineAlternativeFamily::PackedSllI16x16Reg, 719),
    (MachineAlternativeFamily::PackedMinF32x8Reg, 724),
    (MachineAlternativeFamily::PackedMaxF32x8Reg, 725),
    (
        MachineAlternativeFamily::PackedConvertF32x8ToI32x8SaturatingReg,
        726,
    ),
    (MachineAlternativeFamily::PackedConvertI32x8ToF32x8Reg, 727),
    (MachineAlternativeFamily::PackedCmpGtI16x16Reg, 728),
    (MachineAlternativeFamily::PackedCmpF32x8Reg, 738),
    (MachineAlternativeFamily::PackedAndNotU8x32Reg, 729),
    (MachineAlternativeFamily::PackedAbsDiffI16x16Reg, 730),
    (MachineAlternativeFamily::PackedMulHighI16x16Reg, 732),
    (
        MachineAlternativeFamily::PackedMulAddBytesU8I8SatToI16x8,
        733,
    ),
    (
        MachineAlternativeFamily::PackedMulAddBytesU8I8SatToI16x8Reg,
        734,
    ),
    (
        MachineAlternativeFamily::PackedMulAddBytesU8I8SatToI16x16Reg,
        735,
    ),
    (MachineAlternativeFamily::PackedAlignRightBytesU8x32Reg, 736),
    (MachineAlternativeFamily::PackedPermute2x128I16x16Reg, 737),
    (MachineAlternativeFamily::ShiftedAluI64, 604),
    (MachineAlternativeFamily::ShiftedAluI32, 698),
    (MachineAlternativeFamily::HostedWriteByteI32, 23),
    (MachineAlternativeFamily::Store, 24),
    (MachineAlternativeFamily::AddressOffset, 25),
    (MachineAlternativeFamily::MaterializeBooleanEqual, 41),
    (MachineAlternativeFamily::MaterializeBooleanNotEqual, 1940),
    (MachineAlternativeFamily::MaterializeBooleanU64LessThan, 42),
    (MachineAlternativeFamily::MaterializeBooleanI64LessThan, 43),
    row!(MachineAlternativeFamily::MaterializeBooleanU64LessOrEqual => 44),
    row!(MachineAlternativeFamily::MaterializeBooleanI64LessOrEqual => 45),
    (MachineAlternativeFamily::WrappingRemainderI64, 57),
    (MachineAlternativeFamily::WrappingAddI64, 58),
    row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::I8) => 63),
    row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::I16) => 64),
    row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::I32) => 60),
    row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::I64) => 66),
    row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::U8) => 67),
    row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::U16) => 68),
    row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::U32) => 69),
    row!(MachineAlternativeFamily::SaturatingAdd(SaturatingCarrier::U64) => 55),
    row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::I8) => 71),
    row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::I16) => 72),
    row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::I32) => 61),
    row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::I64) => 74),
    row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::U8) => 75),
    row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::U16) => 76),
    row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::U32) => 77),
    row!(MachineAlternativeFamily::SaturatingSubtract(SaturatingCarrier::U64) => 54),
    row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::I8) => 79),
    row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::I16) => 80),
    row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::I32) => 62),
    row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::I64) => 82),
    row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::U8) => 83),
    row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::U16) => 84),
    row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::U32) => 85),
    row!(MachineAlternativeFamily::SaturatingDivide(SaturatingCarrier::U64) => 86),
    row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::I8) => 95),
    row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::I16) => 96),
    row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::I32) => 97),
    row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::I64) => 98),
    row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::U8) => 99),
    row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::U16) => 100),
    row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::U32) => 101),
    row!(MachineAlternativeFamily::SaturatingRemainder(SaturatingCarrier::U64) => 102),
    (MachineAlternativeFamily::NormalizedForeignCall, 87),
    (MachineAlternativeFamily::ExactMultiplyI64, 88),
    (MachineAlternativeFamily::ExactRemainderU64, 89),
    (MachineAlternativeFamily::WrappingSubtractI64, 90),
    (MachineAlternativeFamily::WrappingMultiplyI64, 91),
    (MachineAlternativeFamily::WrappingDivideI64, 92),
    (MachineAlternativeFamily::BitwiseOrI64, 93),
    (MachineAlternativeFamily::BitwiseNotI64, 94),
    (MachineAlternativeFamily::Bmi1TrailingZerosU64, 1991),
    (MachineAlternativeFamily::Bmi1TrailingZerosU32, 1992),
    (MachineAlternativeFamily::PackedMovemaskU8x32Reg, 2025),
    (MachineAlternativeFamily::PackedSrlI16x16Reg, 2026),
    (MachineAlternativeFamily::CountOnesU64, 2027),
    (MachineAlternativeFamily::CountOnesU32, 2028),
    (MachineAlternativeFamily::Sse42CountOnesU64, 2029),
    (MachineAlternativeFamily::Sse42CountOnesU32, 2030),
    (MachineAlternativeFamily::TrailingZerosU64, 469),
    (MachineAlternativeFamily::TrailingZerosU32, 470),
    (MachineAlternativeFamily::LeadingZerosU64, 471),
    (MachineAlternativeFamily::LeadingZerosU32, 472),
    (MachineAlternativeFamily::SwapBytesU64, 473),
    (MachineAlternativeFamily::SwapBytesU32, 474),
    (MachineAlternativeFamily::SaveFloatingControl, 103),
    (MachineAlternativeFamily::RestoreFloatingControl, 104),
    (MachineAlternativeFamily::WrappingShiftLeftI64, 105),
    (MachineAlternativeFamily::WrappingShiftRightI64, 106),
    (MachineAlternativeFamily::WrappingShiftRightU64, 107),
    (MachineAlternativeFamily::ExactShiftLeftI64, 108),
    (MachineAlternativeFamily::ExactShiftRightI64, 109),
    (MachineAlternativeFamily::ExactShiftRightU64, 110),
    (MachineAlternativeFamily::Bmi2WrappingShiftI64, 1989),
    (MachineAlternativeFamily::Bmi2ExactShiftI64, 1990),
    (MachineAlternativeFamily::ExactDivideI64, 112),
    (MachineAlternativeFamily::ExactRemainderI64, 113),
    row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::I8) => 114),
    row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::I16) => 115),
    row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::I32) => 116),
    row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::I64) => 117),
    row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::U8) => 118),
    row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::U16) => 119),
    row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::U32) => 120),
    row!(MachineAlternativeFamily::SaturatingMultiply(SaturatingCarrier::U64) => 121),
];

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

#[test]
fn encoded_memory_effect_identity_bytes_are_pinned() {
    let cases: [(MachineEncodedMemoryEffect, &[u8]); 12] = [
        (MachineEncodedMemoryEffect::NoneV1, &[0]),
        (MachineEncodedMemoryEffect::CatalogFenceV1, &[28]),
        (
            MachineEncodedMemoryEffect::ReadTableFieldV1 {
                pointer_operand: 0x0102,
                byte_offset: 0x03040506,
            },
            &[19, 2, 1, 6, 5, 4, 3],
        ),
        (
            MachineEncodedMemoryEffect::ReadActivationStackV1 {
                stack_pointer: RegisterViewId(0x0201),
                byte_count: 0x0403,
            },
            &[1, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                stack_pointer: RegisterViewId(0x0201),
                byte_count: 0x0403,
            },
            &[2, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0x0201,
                byte_count: 0x0403,
            },
            &[3, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            MachineEncodedMemoryEffect::WriteFrameStorageV1 {
                stack_pointer: RegisterViewId(0x0201),
                byte_count: 0x0403,
            },
            &[4, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
                pointer_operand: 0x0201,
                index_operand: 0x0403,
                byte_count: 0x0605,
            },
            &[5, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
        ),
        (
            MachineEncodedMemoryEffect::HostedWriteByteV1 {
                stack_pointer: RegisterViewId(0x0201),
            },
            &[6, 0x01, 0x02],
        ),
        (
            MachineEncodedMemoryEffect::WritePointerV1 {
                pointer_operand: 0x0201,
            },
            &[7, 0x01, 0x02],
        ),
        (
            MachineEncodedMemoryEffect::CopyBytesV1 {
                source_pointer_operand: 0x0201,
                destination_pointer_operand: 0x0403,
                count_operand: 0x0605,
            },
            &[9, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06],
        ),
        (
            MachineEncodedMemoryEffect::ReadFrameStorageV1 {
                stack_pointer: RegisterViewId(0x0201),
                byte_count: 0x0403,
            },
            &[10, 0x01, 0x02, 0x03, 0x04],
        ),
    ];
    for (memory, expected) in cases {
        let mut wanted = EMPTY_LIST_PREFIX.to_vec();
        wanted.extend_from_slice(expected);
        wanted.extend_from_slice(&[0, 0, 0]);
        assert_eq!(
            encoded_identity(&pinned_effects(
                memory,
                MachineEncodedStackEffect::UnchangedV1,
                MachineEncodedTrapBehavior::NeverV1,
                MachineEncodedControlEffect::FallThroughV1,
            )),
            wanted,
            "{memory:?}",
        );
    }
}

#[test]
fn encoded_stack_effect_identity_bytes_are_pinned() {
    let cases: [(MachineEncodedStackEffect, &[u8]); 3] = [
        (MachineEncodedStackEffect::UnchangedV1, &[0]),
        (
            MachineEncodedStackEffect::PopBytesV1 {
                stack_pointer: RegisterViewId(0x0201),
                byte_count: 0x0403,
            },
            &[1, 0x01, 0x02, 0x03, 0x04],
        ),
        (
            MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                stack_pointer: RegisterViewId(0x0201),
                return_address_byte_count: 0x0403,
            },
            &[2, 0x01, 0x02, 0x03, 0x04],
        ),
    ];
    for (stack, expected) in cases {
        let mut wanted = EMPTY_LIST_PREFIX.to_vec();
        wanted.push(0);
        wanted.extend_from_slice(expected);
        wanted.extend_from_slice(&[0, 0]);
        assert_eq!(
            encoded_identity(&pinned_effects(
                MachineEncodedMemoryEffect::NoneV1,
                stack,
                MachineEncodedTrapBehavior::NeverV1,
                MachineEncodedControlEffect::FallThroughV1,
            )),
            wanted,
            "{stack:?}",
        );
    }
}

#[test]
fn encoded_trap_behavior_identity_bytes_are_pinned() {
    let cases: [(MachineEncodedTrapBehavior, u8); 6] = [
        (MachineEncodedTrapBehavior::NeverV1, 0),
        (MachineEncodedTrapBehavior::MayArchitecturalFaultV1, 1),
        (MachineEncodedTrapBehavior::HostedWriteFailureV1, 2),
        (MachineEncodedTrapBehavior::HostedExitReturnedV1, 3),
        (MachineEncodedTrapBehavior::ExplicitCrashV1, 5),
        (MachineEncodedTrapBehavior::TrappingIntegerV1, 6),
    ];
    for (trap, expected) in cases {
        let mut wanted = EMPTY_LIST_PREFIX.to_vec();
        wanted.extend_from_slice(&[0, 0, expected, 0]);
        assert_eq!(
            encoded_identity(&pinned_effects(
                MachineEncodedMemoryEffect::NoneV1,
                MachineEncodedStackEffect::UnchangedV1,
                trap,
                MachineEncodedControlEffect::FallThroughV1,
            )),
            wanted,
            "{trap:?}",
        );
    }
}

#[test]
fn encoded_control_effect_identity_bytes_are_pinned() {
    let cases: [(MachineEncodedControlEffect, &[u8]); 14] = [
        (MachineEncodedControlEffect::FallThroughV1, &[0]),
        row!(MachineEncodedControlEffect::ConditionalRelativeBranchV1 => &[1]),
        row!(MachineEncodedControlEffect::ReturnFromActivationStackV1 => &[2]),
        (
            MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
                target: RegisterViewId(0x0201),
            },
            &[3, 0x01, 0x02],
        ),
        (MachineEncodedControlEffect::DirectRelativeCallV1, &[4]),
        row!(MachineEncodedControlEffect::UnconditionalRelativeBranchV1 => &[5]),
        (MachineEncodedControlEffect::HostedWriteReturnOrTrapV1, &[6]),
        (MachineEncodedControlEffect::HostedExitOrTrapV1, &[7]),
        (MachineEncodedControlEffect::CrashV1, &[9]),
        (MachineEncodedControlEffect::FallThroughOrTrapV1, &[10]),
        (MachineEncodedControlEffect::FallThroughOrStopV1, &[15]),
        (MachineEncodedControlEffect::PrivilegedStopV1, &[16]),
        (MachineEncodedControlEffect::SupervisorCallV1, &[11]),
        (MachineEncodedControlEffect::AtomicRetryUntilCommitV1, &[12]),
    ];
    for (control, expected) in cases {
        let mut wanted = EMPTY_LIST_PREFIX.to_vec();
        wanted.extend_from_slice(&[0, 0, 0]);
        wanted.extend_from_slice(expected);
        assert_eq!(
            encoded_identity(&pinned_effects(
                MachineEncodedMemoryEffect::NoneV1,
                MachineEncodedStackEffect::UnchangedV1,
                MachineEncodedTrapBehavior::NeverV1,
                control,
            )),
            wanted,
            "{control:?}",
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
