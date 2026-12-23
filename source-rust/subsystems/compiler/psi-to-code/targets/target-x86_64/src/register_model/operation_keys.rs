// Defines numeric `RegisterConstraintKey` constants for x86-64 operations and assembles the sorted required-key inventory for catalog validation.

use super::float_scalar_calls::{x86_64_float_scalar_call_keys, x86_64_float_scalar_return_keys};
use super::indirect_results::x86_64_indirect_aggregate_call_keys;
use super::packed_memory::{X86_64_LOAD_PACKED, X86_64_STORE_PACKED};
use crate::register_model::{
    X86_64_MICROSOFT_CALL, X86_64_MICROSOFT_RETURN, X86_64_MICROSOFT_RETURN_UNIT,
    X86_64_SYSTEM_V_CALL, X86_64_SYSTEM_V_RETURN, X86_64_SYSTEM_V_RETURN_UNIT,
};
use register_model::RegisterConstraintKey as Key;

pub const X86_64_CRASH: Key = Key::instruction(780);
pub const X86_64_PRIVILEGED_CRASH: Key = Key::instruction(915);

pub const X86_64_FLOAT_RESULT_TRAPPING: Key = Key::instruction(789);
pub const X86_64_FLOAT_RESULT_SATURATING: Key = Key::instruction(790);

pub const X86_64_LOAD8: Key = Key::instruction(730);

pub const X86_64_LOAD16: Key = Key::instruction(731);

pub const X86_64_LOAD32: Key = Key::instruction(714);

pub const X86_64_FLOAT32_TO_BITS: Key = Key::instruction(710);

pub const X86_64_FLOAT64_TO_BITS: Key = Key::instruction(711);

pub const X86_64_BITS_TO_FLOAT32: Key = Key::instruction(712);

pub const X86_64_BITS_TO_FLOAT64: Key = Key::instruction(713);

pub const X86_64_IEEE_FLOAT_DIRECTED_BINARY: Key = Key::instruction(792);

pub const X86_64_IEEE_FLOAT_DIRECTED_UNARY: Key = Key::instruction(793);

pub const X86_64_IEEE_FLOAT_ARITHMETIC: Key = Key::instruction(785);

pub const X86_64_IEEE_FLOAT_UNARY: Key = Key::instruction(786);

pub const X86_64_IEEE_FLOAT_CONVERSION_CONTROL: Key = Key::instruction(788);

pub const X86_64_IEEE_FLOAT_TERNARY: Key = Key::instruction(787);

pub const X86_64_HOSTED_EXIT_PROCESS_I32: Key = Key::instruction(715);

pub const X86_64_HOSTED_WRITE_BYTE_I32: Key = Key::instruction(704);

pub const X86_64_LOAD64: Key = Key::instruction(700);

pub const X86_64_LOAD8_INDEXED: Key = Key::instruction(703);
pub const X86_64_SCALED_INDEXED_LOAD: Key = Key::instruction(960);

pub const X86_64_SAVE_FLOATING_CONTROL: Key = Key::instruction(753);
pub const X86_64_RESTORE_FLOATING_CONTROL: Key = Key::instruction(754);

pub const X86_64_PACKED_ADD_I16X8: Key = Key::instruction(811);
pub const X86_64_PACKED_SUB_I16X8: Key = Key::instruction(812);
pub const X86_64_PACKED_SHUFFLE_I16X8: Key = Key::instruction(813);
pub const X86_64_PACKED_SHUFFLE_GENERAL_I16X8: Key = Key::instruction(814);
pub const X86_64_PACKED_SHIFT_RIGHT_I16X8: Key = Key::instruction(815);
pub const X86_64_PACKED_WIDEN_U8X8_TO_I16X8: Key = Key::instruction(816);
pub const X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING: Key = Key::instruction(817);
pub const X86_64_PACKED_LOAD_I16X4_ZERO_EXTEND: Key = Key::instruction(818);
pub const X86_64_PACKED_WIDEN_U8X4_TO_I16X8: Key = Key::instruction(819);
pub const X86_64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING: Key = Key::instruction(820);
pub const X86_64_PACKED_LOAD_128: Key = Key::instruction(821);
pub const X86_64_PACKED_STORE_128: Key = Key::instruction(822);
pub const X86_64_PACKED_LOAD_64_ZERO_EXTEND: Key = Key::instruction(823);
pub const X86_64_PACKED_STORE_64: Key = Key::instruction(824);
pub const X86_64_PACKED_LOAD_32_ZERO_EXTEND: Key = Key::instruction(825);
pub const X86_64_PACKED_STORE_32: Key = Key::instruction(826);
pub const X86_64_PACKED_MATERIALIZE_ZERO: Key = Key::instruction(827);
pub const X86_64_PACKED_FROM_GPR64_ZERO_EXTEND: Key = Key::instruction(828);
pub const X86_64_PACKED_BROADCAST_GPR: Key = Key::instruction(1254);
pub const X86_64_PACKED_TO_GPR64: Key = Key::instruction(1094);
pub const X86_64_PACKED_HIGH_TO_GPR64: Key = Key::instruction(1095);
pub const X86_64_PACKED_MOVEMASK_U8X16_REG: Key = Key::instruction(1255);
pub const X86_64_PACKED_MOVEMASK_U8X32_REG: Key = Key::instruction(2619);
pub const X86_64_COUNT_ONES_U64: Key = Key::instruction(2620);
pub const X86_64_COUNT_ONES_U32: Key = Key::instruction(2621);
pub const X86_64_PACKED_MOVEMASK_U32X4_REG: Key = Key::instruction(1264);
pub const X86_64_PACKED_MOVEMASK_U64X2_REG: Key = Key::instruction(1265);
pub const X86_64_PACKED_FROM_GPR64_PAIR: Key = Key::instruction(829);
pub const X86_64_PACKED_ADD_I16X8_REG: Key = Key::instruction(830);
pub const X86_64_PACKED_SUB_I16X8_REG: Key = Key::instruction(831);
pub const X86_64_PACKED_SHIFT_RIGHT_I16X8_REG: Key = Key::instruction(832);
pub const X86_64_PACKED_SHUFFLE_I16X8_REG: Key = Key::instruction(833);
pub const X86_64_PACKED_WIDEN_U8X8_TO_I16X8_REG: Key = Key::instruction(834);
pub const X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG: Key = Key::instruction(835);
pub const X86_64_PACKED_ADD_U8X16: Key = Key::instruction(836);
pub const X86_64_PACKED_MIN_I16X8: Key = Key::instruction(837);
pub const X86_64_PACKED_CMPGT_I16X8: Key = Key::instruction(838);
pub const X86_64_PACKED_BIT_AND_I16X8: Key = Key::instruction(839);
pub const X86_64_PACKED_BIT_ANDNOT_I16X8: Key = Key::instruction(840);
pub const X86_64_PACKED_ABS_I16X8: Key = Key::instruction(841);
pub const X86_64_PACKED_ADD_U8X16_REG: Key = Key::instruction(842);
pub const X86_64_PACKED_MIN_I16X8_REG: Key = Key::instruction(843);
pub const X86_64_PACKED_CMPGT_I16X8_REG: Key = Key::instruction(844);
pub const X86_64_PACKED_BIT_AND_I16X8_REG: Key = Key::instruction(845);
pub const X86_64_PACKED_BIT_ANDNOT_I16X8_REG: Key = Key::instruction(846);
pub const X86_64_PACKED_ABS_I16X8_REG: Key = Key::instruction(847);
pub const X86_64_PACKED_ADD_F32X4: Key = Key::instruction(961);
pub const X86_64_PACKED_ADD_F32X16: Key = Key::instruction(2600);
pub const X86_64_PACKED_SUB_F32X4: Key = Key::instruction(962);
pub const X86_64_PACKED_MUL_F32X4: Key = Key::instruction(963);
pub const X86_64_PACKED_MUL_F32X16: Key = Key::instruction(2601);
pub const X86_64_PACKED_FMA_F32X4: Key = Key::instruction(964);
pub const X86_64_PACKED_USDOT_ADD_U8_I8X64_TO_I32X16: Key = Key::instruction(2603);
pub const X86_64_PACKED_FMA_F32X16: Key = Key::instruction(2602);
pub const X86_64_PACKED_ADD_F32X4_REG: Key = Key::instruction(965);
pub const X86_64_SCALAR_FLOAT_BINARY_REG: Key = Key::instruction(1040);
pub const X86_64_SCALAR_FLOAT_UNARY_REG: Key = Key::instruction(1041);
pub const X86_64_SCALAR_FLOAT_COMPARE_REG: Key = Key::instruction(1042);
pub const X86_64_VZEROUPPER: Key = Key::instruction(1043);
pub const X86_64_PACKED_LOAD_512: Key = Key::instruction(2604);
pub const X86_64_PACKED_STORE_512: Key = Key::instruction(2605);
pub const X86_64_PACKED_INSERT_HIGH_256_OF_512_REG: Key = Key::instruction(2611);
pub const X86_64_PACKED_EXTRACT_256_OF_512_REG: Key = Key::instruction(2612);
pub const X86_64_PACKED_WIDEN_U8X32_TO_I16X32_REG: Key = Key::instruction(2613);
pub const X86_64_PACKED_COPY_512_REG: Key = Key::instruction(2606);
pub const X86_64_PACKED_LOAD_256: Key = Key::instruction(1044);
pub const X86_64_PACKED_STORE_256: Key = Key::instruction(1045);
pub const X86_64_PACKED_LOAD_256_INDEXED: Key = Key::instruction(2607);
pub const X86_64_PACKED_STORE_256_INDEXED: Key = Key::instruction(2608);
pub const X86_64_PACKED_MATERIALIZE_ZERO_512: Key = Key::instruction(2618);
pub const X86_64_PACKED_MATERIALIZE_ZERO_256: Key = Key::instruction(1291);
pub const X86_64_PACKED_COPY_256_REG: Key = Key::instruction(1046);
pub const X86_64_PACKED_SPLAT_F32X8_REG: Key = Key::instruction(1047);
pub const X86_64_PACKED_ADD_F32X8_REG: Key = Key::instruction(1048);
pub const X86_64_PACKED_SUB_F32X8_REG: Key = Key::instruction(1049);
pub const X86_64_PACKED_MUL_F32X8_REG: Key = Key::instruction(1050);
pub const X86_64_PACKED_FMA_F32X8_REG: Key = Key::instruction(1051);
pub const X86_64_PACKED_SDOT_ADD_I8X32_TO_I32X8_REG: Key = Key::instruction(1277);
pub const X86_64_PACKED_USDOT_ADD_U8_I8X32_TO_I32X8_REG: Key = Key::instruction(1278);
pub const X86_64_PACKED_AVX_VNNI_DOT_ADD_U8_I8X32_REG: Key = Key::instruction(1290);
pub const X86_64_PACKED_CONVERT_F16X8_TO_F32X8_REG: Key = Key::instruction(1279);
pub const X86_64_PACKED_CONVERT_F32X8_TO_F16X8_REG: Key = Key::instruction(1280);
pub const X86_64_PACKED_HSUM_F32X8_TO_F32_REG: Key = Key::instruction(1052);
pub const X86_64_PACKED_BINARY_256_CLOBBER_YMM0_3_REG: Key = Key::instruction(1281);
pub const X86_64_PACKED_UNARY_256_CLOBBER_YMM0_3_REG: Key = Key::instruction(1282);
pub const X86_64_PACKED_INSERT_HIGH_128_OF_256_REG: Key = Key::instruction(1283);
pub const X86_64_PACKED_SUB_F32X4_REG: Key = Key::instruction(966);
pub const X86_64_PACKED_MUL_F32X4_REG: Key = Key::instruction(967);
pub const X86_64_PACKED_FMA_F32X4_REG: Key = Key::instruction(968);
pub const X86_64_PACKED_MUL_ADD_I16X8_REG: Key = Key::instruction(1263);
pub const X86_64_PACKED_WIDEN_I16X4_TO_I32X4: Key = Key::instruction(1000);
pub const X86_64_PACKED_WIDEN_I16X4_TO_I32X4_REG: Key = Key::instruction(1001);
pub const X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4: Key = Key::instruction(1002);
pub const X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG: Key = Key::instruction(1003);
pub const X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4: Key = Key::instruction(1004);
pub const X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG: Key = Key::instruction(1005);
pub const X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8: Key = Key::instruction(1006);
pub const X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG: Key = Key::instruction(1007);
pub const X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING: Key = Key::instruction(1008);
pub const X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG: Key = Key::instruction(1009);
pub const X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING: Key = Key::instruction(1010);
pub const X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG: Key = Key::instruction(1011);
pub const X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING: Key = Key::instruction(1012);
pub const X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG: Key = Key::instruction(1013);
pub const X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4: Key = Key::instruction(1014);
pub const X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG: Key = Key::instruction(1015);
pub const X86_64_PACKED_MUL_I32X4: Key = Key::instruction(1022);
pub const X86_64_PACKED_SUB_I32X4: Key = Key::instruction(1026);
pub const X86_64_PACKED_MUL_I32X4_REG: Key = Key::instruction(1023);
pub const X86_64_PACKED_SUB_I32X4_REG: Key = Key::instruction(1027);
pub const X86_64_PACKED_BIT_OR_U8X16: Key = Key::instruction(1034);
pub const X86_64_PACKED_BIT_OR_U8X16_REG: Key = Key::instruction(1035);
pub const X86_64_PACKED_ABS_DIFF_I16X8: Key = Key::instruction(1036);
pub const X86_64_PACKED_ABS_DIFF_I16X8_REG: Key = Key::instruction(1037);
pub const X86_64_PACKED_MUL_I16X8: Key = Key::instruction(1038);
pub const X86_64_PACKED_MUL_I16X8_REG: Key = Key::instruction(1039);
pub const X86_64_PACKED_UDOT_U8X16_TO_U32X4: Key = Key::instruction(1020);
pub const X86_64_PACKED_UDOT_U8X16_TO_U32X4_REG: Key = Key::instruction(1021);
pub const X86_64_PACKED_TBL_U8X16_REG: Key = Key::instruction(992);
pub const X86_64_PACKED_TBL_U8X16: Key = Key::instruction(991);
pub const X86_64_PACKED_CMPEQ_U8X16: Key = Key::instruction(969);
pub const X86_64_PACKED_CMPGT_I8X16: Key = Key::instruction(970);
pub const X86_64_PACKED_BIT_AND_U8X16: Key = Key::instruction(971);
pub const X86_64_PACKED_MOVEMASK_U8X16: Key = Key::instruction(972);
pub const X86_64_PACKED_MOVEMASK_U32X4: Key = Key::instruction(1266);
pub const X86_64_PACKED_MOVEMASK_U64X2: Key = Key::instruction(1267);
pub const X86_64_PACKED_CMPEQ_U8X16_REG: Key = Key::instruction(973);
pub const X86_64_PACKED_CMPGT_I8X16_REG: Key = Key::instruction(974);
pub const X86_64_PACKED_BIT_AND_U8X16_REG: Key = Key::instruction(975);
pub const X86_64_PACKED_SHIFT_LEFT_U32X4: Key = Key::instruction(976);
pub const X86_64_PACKED_SHIFT_RIGHT_I32X4: Key = Key::instruction(1024);
pub const X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4: Key = Key::instruction(977);
pub const X86_64_PACKED_BIT_AND_U32X4: Key = Key::instruction(978);
pub const X86_64_PACKED_BIT_ANDNOT_U32X4: Key = Key::instruction(979);
pub const X86_64_PACKED_BIT_XOR_U64X2_REG: Key = Key::instruction(1018);
pub const X86_64_PACKED_CLMUL_STEP_U64X2_REG: Key = Key::instruction(1019);
pub const X86_64_PACKED_BIT_XOR_U64X2: Key = Key::instruction(1016);
pub const X86_64_PACKED_CLMUL_STEP_U64X2: Key = Key::instruction(1017);
pub const X86_64_PACKED_AES_ENCRYPT_ROUND: Key = Key::instruction(1500);
pub const X86_64_PACKED_AES_ENCRYPT_LAST_ROUND: Key = Key::instruction(1501);
pub const X86_64_PACKED_AES_DECRYPT_ROUND: Key = Key::instruction(1502);
pub const X86_64_PACKED_AES_DECRYPT_LAST_ROUND: Key = Key::instruction(1503);
pub const X86_64_PACKED_SHA256_MESSAGE1: Key = Key::instruction(1504);
pub const X86_64_PACKED_SHA256_MESSAGE2: Key = Key::instruction(1505);
pub const X86_64_PACKED_SHA256_ROUNDS2: Key = Key::instruction(1506);
pub const X86_64_PACKED_CLMUL_XOR_U64X2_REG: Key = Key::instruction(1055);
pub const X86_64_PACKED_CONCAT_U8X8_REG: Key = Key::instruction(1056);
pub const X86_64_PACKED_BIT_SELECT_I16X8_REG: Key = Key::instruction(1057);
pub const X86_64_PACKED_SHUFFLE_GENERAL_I16X8_REG: Key = Key::instruction(1058);
pub const X86_64_PACKED_CONCAT_U8X8: Key = Key::instruction(1059);
pub const X86_64_PACKED_DEINTERLEAVE3_U8X16: Key = Key::instruction(1060);
pub const X86_64_PACKED_INTERLEAVE3_U8X16: Key = Key::instruction(1061);
pub const X86_64_PACKED_DEINTERLEAVE4_U8X16: Key = Key::instruction(1062);
pub const X86_64_PACKED_INTERLEAVE4_U8X16: Key = Key::instruction(1063);
pub const X86_64_PACKED_INTERLEAVE4_U8X8: Key = Key::instruction(1064);
pub const X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS: Key = Key::instruction(1065);
pub const X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM: Key = Key::instruction(1066);
pub const X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS: Key = Key::instruction(1067);
pub const X86_64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM: Key = Key::instruction(1068);
pub const X86_64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM: Key = Key::instruction(1069);
pub const X86_64_PACKED_SUB_U8X16: Key = Key::instruction(1070);
pub const X86_64_PACKED_MIN_U8X16: Key = Key::instruction(1071);
pub const X86_64_PACKED_MAX_U8X16: Key = Key::instruction(1072);
pub const X86_64_PACKED_CMPEQ_U32X4: Key = Key::instruction(1073);
pub const X86_64_PACKED_CMPGT_I32X4: Key = Key::instruction(1074);
pub const X86_64_PACKED_SUB_U8X16_REG: Key = Key::instruction(1075);
pub const X86_64_PACKED_MIN_U8X16_REG: Key = Key::instruction(1076);
pub const X86_64_PACKED_MAX_U8X16_REG: Key = Key::instruction(1077);
pub const X86_64_PACKED_CMPEQ_U32X4_REG: Key = Key::instruction(1078);
pub const X86_64_PACKED_CMPGT_I32X4_REG: Key = Key::instruction(1079);
pub const X86_64_PACKED_DIV_F32X4: Key = Key::instruction(1080);
pub const X86_64_PACKED_ADD_F64X2: Key = Key::instruction(1081);
pub const X86_64_PACKED_SUB_F64X2: Key = Key::instruction(1082);
pub const X86_64_PACKED_MUL_F64X2: Key = Key::instruction(1083);
pub const X86_64_PACKED_DIV_F64X2: Key = Key::instruction(1084);
pub const X86_64_PACKED_DIV_F32X4_REG: Key = Key::instruction(1085);
pub const X86_64_PACKED_ADD_F64X2_REG: Key = Key::instruction(1086);
pub const X86_64_PACKED_SUB_F64X2_REG: Key = Key::instruction(1087);
pub const X86_64_PACKED_MUL_F64X2_REG: Key = Key::instruction(1088);
pub const X86_64_PACKED_DIV_F64X2_REG: Key = Key::instruction(1089);
pub const X86_64_PACKED_MUL_HIGH_I16X8: Key = Key::instruction(1090);
pub const X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8: Key = Key::instruction(1091);
pub const X86_64_PACKED_MUL_HIGH_I16X8_REG: Key = Key::instruction(1092);
pub const X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG: Key = Key::instruction(1093);
pub const X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X16_REG: Key = Key::instruction(1276);
pub const X86_64_PACKED_ADD_U64X2: Key = Key::instruction(1096);
pub const X86_64_PACKED_SUB_U64X2: Key = Key::instruction(1097);
pub const X86_64_PACKED_MAX_I16X8: Key = Key::instruction(1098);
pub const X86_64_PACKED_CMPEQ_I16X8: Key = Key::instruction(1099);
pub const X86_64_PACKED_ADD_U64X2_REG: Key = Key::instruction(1100);
pub const X86_64_PACKED_SUB_U64X2_REG: Key = Key::instruction(1101);
pub const X86_64_PACKED_MAX_I16X8_REG: Key = Key::instruction(1102);
pub const X86_64_PACKED_CMPEQ_I16X8_REG: Key = Key::instruction(1103);
pub const X86_64_PACKED_SATURATING_ADD_U8X16: Key = Key::instruction(1104);
pub const X86_64_PACKED_SATURATING_SUB_U8X16: Key = Key::instruction(1105);
pub const X86_64_PACKED_SATURATING_ADD_I8X16: Key = Key::instruction(1106);
pub const X86_64_PACKED_SATURATING_SUB_I8X16: Key = Key::instruction(1107);
pub const X86_64_PACKED_SATURATING_ADD_I16X8: Key = Key::instruction(1108);
pub const X86_64_PACKED_SATURATING_SUB_I16X8: Key = Key::instruction(1109);
pub const X86_64_PACKED_SATURATING_ADD_U16X8: Key = Key::instruction(1110);
pub const X86_64_PACKED_SATURATING_SUB_U16X8: Key = Key::instruction(1111);
pub const X86_64_PACKED_SATURATING_ADD_U8X16_REG: Key = Key::instruction(1112);
pub const X86_64_PACKED_SATURATING_SUB_U8X16_REG: Key = Key::instruction(1113);
pub const X86_64_PACKED_SATURATING_ADD_I8X16_REG: Key = Key::instruction(1114);
pub const X86_64_PACKED_SATURATING_SUB_I8X16_REG: Key = Key::instruction(1115);
pub const X86_64_PACKED_SATURATING_ADD_I16X8_REG: Key = Key::instruction(1116);
pub const X86_64_PACKED_SATURATING_SUB_I16X8_REG: Key = Key::instruction(1117);
pub const X86_64_PACKED_SATURATING_ADD_U16X8_REG: Key = Key::instruction(1118);
pub const X86_64_PACKED_SATURATING_SUB_U16X8_REG: Key = Key::instruction(1119);
pub const X86_64_PACKED_MIN_I8X16: Key = Key::instruction(1120);
pub const X86_64_PACKED_MAX_I8X16: Key = Key::instruction(1121);
pub const X86_64_PACKED_MIN_U16X8: Key = Key::instruction(1122);
pub const X86_64_PACKED_MAX_U16X8: Key = Key::instruction(1123);
pub const X86_64_PACKED_MIN_I32X4: Key = Key::instruction(1124);
pub const X86_64_PACKED_MAX_I32X4: Key = Key::instruction(1125);
pub const X86_64_PACKED_MIN_U32X4: Key = Key::instruction(1126);
pub const X86_64_PACKED_MAX_U32X4: Key = Key::instruction(1127);
pub const X86_64_PACKED_MIN_I8X16_REG: Key = Key::instruction(1128);
pub const X86_64_PACKED_MAX_I8X16_REG: Key = Key::instruction(1129);
pub const X86_64_PACKED_MIN_U16X8_REG: Key = Key::instruction(1130);
pub const X86_64_PACKED_MAX_U16X8_REG: Key = Key::instruction(1131);
pub const X86_64_PACKED_MIN_I32X4_REG: Key = Key::instruction(1132);
pub const X86_64_PACKED_MAX_I32X4_REG: Key = Key::instruction(1133);
pub const X86_64_PACKED_MIN_U32X4_REG: Key = Key::instruction(1134);
pub const X86_64_PACKED_MAX_U32X4_REG: Key = Key::instruction(1135);
pub const X86_64_PACKED_AVG_U8X16: Key = Key::instruction(1137);
pub const X86_64_PACKED_AVG_U16X8: Key = Key::instruction(1138);
pub const X86_64_PACKED_MUL_HIGH_U16X8: Key = Key::instruction(1139);
pub const X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4: Key = Key::instruction(1140);
pub const X86_64_PACKED_CMPEQ_U64X2: Key = Key::instruction(1141);
pub const X86_64_PACKED_CMPGT_I64X2: Key = Key::instruction(1142);
pub const X86_64_PACKED_AVG_U8X16_REG: Key = Key::instruction(1143);
pub const X86_64_PACKED_AVG_U16X8_REG: Key = Key::instruction(1144);
pub const X86_64_PACKED_MUL_HIGH_U16X8_REG: Key = Key::instruction(1145);
pub const X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG: Key = Key::instruction(1146);
pub const X86_64_PACKED_CMPEQ_U64X2_REG: Key = Key::instruction(1147);
pub const X86_64_PACKED_CMPGT_I64X2_REG: Key = Key::instruction(1148);
pub const X86_64_PACKED_SQRT_F32X4: Key = Key::instruction(1149);
pub const X86_64_PACKED_SQRT_F64X2: Key = Key::instruction(1150);
pub const X86_64_PACKED_SQRT_F32X4_REG: Key = Key::instruction(1151);
pub const X86_64_PACKED_SQRT_F64X2_REG: Key = Key::instruction(1152);
pub const X86_64_PACKED_SHIFT_LEFT_I16X8: Key = Key::instruction(1153);
pub const X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8: Key = Key::instruction(1154);
pub const X86_64_PACKED_SHIFT_LEFT_U64X2: Key = Key::instruction(1155);
pub const X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2: Key = Key::instruction(1156);
pub const X86_64_PACKED_SHIFT_LEFT_I16X8_REG: Key = Key::instruction(1157);
pub const X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG: Key = Key::instruction(1158);
pub const X86_64_PACKED_SHIFT_LEFT_U64X2_REG: Key = Key::instruction(1159);
pub const X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG: Key = Key::instruction(1160);
pub const X86_64_PACKED_CMPEQ_F32X4: Key = Key::instruction(1161);
pub const X86_64_PACKED_CMPLT_F32X4: Key = Key::instruction(1162);
pub const X86_64_PACKED_CMPLE_F32X4: Key = Key::instruction(1163);
pub const X86_64_PACKED_CMPEQ_F64X2: Key = Key::instruction(1164);
pub const X86_64_PACKED_CMPLT_F64X2: Key = Key::instruction(1165);
pub const X86_64_PACKED_CMPLE_F64X2: Key = Key::instruction(1166);
pub const X86_64_PACKED_CMPEQ_F32X4_REG: Key = Key::instruction(1167);
pub const X86_64_PACKED_CMPLT_F32X4_REG: Key = Key::instruction(1168);
pub const X86_64_PACKED_CMPLE_F32X4_REG: Key = Key::instruction(1169);
pub const X86_64_PACKED_CMPEQ_F64X2_REG: Key = Key::instruction(1170);
pub const X86_64_PACKED_CMPLT_F64X2_REG: Key = Key::instruction(1171);
pub const X86_64_PACKED_CMPLE_F64X2_REG: Key = Key::instruction(1172);
pub const X86_64_PACKED_FMA_F64X2: Key = Key::instruction(1173);
pub const X86_64_PACKED_ABS_I8X16: Key = Key::instruction(1174);
pub const X86_64_PACKED_ABS_I32X4: Key = Key::instruction(1175);
pub const X86_64_PACKED_FMA_F64X2_REG: Key = Key::instruction(1176);
pub const X86_64_PACKED_ABS_I8X16_REG: Key = Key::instruction(1177);
pub const X86_64_PACKED_ABS_I32X4_REG: Key = Key::instruction(1178);
pub const X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16: Key = Key::instruction(1180);
pub const X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16: Key = Key::instruction(1181);
pub const X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG: Key = Key::instruction(1182);
pub const X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG: Key = Key::instruction(1183);
pub const X86_64_PACKED_CONVERT_I32X4_TO_F32X4: Key = Key::instruction(1184);
pub const X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING: Key = Key::instruction(1185);
pub const X86_64_PACKED_CONVERT_I32X4_TO_F32X4_REG: Key = Key::instruction(1186);
pub const X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG: Key = Key::instruction(1187);
pub const X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16: Key = Key::instruction(1188);
pub const X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG: Key = Key::instruction(1189);
pub const X86_64_PACKED_SHUFFLE_U32X4: Key = Key::instruction(1190);
pub const X86_64_PACKED_SHUFFLE_U32X4_REG: Key = Key::instruction(1191);
pub const X86_64_PACKED_MIN_F32X4: Key = Key::instruction(1192);
pub const X86_64_PACKED_MAX_F32X4: Key = Key::instruction(1193);
pub const X86_64_PACKED_MIN_F64X2: Key = Key::instruction(1194);
pub const X86_64_PACKED_MAX_F64X2: Key = Key::instruction(1195);
pub const X86_64_PACKED_MIN_F32X4_REG: Key = Key::instruction(1196);
pub const X86_64_PACKED_MAX_F32X4_REG: Key = Key::instruction(1197);
pub const X86_64_PACKED_MIN_F64X2_REG: Key = Key::instruction(1198);
pub const X86_64_PACKED_MAX_F64X2_REG: Key = Key::instruction(1199);
pub const X86_64_PACKED_TABLE_LOOKUP_2_U8X16: Key = Key::instruction(1200);
pub const X86_64_PACKED_TABLE_LOOKUP_2_U8X16_REG: Key = Key::instruction(1201);
pub const X86_64_PACKED_NEG_F32X4: Key = Key::instruction(1202);
pub const X86_64_PACKED_BIT_SELECT_F32X4: Key = Key::instruction(1203);
pub const X86_64_PACKED_NEG_F32X4_REG: Key = Key::instruction(1204);
pub const X86_64_PACKED_BIT_SELECT_F32X4_REG: Key = Key::instruction(1205);
pub const X86_64_PACKED_BIT_XOR_U32X4: Key = Key::instruction(980);
pub const X86_64_PACKED_BIT_OR_U32X4: Key = Key::instruction(981);
pub const X86_64_PACKED_SHIFT_LEFT_U32X4_REG: Key = Key::instruction(982);
pub const X86_64_PACKED_SHIFT_RIGHT_I32X4_REG: Key = Key::instruction(1025);
pub const X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG: Key = Key::instruction(983);
pub const X86_64_PACKED_BIT_AND_U32X4_REG: Key = Key::instruction(984);
pub const X86_64_PACKED_BIT_ANDNOT_U32X4_REG: Key = Key::instruction(985);
pub const X86_64_PACKED_BIT_XOR_U32X4_REG: Key = Key::instruction(986);
pub const X86_64_PACKED_BIT_OR_U32X4_REG: Key = Key::instruction(987);
pub const X86_64_PACKED_ADD_U32X4: Key = Key::instruction(988);
pub const X86_64_PACKED_ADD_U32X4_REG: Key = Key::instruction(989);
pub const X86_64_PACKED_COPY_128_REG: Key = Key::instruction(990);
pub const X86_64_STREAMING_COPY: Key = Key::instruction(1904);
pub const X86_64_COPY_BYTES: Key = Key::instruction(736);
pub const X86_64_VECTOR_COPY_BYTES: Key = Key::instruction(1905);

pub const X86_64_LOAD_ENCODED_SCALAR: Key = Key::instruction(758);
pub const X86_64_STORE_ENCODED_SCALAR: Key = Key::instruction(759);

pub const X86_64_SCAN_BYTE_SEQUENCE: Key = Key::instruction(755);

pub const X86_64_COMPARE_BYTE_SEQUENCES: Key = Key::instruction(756);

pub const X86_64_ZERO_BYTES: Key = Key::instruction(757);
pub const X86_64_VECTOR_ZERO_BYTES: Key = Key::instruction(1906);

pub const X86_64_STORE: Key = Key::instruction(705);

pub const X86_64_ADDRESS_OFFSET: Key = Key::instruction(706);

pub const X86_64_STORE64: Key = Key::instruction(701);

pub const X86_64_FRAME_ADDRESS: Key = Key::instruction(702);

pub const X86_64_LOAD8_FRAME: Key = Key::instruction(1240);
pub const X86_64_LOAD16_FRAME: Key = Key::instruction(1241);
pub const X86_64_LOAD32_FRAME: Key = Key::instruction(1242);
pub const X86_64_LOAD64_FRAME: Key = Key::instruction(1243);
pub const X86_64_STORE8_FRAME: Key = Key::instruction(1244);
pub const X86_64_STORE16_FRAME: Key = Key::instruction(1245);
pub const X86_64_STORE32_FRAME: Key = Key::instruction(1246);
pub const X86_64_PACKED_LOAD_256_FRAME: Key = Key::instruction(2614);
pub const X86_64_PACKED_STORE_256_FRAME: Key = Key::instruction(2615);
pub const X86_64_PACKED_LOAD_512_FRAME: Key = Key::instruction(2616);
pub const X86_64_PACKED_STORE_512_FRAME: Key = Key::instruction(2617);
pub const X86_64_PACKED_LOAD_128_FRAME: Key = Key::instruction(1247);
pub const X86_64_PACKED_STORE_128_FRAME: Key = Key::instruction(1248);
pub const X86_64_LOAD_FLOAT64_FRAME: Key = Key::instruction(1268);
pub const X86_64_STORE_FLOAT64_FRAME: Key = Key::instruction(1269);
pub const X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4: Key = Key::instruction(1270);
pub const X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG: Key = Key::instruction(1271);
pub const X86_64_PACKED_REDUCE_INT_REG: Key = Key::instruction(1272);
pub const X86_64_PACKED_SHIFT_LANES_I16X8_REG: Key = Key::instruction(1273);
pub const X86_64_PACKED_BINARY_128_TIED_LEFT_REG: Key = Key::instruction(2609);
pub const X86_64_PACKED_NARROW_I32X4_TO_I16X4_WRAPPING_REG: Key = Key::instruction(2610);
pub const X86_64_PACKED_EXTRACT_128_OF_256_REG: Key = Key::instruction(1274);
pub const X86_64_PACKED_ROUNDING_SHIFT_RIGHT_NARROW_I32X4_PAIR_TO_I16X8_REG: Key =
    Key::instruction(1275);
pub const X86_64_LOAD_INDEXED: Key = Key::instruction(1249);
pub const X86_64_STORE_INDEXED: Key = Key::instruction(1250);
pub const X86_64_COMPARE_MEM_I64: Key = Key::instruction(1251);
pub const X86_64_COMPARE_MEM_I64_IMMEDIATE: Key = Key::instruction(1252);
pub const X86_64_ADD_MEM_I64: Key = Key::instruction(1253);

pub const X86_64_BYTE_LITERAL_IMAGE_ADDRESS: Key = Key::instruction(791);

pub const X86_64_LINUX_SYSTEM_CALL: Key = Key::system_call(0);

pub const X86_64_INLINE_ASSEMBLY_DEFAULT: Key = Key::inline_assembly(0);

pub const X86_64_MATERIALIZE_BOOLEAN: Key = Key::instruction(732);
pub const X86_64_SELECT_I64: Key = Key::instruction(1256);
pub const X86_64_PACKED_LOAD32_INDEXED: Key = Key::instruction(1257);
pub const X86_64_PACKED_STORE32_INDEXED: Key = Key::instruction(1258);
pub const X86_64_PACKED_SANITIZE_TBL_INDICES_U8X16_REG: Key = Key::instruction(1259);
pub const X86_64_PACKED_TBL_U8X16_RAW_REG: Key = Key::instruction(1260);
pub const X86_64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE: Key = Key::instruction(1261);
pub const X86_64_SCALAR_FLOAT_COMPARE_FLAGS: Key = Key::instruction(1262);

pub const X86_64_MATERIALIZE_I64: Key = Key::instruction(0);

pub const X86_64_COPY_I64: Key = Key::instruction(1);
pub const X86_64_COPY_FLOAT64: Key = Key::instruction(1179);
pub const X86_64_EXTEND_INTEGER_WORD: Key = Key::instruction(848);

pub const X86_64_COMPARE_I64_ZERO: Key = Key::instruction(2);

pub const X86_64_CONDITIONAL_BRANCH: Key = Key::instruction(3);

pub const X86_64_ADD_I64: Key = Key::instruction(4);

pub const X86_64_ADD_I64_IMMEDIATE: Key = Key::instruction(5);

pub const X86_64_SATURATING_SUBTRACT_UNSIGNED: Key = Key::instruction(54);

pub const X86_64_SATURATING_ADD_U64: Key = Key::instruction(55);

pub const X86_64_DIVIDE_U64: Key = Key::instruction(56);

pub const X86_64_REMAINDER_I64: Key = Key::instruction(57);

pub const X86_64_SATURATING_ADD_CLAMPED: Key = Key::instruction(58);

pub const X86_64_SATURATING_SUBTRACT_CLAMPED: Key = Key::instruction(59);

pub const X86_64_SATURATING_DIVIDE_SIGNED: Key = Key::instruction(60);

pub const X86_64_SATURATING_MULTIPLY_CLAMPED: Key = Key::instruction(65);

pub const X86_64_SATURATING_MULTIPLY_U64: Key = Key::instruction(66);

pub const X86_64_TRAPPING_BINARY: Key = Key::instruction(67);

pub const X86_64_TRAPPING_FIXED_PAIR: Key = Key::instruction(68);

pub const X86_64_TRAPPING_SHIFT: Key = Key::instruction(69);

pub const X86_64_TRAPPING_CONVERT: Key = Key::instruction(70);

pub const X86_64_PORT_REGISTER_READ: Key = Key::instruction(803);

pub const X86_64_PORT_REGISTER_WRITE: Key = Key::instruction(804);

pub const X86_64_MODEL_SPECIFIC_READ: Key = Key::instruction(805);

pub const X86_64_MODEL_SPECIFIC_WRITE: Key = Key::instruction(806);

pub const X86_64_PROCESSOR_HALT: Key = Key::instruction(807);

pub const X86_64_INTERRUPT_CONTROL: Key = Key::instruction(808);

pub const X86_64_PORT_WRITE: Key = Key::instruction(802);

pub const X86_64_PREFETCH_READ: Key = Key::instruction(1903);
pub const X86_64_CPU_PAUSE: Key = Key::instruction(1902);
pub const X86_64_MEMORY_FENCE: Key = Key::instruction(809);

pub const X86_64_ATOMIC_FENCE: Key = Key::instruction(801);
pub const X86_64_ATOMIC_LOAD: Key = Key::instruction(71);

pub const X86_64_ATOMIC_STORE: Key = Key::instruction(72);

pub const X86_64_ATOMIC_UPDATE: Key = Key::instruction(73);

pub const X86_64_ATOMIC_BITWISE_UPDATE: Key = Key::instruction(747);

pub const X86_64_ATOMIC_COMPARE_EXCHANGE: Key = Key::instruction(74);

pub const X86_64_ATOMIC_COMPARE_EXCHANGE_ONCE: Key = Key::instruction(810);
pub const X86_64_ATOMIC_COMPARE_EXCHANGE_WIDE: register_model::RegisterConstraintKey =
    register_model::RegisterConstraintKey::instruction(1998);

pub const X86_64_MULTIPLY_I64: Key = Key::instruction(61);

pub const X86_64_DIVIDE_I64: Key = Key::instruction(62);

pub const X86_64_REMAINDER_U64: Key = Key::instruction(63);

pub const X86_64_SHIFT_I64: Key = Key::instruction(64);

pub const X86_64_SUBTRACT_I64: Key = Key::instruction(6);

pub const X86_64_SUBTRACT_I64_IMMEDIATE: Key = Key::instruction(7);

pub const X86_64_COMPARE_I64: Key = Key::instruction(8);

pub const X86_64_COMPARE_I64_IMMEDIATE: Key = Key::instruction(10);

pub const X86_64_JUMP: Key = Key::instruction(9);

// @Volatile: every key listed here must have a matching row emitted by
// `constraint_catalog.rs` or `packed_constraints.rs`, or catalog validation fails.
pub const X86_64_ORDINARY_REGISTER_CONSTRAINTS: [Key; 460] = [
    X86_64_PACKED_CLMUL_XOR_U64X2_REG,
    X86_64_PACKED_CONCAT_U8X8_REG,
    X86_64_PACKED_BIT_SELECT_I16X8_REG,
    X86_64_PACKED_SHUFFLE_GENERAL_I16X8_REG,
    X86_64_PACKED_CONCAT_U8X8,
    X86_64_PACKED_DEINTERLEAVE3_U8X16,
    X86_64_PACKED_INTERLEAVE3_U8X16,
    X86_64_PACKED_DEINTERLEAVE4_U8X16,
    X86_64_PACKED_INTERLEAVE4_U8X16,
    X86_64_PACKED_INTERLEAVE4_U8X8,
    X86_64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS,
    X86_64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
    X86_64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS,
    X86_64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
    X86_64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
    X86_64_PACKED_ADD_I16X8,
    X86_64_PACKED_SUB_I16X8,
    X86_64_PACKED_MUL_I16X8,
    X86_64_PACKED_SHUFFLE_I16X8,
    X86_64_PACKED_SHUFFLE_GENERAL_I16X8,
    X86_64_PACKED_SHIFT_RIGHT_I16X8,
    X86_64_PACKED_WIDEN_U8X8_TO_I16X8,
    X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
    X86_64_PACKED_LOAD_I16X4_ZERO_EXTEND,
    X86_64_PACKED_WIDEN_U8X4_TO_I16X8,
    X86_64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING,
    X86_64_PACKED_LOAD_128,
    X86_64_PACKED_STORE_128,
    X86_64_PACKED_LOAD_64_ZERO_EXTEND,
    X86_64_PACKED_STORE_64,
    X86_64_PACKED_LOAD_32_ZERO_EXTEND,
    X86_64_PACKED_STORE_32,
    X86_64_PACKED_MATERIALIZE_ZERO,
    X86_64_PACKED_FROM_GPR64_ZERO_EXTEND,
    X86_64_PACKED_BROADCAST_GPR,
    X86_64_PACKED_TO_GPR64,
    X86_64_PACKED_HIGH_TO_GPR64,
    X86_64_PACKED_MOVEMASK_U8X16_REG,
    X86_64_PACKED_MOVEMASK_U8X32_REG,
    X86_64_COUNT_ONES_U64,
    X86_64_COUNT_ONES_U32,
    X86_64_PACKED_MOVEMASK_U32X4_REG,
    X86_64_PACKED_MOVEMASK_U64X2_REG,
    X86_64_PACKED_FROM_GPR64_PAIR,
    X86_64_PACKED_ADD_I16X8_REG,
    X86_64_PACKED_SUB_I16X8_REG,
    X86_64_PACKED_MUL_I16X8_REG,
    X86_64_PACKED_SHIFT_RIGHT_I16X8_REG,
    X86_64_PACKED_SHUFFLE_I16X8_REG,
    X86_64_PACKED_WIDEN_U8X8_TO_I16X8_REG,
    X86_64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
    X86_64_PACKED_ADD_U8X16,
    X86_64_PACKED_MIN_I16X8,
    X86_64_PACKED_CMPGT_I16X8,
    X86_64_PACKED_BIT_AND_I16X8,
    X86_64_PACKED_BIT_ANDNOT_I16X8,
    X86_64_PACKED_ABS_I16X8,
    X86_64_PACKED_SQRT_F32X4,
    X86_64_PACKED_SQRT_F64X2,
    X86_64_PACKED_SHIFT_LEFT_I16X8,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8,
    X86_64_PACKED_SHIFT_LEFT_U64X2,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2,
    X86_64_PACKED_ADD_U8X16_REG,
    X86_64_PACKED_MIN_I16X8_REG,
    X86_64_PACKED_CMPGT_I16X8_REG,
    X86_64_PACKED_BIT_AND_I16X8_REG,
    X86_64_PACKED_BIT_ANDNOT_I16X8_REG,
    X86_64_PACKED_ABS_I16X8_REG,
    X86_64_PACKED_SQRT_F32X4_REG,
    X86_64_PACKED_SQRT_F64X2_REG,
    X86_64_PACKED_SHIFT_LEFT_I16X8_REG,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG,
    X86_64_PACKED_SHIFT_LEFT_U64X2_REG,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG,
    X86_64_PACKED_CMPEQ_F32X4,
    X86_64_PACKED_CMPLT_F32X4,
    X86_64_PACKED_CMPLE_F32X4,
    X86_64_PACKED_CMPEQ_F64X2,
    X86_64_PACKED_CMPLT_F64X2,
    X86_64_PACKED_CMPLE_F64X2,
    X86_64_PACKED_CMPEQ_F32X4_REG,
    X86_64_PACKED_CMPLT_F32X4_REG,
    X86_64_PACKED_CMPLE_F32X4_REG,
    X86_64_PACKED_CMPEQ_F64X2_REG,
    X86_64_PACKED_CMPLT_F64X2_REG,
    X86_64_PACKED_CMPLE_F64X2_REG,
    X86_64_PACKED_FMA_F64X2,
    X86_64_PACKED_ABS_I8X16,
    X86_64_PACKED_ABS_I32X4,
    X86_64_PACKED_FMA_F64X2_REG,
    X86_64_PACKED_ABS_I8X16_REG,
    X86_64_PACKED_ABS_I32X4_REG,
    X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16,
    X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16,
    X86_64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG,
    X86_64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG,
    X86_64_PACKED_CONVERT_I32X4_TO_F32X4,
    X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING,
    X86_64_PACKED_CONVERT_I32X4_TO_F32X4_REG,
    X86_64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG,
    X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16,
    X86_64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG,
    X86_64_PACKED_SHUFFLE_U32X4,
    X86_64_PACKED_SHUFFLE_U32X4_REG,
    X86_64_PACKED_MIN_F32X4,
    X86_64_PACKED_MAX_F32X4,
    X86_64_PACKED_MIN_F64X2,
    X86_64_PACKED_MAX_F64X2,
    X86_64_PACKED_MIN_F32X4_REG,
    X86_64_PACKED_MAX_F32X4_REG,
    X86_64_PACKED_MIN_F64X2_REG,
    X86_64_PACKED_MAX_F64X2_REG,
    X86_64_PACKED_TABLE_LOOKUP_2_U8X16,
    X86_64_PACKED_TABLE_LOOKUP_2_U8X16_REG,
    X86_64_PACKED_NEG_F32X4,
    X86_64_PACKED_BIT_SELECT_F32X4,
    X86_64_PACKED_NEG_F32X4_REG,
    X86_64_PACKED_BIT_SELECT_F32X4_REG,
    X86_64_PACKED_ADD_F32X4,
    X86_64_PACKED_ADD_F32X16,
    X86_64_PACKED_SUB_F32X4,
    X86_64_PACKED_MUL_F32X4,
    X86_64_PACKED_MUL_F32X16,
    X86_64_PACKED_FMA_F32X4,
    X86_64_PACKED_USDOT_ADD_U8_I8X64_TO_I32X16,
    X86_64_PACKED_FMA_F32X16,
    X86_64_PACKED_ADD_F32X4_REG,
    X86_64_SCALAR_FLOAT_BINARY_REG,
    X86_64_SCALAR_FLOAT_UNARY_REG,
    X86_64_SCALAR_FLOAT_COMPARE_REG,
    X86_64_COPY_FLOAT64,
    X86_64_VZEROUPPER,
    X86_64_PACKED_LOAD_512,
    X86_64_PACKED_STORE_512,
    X86_64_PACKED_INSERT_HIGH_256_OF_512_REG,
    X86_64_PACKED_EXTRACT_256_OF_512_REG,
    X86_64_PACKED_WIDEN_U8X32_TO_I16X32_REG,
    X86_64_PACKED_COPY_512_REG,
    X86_64_PACKED_LOAD_256,
    X86_64_PACKED_STORE_256,
    X86_64_PACKED_LOAD_256_INDEXED,
    X86_64_PACKED_STORE_256_INDEXED,
    X86_64_PACKED_MATERIALIZE_ZERO_256,
    X86_64_PACKED_MATERIALIZE_ZERO_512,
    X86_64_PACKED_COPY_256_REG,
    X86_64_PACKED_SPLAT_F32X8_REG,
    X86_64_PACKED_ADD_F32X8_REG,
    X86_64_PACKED_SUB_F32X8_REG,
    X86_64_PACKED_MUL_F32X8_REG,
    X86_64_PACKED_FMA_F32X8_REG,
    X86_64_PACKED_SDOT_ADD_I8X32_TO_I32X8_REG,
    X86_64_PACKED_USDOT_ADD_U8_I8X32_TO_I32X8_REG,
    X86_64_PACKED_AVX_VNNI_DOT_ADD_U8_I8X32_REG,
    X86_64_PACKED_CONVERT_F16X8_TO_F32X8_REG,
    X86_64_PACKED_CONVERT_F32X8_TO_F16X8_REG,
    X86_64_PACKED_HSUM_F32X8_TO_F32_REG,
    X86_64_PACKED_BINARY_256_CLOBBER_YMM0_3_REG,
    X86_64_PACKED_UNARY_256_CLOBBER_YMM0_3_REG,
    X86_64_PACKED_INSERT_HIGH_128_OF_256_REG,
    X86_64_PACKED_SUB_F32X4_REG,
    X86_64_PACKED_MUL_F32X4_REG,
    X86_64_PACKED_FMA_F32X4_REG,
    X86_64_PACKED_MUL_ADD_I16X8_REG,
    X86_64_PACKED_WIDEN_I16X4_TO_I32X4,
    X86_64_PACKED_WIDEN_I16X4_TO_I32X4_REG,
    X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4,
    X86_64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
    X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4,
    X86_64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
    X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8,
    X86_64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
    X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
    X86_64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
    X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
    X86_64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
    X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
    X86_64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
    X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4,
    X86_64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
    X86_64_PACKED_MUL_I32X4,
    X86_64_PACKED_SUB_I32X4,
    X86_64_PACKED_MUL_I32X4_REG,
    X86_64_PACKED_SUB_I32X4_REG,
    X86_64_PACKED_UDOT_U8X16_TO_U32X4,
    X86_64_PACKED_UDOT_U8X16_TO_U32X4_REG,
    X86_64_PACKED_TBL_U8X16,
    X86_64_PACKED_TBL_U8X16_REG,
    X86_64_PACKED_CMPEQ_U8X16,
    X86_64_PACKED_CMPGT_I8X16,
    X86_64_PACKED_BIT_AND_U8X16,
    X86_64_PACKED_MOVEMASK_U8X16,
    X86_64_PACKED_MOVEMASK_U32X4,
    X86_64_PACKED_MOVEMASK_U64X2,
    X86_64_PACKED_CMPEQ_U8X16_REG,
    X86_64_PACKED_CMPGT_I8X16_REG,
    X86_64_PACKED_BIT_AND_U8X16_REG,
    X86_64_PACKED_SHIFT_LEFT_U32X4,
    X86_64_PACKED_SHIFT_RIGHT_I32X4,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4,
    X86_64_PACKED_BIT_AND_U32X4,
    X86_64_PACKED_BIT_ANDNOT_U32X4,
    X86_64_PACKED_BIT_XOR_U64X2,
    X86_64_PACKED_CLMUL_STEP_U64X2,
    X86_64_PACKED_AES_ENCRYPT_ROUND,
    X86_64_PACKED_AES_ENCRYPT_LAST_ROUND,
    X86_64_PACKED_AES_DECRYPT_ROUND,
    X86_64_PACKED_AES_DECRYPT_LAST_ROUND,
    X86_64_PACKED_SHA256_MESSAGE1,
    X86_64_PACKED_SHA256_MESSAGE2,
    X86_64_PACKED_SHA256_ROUNDS2,
    X86_64_PACKED_CLMUL_STEP_U64X2_REG,
    X86_64_PACKED_BIT_XOR_U64X2_REG,
    X86_64_PACKED_BIT_XOR_U32X4,
    X86_64_PACKED_ABS_DIFF_I16X8,
    X86_64_PACKED_BIT_OR_U8X16,
    X86_64_PACKED_BIT_OR_U32X4,
    X86_64_PACKED_SHIFT_LEFT_U32X4_REG,
    X86_64_PACKED_SHIFT_RIGHT_I32X4_REG,
    X86_64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
    X86_64_PACKED_BIT_AND_U32X4_REG,
    X86_64_PACKED_BIT_ANDNOT_U32X4_REG,
    X86_64_PACKED_BIT_XOR_U32X4_REG,
    X86_64_PACKED_ABS_DIFF_I16X8_REG,
    X86_64_PACKED_BIT_OR_U8X16_REG,
    X86_64_PACKED_BIT_OR_U32X4_REG,
    X86_64_PACKED_ADD_U32X4,
    X86_64_PACKED_ADD_U32X4_REG,
    X86_64_PACKED_COPY_128_REG,
    X86_64_PACKED_SUB_U8X16,
    X86_64_PACKED_MIN_U8X16,
    X86_64_PACKED_MAX_U8X16,
    X86_64_PACKED_CMPEQ_U32X4,
    X86_64_PACKED_CMPGT_I32X4,
    X86_64_PACKED_SUB_U8X16_REG,
    X86_64_PACKED_MIN_U8X16_REG,
    X86_64_PACKED_MAX_U8X16_REG,
    X86_64_PACKED_CMPEQ_U32X4_REG,
    X86_64_PACKED_CMPGT_I32X4_REG,
    X86_64_PACKED_DIV_F32X4,
    X86_64_PACKED_ADD_F64X2,
    X86_64_PACKED_SUB_F64X2,
    X86_64_PACKED_MUL_F64X2,
    X86_64_PACKED_DIV_F64X2,
    X86_64_PACKED_DIV_F32X4_REG,
    X86_64_PACKED_ADD_F64X2_REG,
    X86_64_PACKED_SUB_F64X2_REG,
    X86_64_PACKED_MUL_F64X2_REG,
    X86_64_PACKED_DIV_F64X2_REG,
    X86_64_PACKED_MUL_HIGH_I16X8,
    X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8,
    X86_64_PACKED_MUL_HIGH_I16X8_REG,
    X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
    X86_64_PACKED_MUL_HIGH_ROUND_SCALE_I16X16_REG,
    X86_64_PACKED_ADD_U64X2,
    X86_64_PACKED_SUB_U64X2,
    X86_64_PACKED_MAX_I16X8,
    X86_64_PACKED_CMPEQ_I16X8,
    X86_64_PACKED_ADD_U64X2_REG,
    X86_64_PACKED_SUB_U64X2_REG,
    X86_64_PACKED_MAX_I16X8_REG,
    X86_64_PACKED_CMPEQ_I16X8_REG,
    X86_64_PACKED_SATURATING_ADD_U8X16,
    X86_64_PACKED_SATURATING_SUB_U8X16,
    X86_64_PACKED_SATURATING_ADD_I8X16,
    X86_64_PACKED_SATURATING_SUB_I8X16,
    X86_64_PACKED_SATURATING_ADD_I16X8,
    X86_64_PACKED_SATURATING_SUB_I16X8,
    X86_64_PACKED_SATURATING_ADD_U16X8,
    X86_64_PACKED_SATURATING_SUB_U16X8,
    X86_64_PACKED_SATURATING_ADD_U8X16_REG,
    X86_64_PACKED_SATURATING_SUB_U8X16_REG,
    X86_64_PACKED_SATURATING_ADD_I8X16_REG,
    X86_64_PACKED_SATURATING_SUB_I8X16_REG,
    X86_64_PACKED_SATURATING_ADD_I16X8_REG,
    X86_64_PACKED_SATURATING_SUB_I16X8_REG,
    X86_64_PACKED_SATURATING_ADD_U16X8_REG,
    X86_64_PACKED_SATURATING_SUB_U16X8_REG,
    X86_64_PACKED_MIN_I8X16,
    X86_64_PACKED_MAX_I8X16,
    X86_64_PACKED_MIN_U16X8,
    X86_64_PACKED_MAX_U16X8,
    X86_64_PACKED_MIN_I32X4,
    X86_64_PACKED_MAX_I32X4,
    X86_64_PACKED_MIN_U32X4,
    X86_64_PACKED_MAX_U32X4,
    X86_64_PACKED_MIN_I8X16_REG,
    X86_64_PACKED_MAX_I8X16_REG,
    X86_64_PACKED_MIN_U16X8_REG,
    X86_64_PACKED_MAX_U16X8_REG,
    X86_64_PACKED_MIN_I32X4_REG,
    X86_64_PACKED_MAX_I32X4_REG,
    X86_64_PACKED_MIN_U32X4_REG,
    X86_64_PACKED_MAX_U32X4_REG,
    X86_64_PACKED_AVG_U8X16,
    X86_64_PACKED_AVG_U16X8,
    X86_64_PACKED_MUL_HIGH_U16X8,
    X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4,
    X86_64_PACKED_CMPEQ_U64X2,
    X86_64_PACKED_CMPGT_I64X2,
    X86_64_PACKED_AVG_U8X16_REG,
    X86_64_PACKED_AVG_U16X8_REG,
    X86_64_PACKED_MUL_HIGH_U16X8_REG,
    X86_64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG,
    X86_64_PACKED_CMPEQ_U64X2_REG,
    X86_64_PACKED_CMPGT_I64X2_REG,
    X86_64_SYSTEM_V_CALL,
    X86_64_MICROSOFT_CALL,
    X86_64_SYSTEM_V_RETURN,
    X86_64_MICROSOFT_RETURN,
    X86_64_SYSTEM_V_RETURN_UNIT,
    X86_64_MICROSOFT_RETURN_UNIT,
    X86_64_LINUX_SYSTEM_CALL,
    X86_64_INLINE_ASSEMBLY_DEFAULT,
    X86_64_MATERIALIZE_I64,
    X86_64_COPY_I64,
    X86_64_EXTEND_INTEGER_WORD,
    X86_64_COMPARE_I64_ZERO,
    X86_64_CONDITIONAL_BRANCH,
    X86_64_ADD_I64,
    X86_64_ADD_I64_IMMEDIATE,
    X86_64_SUBTRACT_I64,
    X86_64_SUBTRACT_I64_IMMEDIATE,
    X86_64_COMPARE_I64,
    X86_64_JUMP,
    X86_64_COMPARE_I64_IMMEDIATE,
    X86_64_SATURATING_SUBTRACT_UNSIGNED,
    X86_64_SATURATING_ADD_U64,
    X86_64_DIVIDE_U64,
    X86_64_REMAINDER_I64,
    X86_64_SATURATING_ADD_CLAMPED,
    X86_64_SATURATING_SUBTRACT_CLAMPED,
    X86_64_SATURATING_DIVIDE_SIGNED,
    X86_64_MULTIPLY_I64,
    X86_64_DIVIDE_I64,
    X86_64_REMAINDER_U64,
    X86_64_SHIFT_I64,
    X86_64_SATURATING_MULTIPLY_CLAMPED,
    X86_64_SATURATING_MULTIPLY_U64,
    X86_64_TRAPPING_BINARY,
    X86_64_TRAPPING_FIXED_PAIR,
    X86_64_TRAPPING_SHIFT,
    X86_64_TRAPPING_CONVERT,
    X86_64_ATOMIC_LOAD,
    X86_64_ATOMIC_STORE,
    X86_64_ATOMIC_UPDATE,
    X86_64_ATOMIC_COMPARE_EXCHANGE,
    X86_64_ATOMIC_COMPARE_EXCHANGE_ONCE,
    X86_64_ATOMIC_COMPARE_EXCHANGE_WIDE,
    X86_64_LOAD64,
    X86_64_STORE64,
    X86_64_FRAME_ADDRESS,
    X86_64_LOAD8_FRAME,
    X86_64_LOAD16_FRAME,
    X86_64_LOAD32_FRAME,
    X86_64_LOAD64_FRAME,
    X86_64_STORE8_FRAME,
    X86_64_STORE16_FRAME,
    X86_64_STORE32_FRAME,
    X86_64_PACKED_LOAD_256_FRAME,
    X86_64_PACKED_STORE_256_FRAME,
    X86_64_PACKED_LOAD_512_FRAME,
    X86_64_PACKED_STORE_512_FRAME,
    X86_64_PACKED_LOAD_128_FRAME,
    X86_64_PACKED_STORE_128_FRAME,
    X86_64_LOAD_FLOAT64_FRAME,
    X86_64_STORE_FLOAT64_FRAME,
    X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4,
    X86_64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG,
    X86_64_PACKED_REDUCE_INT_REG,
    X86_64_PACKED_SHIFT_LANES_I16X8_REG,
    X86_64_PACKED_BINARY_128_TIED_LEFT_REG,
    X86_64_PACKED_NARROW_I32X4_TO_I16X4_WRAPPING_REG,
    X86_64_PACKED_EXTRACT_128_OF_256_REG,
    X86_64_PACKED_ROUNDING_SHIFT_RIGHT_NARROW_I32X4_PAIR_TO_I16X8_REG,
    X86_64_LOAD8_INDEXED,
    X86_64_SCALED_INDEXED_LOAD,
    X86_64_LOAD_INDEXED,
    X86_64_STORE_INDEXED,
    X86_64_COMPARE_MEM_I64,
    X86_64_COMPARE_MEM_I64_IMMEDIATE,
    X86_64_ADD_MEM_I64,
    X86_64_HOSTED_WRITE_BYTE_I32,
    X86_64_STORE,
    X86_64_ADDRESS_OFFSET,
    X86_64_FLOAT32_TO_BITS,
    X86_64_FLOAT64_TO_BITS,
    X86_64_BITS_TO_FLOAT32,
    X86_64_BITS_TO_FLOAT64,
    X86_64_LOAD32,
    X86_64_HOSTED_EXIT_PROCESS_I32,
    X86_64_LOAD8,
    X86_64_LOAD16,
    X86_64_MATERIALIZE_BOOLEAN,
    X86_64_SELECT_I64,
    X86_64_PACKED_LOAD32_INDEXED,
    X86_64_PACKED_STORE32_INDEXED,
    X86_64_PACKED_SANITIZE_TBL_INDICES_U8X16_REG,
    X86_64_PACKED_TBL_U8X16_RAW_REG,
    X86_64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE,
    X86_64_SCALAR_FLOAT_COMPARE_FLAGS,
    X86_64_COPY_BYTES,
    X86_64_ATOMIC_BITWISE_UPDATE,
    X86_64_SAVE_FLOATING_CONTROL,
    X86_64_RESTORE_FLOATING_CONTROL,
    X86_64_SCAN_BYTE_SEQUENCE,
    X86_64_COMPARE_BYTE_SEQUENCES,
    X86_64_ZERO_BYTES,
    X86_64_LOAD_ENCODED_SCALAR,
    X86_64_STORE_ENCODED_SCALAR,
    X86_64_CRASH,
    X86_64_PRIVILEGED_CRASH,
    X86_64_IEEE_FLOAT_ARITHMETIC,
    X86_64_IEEE_FLOAT_UNARY,
    X86_64_IEEE_FLOAT_TERNARY,
    X86_64_IEEE_FLOAT_CONVERSION_CONTROL,
    X86_64_FLOAT_RESULT_TRAPPING,
    X86_64_FLOAT_RESULT_SATURATING,
    X86_64_BYTE_LITERAL_IMAGE_ADDRESS,
    X86_64_IEEE_FLOAT_DIRECTED_BINARY,
    X86_64_IEEE_FLOAT_DIRECTED_UNARY,
    X86_64_MEMORY_FENCE,
    X86_64_ATOMIC_FENCE,
    X86_64_PORT_WRITE,
    X86_64_PORT_REGISTER_READ,
    X86_64_PORT_REGISTER_WRITE,
    X86_64_MODEL_SPECIFIC_READ,
    X86_64_MODEL_SPECIFIC_WRITE,
    X86_64_PROCESSOR_HALT,
    X86_64_SWAP_GS_BASE,
    X86_64_CPU_FEATURE_PROBE,
    X86_64_TIME_STAMP_COUNTER_READ,
    X86_64_SOFTWARE_INTERRUPT,
    X86_64_INTERRUPT_CONTROL,
    X86_64_ACCESSOR_READ,
    X86_64_ACCESSOR_WRITE,
    X86_64_FLAGS_SNAPSHOT,
    X86_64_GLOBAL_DESCRIPTOR_TABLE,
    X86_64_FX_STATE_SAVE,
    X86_64_FX_STATE_RESTORE,
    X86_64_PRIVILEGE_INTERRUPT_RETURN,
    X86_64_PRIVILEGE_INTERRUPT_RETURN_FULL_CONTEXT,
    X86_64_PRIVILEGE_SYSTEM_RETURN,
    X86_64_PRIVILEGE_SYSTEM_RETURN_FULL_CONTEXT,
    X86_64_TASK_REGISTER_ACTIVATE,
    X86_64_TASK_REGISTER_READ,
    X86_64_INSTALLED_INTERRUPT_CPU_CHECK,
    X86_64_INSTALLED_INTERRUPT_TASK_COMMIT,
    X86_64_INSTALLED_INTERRUPT_TABLE_PUBLICATION,
    X86_64_CODE_SEGMENT_RELOAD,
    X86_64_DATA_SEGMENT_RELOAD,
    X86_64_SEGMENT_SELECTOR_READ,
    X86_64_CONTROL_REGISTER_READ,
    X86_64_CONTROL_REGISTER_WRITE,
    X86_64_FLAGS_RESTORE,
    X86_64_CPU_PAUSE,
    X86_64_PREFETCH_READ,
    X86_64_STREAMING_COPY,
    X86_64_VECTOR_COPY_BYTES,
    X86_64_VECTOR_ZERO_BYTES,
];

pub fn x86_64_required_register_constraints() -> Vec<Key> {
    let mut required = X86_64_ORDINARY_REGISTER_CONSTRAINTS.to_vec();
    required.extend(super::call_keys::x86_64_system_v_register_call_keys());
    required.extend(super::call_keys::x86_64_microsoft_register_call_keys());
    required.extend(super::call_keys::x86_64_system_v_register_unit_call_keys());
    required.extend(super::call_keys::x86_64_microsoft_register_unit_call_keys());
    required.extend(super::call_keys::x86_64_system_v_aggregate_call_keys());
    required.extend(super::call_keys::x86_64_system_v_aggregate_return_keys());
    required.extend(super::call_keys::x86_64_microsoft_aggregate_call_keys());
    required.extend(super::call_keys::x86_64_microsoft_aggregate_return_keys());
    required.extend(super::call_keys::x86_64_system_v_normalized_foreign_call_keys());
    required.extend(super::call_keys::x86_64_microsoft_normalized_foreign_call_keys());
    required.extend(super::mixed_calls::x86_64_system_v_mixed_unit_call_keys());
    required.extend(super::mixed_calls::x86_64_microsoft_mixed_unit_call_keys());
    required.extend(super::mixed_aggregate_calls::x86_64_system_v_mixed_aggregate_call_keys());
    required.extend(super::mixed_aggregate_calls::x86_64_microsoft_mixed_aggregate_call_keys());
    for microsoft in [false, true] {
        required.extend(x86_64_float_scalar_call_keys(microsoft));
        required.extend(x86_64_float_scalar_return_keys(microsoft));
        required.extend(x86_64_indirect_aggregate_call_keys(microsoft));
    }
    required.extend(super::vector_calls::x86_64_system_v_vector128_aggregate_call_keys());
    required.push(super::vector_calls::x86_64_system_v_vector128_return_key());
    required.extend(super::system_calls::x86_64_linux_system_call_keys());
    required.extend([X86_64_LOAD_PACKED, X86_64_STORE_PACKED]);
    if !required.is_sorted() {
        required.sort_unstable();
    }
    required
}

pub const X86_64_ACCESSOR_READ: Key = Key::instruction(900);

pub const X86_64_ACCESSOR_WRITE: Key = Key::instruction(901);

pub const X86_64_FLAGS_SNAPSHOT: Key = Key::instruction(902);

pub const X86_64_FLAGS_RESTORE: Key = Key::instruction(905);

pub const X86_64_CONTROL_REGISTER_READ: Key = Key::instruction(903);

pub const X86_64_CONTROL_REGISTER_WRITE: Key = Key::instruction(904);

pub const X86_64_GLOBAL_DESCRIPTOR_TABLE: Key = Key::instruction(906);

pub const X86_64_TASK_REGISTER_ACTIVATE: Key = Key::instruction(907);
pub const X86_64_TASK_REGISTER_READ: Key = Key::instruction(908);

pub const X86_64_CODE_SEGMENT_RELOAD: Key = Key::instruction(909);
pub const X86_64_DATA_SEGMENT_RELOAD: Key = Key::instruction(910);
pub const X86_64_SEGMENT_SELECTOR_READ: Key = Key::instruction(911);

pub const X86_64_INSTALLED_INTERRUPT_CPU_CHECK: Key = Key::instruction(912);
pub const X86_64_INSTALLED_INTERRUPT_TASK_COMMIT: Key = Key::instruction(913);
pub const X86_64_INSTALLED_INTERRUPT_TABLE_PUBLICATION: Key = Key::instruction(914);
pub const X86_64_FX_STATE_SAVE: Key = Key::instruction(916);
pub const X86_64_FX_STATE_RESTORE: Key = Key::instruction(917);
pub const X86_64_PRIVILEGE_INTERRUPT_RETURN: Key = Key::instruction(918);
pub const X86_64_PRIVILEGE_SYSTEM_RETURN: Key = Key::instruction(919);
pub const X86_64_SWAP_GS_BASE: Key = Key::instruction(920);
pub const X86_64_PRIVILEGE_INTERRUPT_RETURN_FULL_CONTEXT: Key = Key::instruction(921);
pub const X86_64_PRIVILEGE_SYSTEM_RETURN_FULL_CONTEXT: Key = Key::instruction(922);
pub const X86_64_SOFTWARE_INTERRUPT: Key = Key::instruction(923);
pub const X86_64_CPU_FEATURE_PROBE: Key = Key::instruction(2100);
pub const X86_64_TIME_STAMP_COUNTER_READ: Key = Key::instruction(1136);
