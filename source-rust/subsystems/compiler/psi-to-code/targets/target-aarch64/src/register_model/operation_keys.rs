// Defines the stable AArch64 `RegisterConstraintKey` constants and the static
// base roster of required constraints.

use crate::register_model::{
    AARCH64_AAPCS64_CALL, AARCH64_AAPCS64_CALL_I64_PAIR_TO_I64, AARCH64_AAPCS64_RETURN,
    AARCH64_AAPCS64_RETURN_UNIT, AARCH64_DARWIN_CALL, AARCH64_DARWIN_RETURN,
    AARCH64_DARWIN_RETURN_UNIT,
};
use register_model::RegisterConstraintKey;

pub const AARCH64_PREFETCH_READ: RegisterConstraintKey = RegisterConstraintKey::instruction(1903);
pub const AARCH64_CPU_PAUSE: RegisterConstraintKey = RegisterConstraintKey::instruction(1902);
pub const AARCH64_MEMORY_FENCE: RegisterConstraintKey = RegisterConstraintKey::instruction(801);

pub const AARCH64_ATOMIC_FENCE: RegisterConstraintKey = RegisterConstraintKey::instruction(800);
pub const AARCH64_ATOMIC_LOAD: RegisterConstraintKey = RegisterConstraintKey::instruction(781);
pub const AARCH64_ATOMIC_STORE: RegisterConstraintKey = RegisterConstraintKey::instruction(782);
pub const AARCH64_ATOMIC_UPDATE: RegisterConstraintKey = RegisterConstraintKey::instruction(783);
pub const AARCH64_ATOMIC_COMPARE_EXCHANGE: RegisterConstraintKey =
    RegisterConstraintKey::instruction(784);

pub const AARCH64_ATOMIC_COMPARE_EXCHANGE_ONCE: RegisterConstraintKey =
    RegisterConstraintKey::instruction(810);
pub const AARCH64_ATOMIC_COMPARE_EXCHANGE_WIDE: register_model::RegisterConstraintKey =
    register_model::RegisterConstraintKey::instruction(1998);

pub const AARCH64_CRASH: RegisterConstraintKey = RegisterConstraintKey::instruction(780);

pub const AARCH64_SAVE_FLOATING_CONTROL: RegisterConstraintKey =
    RegisterConstraintKey::instruction(753);
pub const AARCH64_RESTORE_FLOATING_CONTROL: RegisterConstraintKey =
    RegisterConstraintKey::instruction(754);

pub const AARCH64_IEEE_FLOAT_ARITHMETIC: RegisterConstraintKey =
    RegisterConstraintKey::instruction(785);

pub const AARCH64_IEEE_FLOAT_UNARY: RegisterConstraintKey = RegisterConstraintKey::instruction(786);

pub const AARCH64_IEEE_FLOAT_TERNARY: RegisterConstraintKey =
    RegisterConstraintKey::instruction(787);

pub const AARCH64_FLOAT_RESULT_TRAPPING: RegisterConstraintKey =
    RegisterConstraintKey::instruction(788);
pub const AARCH64_FLOAT_RESULT_SATURATING: RegisterConstraintKey =
    RegisterConstraintKey::instruction(789);

pub const AARCH64_STREAMING_COPY: RegisterConstraintKey = RegisterConstraintKey::instruction(1904);
pub const AARCH64_COPY_BYTES: RegisterConstraintKey = RegisterConstraintKey::instruction(752);

pub const AARCH64_LOAD_ENCODED_SCALAR: RegisterConstraintKey =
    RegisterConstraintKey::instruction(797);
pub const AARCH64_STORE_ENCODED_SCALAR: RegisterConstraintKey =
    RegisterConstraintKey::instruction(798);

pub const AARCH64_SCAN_BYTE_SEQUENCE: RegisterConstraintKey =
    RegisterConstraintKey::instruction(794);

pub const AARCH64_COMPARE_BYTE_SEQUENCES: RegisterConstraintKey =
    RegisterConstraintKey::instruction(795);

pub const AARCH64_ZERO_BYTES: RegisterConstraintKey = RegisterConstraintKey::instruction(796);

pub const AARCH64_LOAD8: RegisterConstraintKey = RegisterConstraintKey::instruction(730);

pub const AARCH64_LOAD_PACKED: RegisterConstraintKey = RegisterConstraintKey::instruction(750);

pub const AARCH64_STORE_PACKED: RegisterConstraintKey = RegisterConstraintKey::instruction(751);

pub const AARCH64_LOAD16: RegisterConstraintKey = RegisterConstraintKey::instruction(731);

pub const AARCH64_LOAD32: RegisterConstraintKey = RegisterConstraintKey::instruction(714);

pub const AARCH64_FLOAT32_TO_BITS: RegisterConstraintKey = RegisterConstraintKey::instruction(710);

pub const AARCH64_FLOAT64_TO_BITS: RegisterConstraintKey = RegisterConstraintKey::instruction(711);

pub const AARCH64_BITS_TO_FLOAT32: RegisterConstraintKey = RegisterConstraintKey::instruction(712);

pub const AARCH64_BITS_TO_FLOAT64: RegisterConstraintKey = RegisterConstraintKey::instruction(713);

pub const AARCH64_LINUX_SYSTEM_CALL: RegisterConstraintKey = RegisterConstraintKey::system_call(0);

pub const AARCH64_INLINE_ASSEMBLY_DEFAULT: RegisterConstraintKey =
    RegisterConstraintKey::inline_assembly(0);

pub const AARCH64_MATERIALIZE_BOOLEAN: RegisterConstraintKey =
    RegisterConstraintKey::instruction(732);

pub const AARCH64_MATERIALIZE_I64: RegisterConstraintKey = RegisterConstraintKey::instruction(0);

pub const AARCH64_COPY_I64: RegisterConstraintKey = RegisterConstraintKey::instruction(1);
pub const AARCH64_EXTEND_INTEGER_WORD: RegisterConstraintKey =
    RegisterConstraintKey::instruction(848);

pub const AARCH64_COMPARE_I64_ZERO: RegisterConstraintKey = RegisterConstraintKey::instruction(2);

pub const AARCH64_CONDITIONAL_BRANCH: RegisterConstraintKey = RegisterConstraintKey::instruction(3);

pub const AARCH64_ADD_I64: RegisterConstraintKey = RegisterConstraintKey::instruction(4);

pub const AARCH64_ADD_I64_IMMEDIATE: RegisterConstraintKey = RegisterConstraintKey::instruction(5);

pub const AARCH64_SATURATING_SUBTRACT_UNSIGNED: RegisterConstraintKey =
    RegisterConstraintKey::instruction(54);

pub const AARCH64_SATURATING_ADD_U64: RegisterConstraintKey =
    RegisterConstraintKey::instruction(55);

pub const AARCH64_DIVIDE_U64: RegisterConstraintKey = RegisterConstraintKey::instruction(56);

pub const AARCH64_REMAINDER_I64: RegisterConstraintKey = RegisterConstraintKey::instruction(57);

pub const AARCH64_SATURATING_ADD_CLAMPED: RegisterConstraintKey =
    RegisterConstraintKey::instruction(58);

pub const AARCH64_SATURATING_SUBTRACT_CLAMPED: RegisterConstraintKey =
    RegisterConstraintKey::instruction(59);

pub const AARCH64_SATURATING_DIVIDE_SIGNED: RegisterConstraintKey =
    RegisterConstraintKey::instruction(60);

pub const AARCH64_SATURATING_MULTIPLY_CLAMPED: RegisterConstraintKey =
    RegisterConstraintKey::instruction(65);

pub const AARCH64_SATURATING_MULTIPLY_U64: RegisterConstraintKey =
    RegisterConstraintKey::instruction(66);

pub const AARCH64_TRAPPING_BINARY: RegisterConstraintKey = RegisterConstraintKey::instruction(67);

pub const AARCH64_TRAPPING_FIXED_PAIR: RegisterConstraintKey =
    RegisterConstraintKey::instruction(68);

pub const AARCH64_TRAPPING_SHIFT: RegisterConstraintKey = RegisterConstraintKey::instruction(69);

pub const AARCH64_TRAPPING_CONVERT: RegisterConstraintKey = RegisterConstraintKey::instruction(70);

pub const AARCH64_MULTIPLY_I64: RegisterConstraintKey = RegisterConstraintKey::instruction(61);

pub const AARCH64_DIVIDE_I64: RegisterConstraintKey = RegisterConstraintKey::instruction(62);

pub const AARCH64_REMAINDER_U64: RegisterConstraintKey = RegisterConstraintKey::instruction(63);

pub const AARCH64_SHIFT_I64: RegisterConstraintKey = RegisterConstraintKey::instruction(64);

pub const AARCH64_SUBTRACT_I64: RegisterConstraintKey = RegisterConstraintKey::instruction(6);

pub const AARCH64_SUBTRACT_I64_IMMEDIATE: RegisterConstraintKey =
    RegisterConstraintKey::instruction(7);

pub const AARCH64_COMPARE_I64: RegisterConstraintKey = RegisterConstraintKey::instruction(8);

pub const AARCH64_COMPARE_I64_IMMEDIATE: RegisterConstraintKey =
    RegisterConstraintKey::instruction(18);

pub const AARCH64_JUMP: RegisterConstraintKey = RegisterConstraintKey::instruction(9);

pub const AARCH64_HOSTED_EXIT_PROCESS_I32: RegisterConstraintKey =
    RegisterConstraintKey::instruction(715);

pub const AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32: RegisterConstraintKey =
    RegisterConstraintKey::instruction(716);

pub const AARCH64_HOSTED_WRITE_BYTE_I32: RegisterConstraintKey =
    RegisterConstraintKey::instruction(14);

pub const AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32: RegisterConstraintKey =
    RegisterConstraintKey::instruction(17);

pub const AARCH64_LOAD64: RegisterConstraintKey = RegisterConstraintKey::instruction(10);

pub const AARCH64_LOAD8_INDEXED: RegisterConstraintKey = RegisterConstraintKey::instruction(11);
pub const AARCH64_SCALED_INDEXED_LOAD: RegisterConstraintKey =
    RegisterConstraintKey::instruction(960);
pub const AARCH64_PACKED_ADD_I16X8: RegisterConstraintKey = RegisterConstraintKey::instruction(961);
pub const AARCH64_PACKED_SUB_I16X8: RegisterConstraintKey = RegisterConstraintKey::instruction(962);
pub const AARCH64_PACKED_WIDEN_U8X8_TO_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(963);
pub const AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING: RegisterConstraintKey =
    RegisterConstraintKey::instruction(964);
pub const AARCH64_PACKED_ADD_U8X16: RegisterConstraintKey = RegisterConstraintKey::instruction(965);
pub const AARCH64_PACKED_MIN_I16X8: RegisterConstraintKey = RegisterConstraintKey::instruction(966);
pub const AARCH64_PACKED_CMPGT_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(967);
pub const AARCH64_PACKED_BIT_AND_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(968);
pub const AARCH64_PACKED_BIT_ANDNOT_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(969);
pub const AARCH64_PACKED_ABS_I16X8: RegisterConstraintKey = RegisterConstraintKey::instruction(970);
pub const AARCH64_PACKED_SHIFT_RIGHT_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(971);
pub const AARCH64_PACKED_LOAD_I16X4_ZERO_EXTEND: RegisterConstraintKey =
    RegisterConstraintKey::instruction(972);
pub const AARCH64_PACKED_WIDEN_U8X4_TO_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(973);
pub const AARCH64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING: RegisterConstraintKey =
    RegisterConstraintKey::instruction(974);
pub const AARCH64_PACKED_SHUFFLE_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(975);
pub const AARCH64_PACKED_SHUFFLE_GENERAL_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(976);
pub const AARCH64_PACKED_LOAD_128: RegisterConstraintKey = RegisterConstraintKey::instruction(977);
pub const AARCH64_PACKED_STORE_128: RegisterConstraintKey = RegisterConstraintKey::instruction(978);
pub const AARCH64_PACKED_LOAD_64_ZERO_EXTEND: RegisterConstraintKey =
    RegisterConstraintKey::instruction(979);
pub const AARCH64_PACKED_STORE_64: RegisterConstraintKey = RegisterConstraintKey::instruction(980);
pub const AARCH64_PACKED_LOAD_32_ZERO_EXTEND: RegisterConstraintKey =
    RegisterConstraintKey::instruction(981);
pub const AARCH64_PACKED_STORE_32: RegisterConstraintKey = RegisterConstraintKey::instruction(982);
pub const AARCH64_PACKED_MATERIALIZE_ZERO: RegisterConstraintKey =
    RegisterConstraintKey::instruction(983);
pub const AARCH64_PACKED_FROM_GPR64_ZERO_EXTEND: RegisterConstraintKey =
    RegisterConstraintKey::instruction(984);
pub const AARCH64_PACKED_BROADCAST_GPR: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1242);
pub const AARCH64_PACKED_FROM_GPR64_PAIR: RegisterConstraintKey =
    RegisterConstraintKey::instruction(985);
pub const AARCH64_PACKED_ADD_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(986);
pub const AARCH64_PACKED_SUB_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(987);
pub const AARCH64_PACKED_SHIFT_RIGHT_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(988);
pub const AARCH64_PACKED_SHUFFLE_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(989);
pub const AARCH64_PACKED_WIDEN_U8X8_TO_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(990);
pub const AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(991);
pub const AARCH64_PACKED_ADD_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(992);
pub const AARCH64_PACKED_MIN_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(993);
pub const AARCH64_PACKED_CMPGT_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(994);
pub const AARCH64_PACKED_BIT_AND_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(995);
pub const AARCH64_PACKED_BIT_ANDNOT_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(996);
pub const AARCH64_PACKED_ABS_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(997);
pub const AARCH64_PACKED_ADD_U32X4: RegisterConstraintKey = RegisterConstraintKey::instruction(998);
pub const AARCH64_PACKED_UDOT_U8X16_TO_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(999);
pub const AARCH64_PACKED_BIT_XOR_U64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1000);
pub const AARCH64_PACKED_CLMUL_STEP_U64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1001);
pub const AARCH64_PACKED_ADD_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1002);
pub const AARCH64_PACKED_UDOT_U8X16_TO_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1003);
pub const AARCH64_PACKED_BIT_XOR_U64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1004);
pub const AARCH64_PACKED_CLMUL_STEP_U64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1005);
pub const AARCH64_PACKED_CLMUL_XOR_U64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1006);
pub const AARCH64_PACKED_ADD_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1007);
pub const AARCH64_PACKED_SUB_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1008);
pub const AARCH64_PACKED_MUL_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1009);
pub const AARCH64_PACKED_FMA_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1010);
pub const AARCH64_PACKED_ADD_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1011);
pub const AARCH64_PACKED_SUB_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1012);
pub const AARCH64_PACKED_MUL_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1013);
pub const AARCH64_PACKED_FMA_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1014);
pub const AARCH64_PACKED_MUL_ADD_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1246);
pub const AARCH64_PACKED_ABS_DIFF_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1015);
pub const AARCH64_PACKED_MUL_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1016);
pub const AARCH64_PACKED_TBL_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1017);
pub const AARCH64_PACKED_BIT_OR_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1018);
pub const AARCH64_PACKED_MUL_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1019);
pub const AARCH64_PACKED_SHIFT_RIGHT_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1020);
pub const AARCH64_PACKED_WIDEN_I16X4_TO_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1021);
pub const AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1022);
pub const AARCH64_PACKED_ABS_DIFF_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1023);
pub const AARCH64_PACKED_BIT_SELECT_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1024);
pub const AARCH64_PACKED_MUL_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1025);
pub const AARCH64_PACKED_TBL_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1026);
pub const AARCH64_PACKED_BIT_OR_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1027);
pub const AARCH64_PACKED_MUL_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1028);
pub const AARCH64_PACKED_SHIFT_RIGHT_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1029);
pub const AARCH64_PACKED_WIDEN_I16X4_TO_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1030);
pub const AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1031);
pub const AARCH64_PACKED_SUB_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1032);
pub const AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1033);
pub const AARCH64_PACKED_DEINTERLEAVE3_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1034);
pub const AARCH64_PACKED_INTERLEAVE3_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1035);
pub const AARCH64_PACKED_CONCAT_U8X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1036);
pub const AARCH64_PACKED_DEINTERLEAVE4_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1037);
pub const AARCH64_PACKED_SUB_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1038);
pub const AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1039);
pub const AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1040);
pub const AARCH64_PACKED_INTERLEAVE4_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1041);
pub const AARCH64_PACKED_INTERLEAVE4_U8X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1042);
pub const AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1043);
pub const AARCH64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1044);
pub const AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1045);
pub const AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1046);
pub const AARCH64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1047);
pub const AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1048);
pub const AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1049);
pub const AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1050);
pub const AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1051);
pub const AARCH64_PACKED_CMPEQ_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1052);
pub const AARCH64_PACKED_CMPGT_I8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1053);
pub const AARCH64_PACKED_BIT_AND_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1054);
pub const AARCH64_PACKED_MOVEMASK_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1055);
pub const AARCH64_PACKED_MOVEMASK_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1247);
pub const AARCH64_PACKED_MOVEMASK_U64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1248);
pub const AARCH64_PACKED_CMPEQ_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1056);
pub const AARCH64_PACKED_CMPGT_I8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1057);
pub const AARCH64_PACKED_BIT_AND_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1058);
pub const AARCH64_PACKED_SHIFT_LEFT_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1059);
pub const AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1060);
pub const AARCH64_PACKED_BIT_AND_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1061);
pub const AARCH64_PACKED_BIT_ANDNOT_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1062);
pub const AARCH64_PACKED_BIT_XOR_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1063);
pub const AARCH64_PACKED_BIT_OR_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1064);
pub const AARCH64_PACKED_SHIFT_LEFT_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1065);
pub const AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1066);
pub const AARCH64_PACKED_BIT_AND_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1067);
pub const AARCH64_PACKED_BIT_ANDNOT_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1068);
pub const AARCH64_PACKED_BIT_XOR_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1069);
pub const AARCH64_PACKED_BIT_OR_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1070);
pub const AARCH64_PACKED_COPY_128_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1071);
pub const AARCH64_PACKED_CONCAT_U8X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1072);
pub const AARCH64_PACKED_SHUFFLE_GENERAL_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1073);
pub const AARCH64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1074);
pub const AARCH64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1075);
pub const AARCH64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1076);
pub const AARCH64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1077);
pub const AARCH64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1078);
pub const AARCH64_SCALAR_FLOAT_BINARY_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1082);
pub const AARCH64_SCALAR_FLOAT_UNARY_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1083);
pub const AARCH64_SCALAR_FLOAT_COMPARE_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1084);
pub const AARCH64_PACKED_TO_GPR64: RegisterConstraintKey = RegisterConstraintKey::instruction(1087);
pub const AARCH64_PACKED_HIGH_TO_GPR64: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1117);
pub const AARCH64_PACKED_MOVEMASK_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1243);
pub const AARCH64_PACKED_MOVEMASK_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1249);
pub const AARCH64_PACKED_MOVEMASK_U64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1250);
pub const AARCH64_FLOAT64_TO_VECTOR128: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1088);
pub const AARCH64_VECTOR128_TO_FLOAT64: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1089);
pub const AARCH64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1090);
pub const AARCH64_SCALAR_FLOAT_COMPARE_FLAGS: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1091);
pub const AARCH64_SELECT_I64: RegisterConstraintKey = RegisterConstraintKey::instruction(1212);
pub const AARCH64_CONDITIONAL_COMPARE_I64: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1244);
pub const AARCH64_CONDITIONAL_COMPARE_I64_IMMEDIATE: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1245);
pub const AARCH64_BRANCH_IF_ZERO: RegisterConstraintKey = RegisterConstraintKey::instruction(1213);
pub const AARCH64_LOAD8_FRAME: RegisterConstraintKey = RegisterConstraintKey::instruction(1214);
pub const AARCH64_LOAD16_FRAME: RegisterConstraintKey = RegisterConstraintKey::instruction(1215);
pub const AARCH64_LOAD32_FRAME: RegisterConstraintKey = RegisterConstraintKey::instruction(1216);
pub const AARCH64_LOAD64_FRAME: RegisterConstraintKey = RegisterConstraintKey::instruction(1217);
pub const AARCH64_STORE8_FRAME: RegisterConstraintKey = RegisterConstraintKey::instruction(1218);
pub const AARCH64_STORE16_FRAME: RegisterConstraintKey = RegisterConstraintKey::instruction(1219);
pub const AARCH64_STORE32_FRAME: RegisterConstraintKey = RegisterConstraintKey::instruction(1220);
pub const AARCH64_PACKED_LOAD_128_FRAME: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1221);
pub const AARCH64_PACKED_STORE_128_FRAME: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1222);
pub const AARCH64_LOAD_FLOAT64_FRAME: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1251);
pub const AARCH64_STORE_FLOAT64_FRAME: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1252);
pub const AARCH64_PACKED_LOAD_128_FRAME_PAIR: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1257);
pub const AARCH64_PACKED_STORE_128_FRAME_PAIR: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1258);
pub const AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1259);
pub const AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_NEON: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1260);
pub const AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1261);
pub const AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG_NEON: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1262);
pub const AARCH64_PACKED_USDOT_ADD_U8_I8X16_TO_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1265);
pub const AARCH64_PACKED_USDOT_ADD_U8_I8X16_TO_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1266);
pub const AARCH64_PACKED_CONVERT_F16X4_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1267);
pub const AARCH64_PACKED_TBL_U8X16_RAW_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1268);
pub const AARCH64_PACKED_CONVERT_F16X8_F32X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1269);
pub const AARCH64_PACKED_REDUCE_INT_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1263);
pub const AARCH64_PACKED_SHIFT_LANES_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1264);
pub const AARCH64_PACKED_MIN_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1223);
pub const AARCH64_PACKED_MAX_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1224);
pub const AARCH64_PACKED_MIN_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1225);
pub const AARCH64_PACKED_MAX_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1226);
pub const AARCH64_PACKED_MIN_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1227);
pub const AARCH64_PACKED_MAX_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1228);
pub const AARCH64_PACKED_MIN_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1229);
pub const AARCH64_PACKED_MAX_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1230);
pub const AARCH64_MULTIPLY_ADD_I64: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1231);
pub const AARCH64_COPY_FLOAT64: RegisterConstraintKey = RegisterConstraintKey::instruction(1092);
pub const AARCH64_PACKED_SUB_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1093);
pub const AARCH64_PACKED_MIN_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1094);
pub const AARCH64_PACKED_MAX_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1095);
pub const AARCH64_PACKED_CMPEQ_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1096);
pub const AARCH64_PACKED_CMPGT_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1097);
pub const AARCH64_PACKED_SUB_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1098);
pub const AARCH64_PACKED_MIN_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1099);
pub const AARCH64_PACKED_MAX_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1100);
pub const AARCH64_PACKED_CMPEQ_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1101);
pub const AARCH64_PACKED_CMPGT_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1102);
pub const AARCH64_PACKED_DIV_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1103);
pub const AARCH64_PACKED_ADD_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1104);
pub const AARCH64_PACKED_SUB_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1105);
pub const AARCH64_PACKED_MUL_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1106);
pub const AARCH64_PACKED_DIV_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1107);
pub const AARCH64_PACKED_DIV_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1108);
pub const AARCH64_PACKED_ADD_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1109);
pub const AARCH64_PACKED_SUB_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1110);
pub const AARCH64_PACKED_MUL_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1111);
pub const AARCH64_PACKED_DIV_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1112);
pub const AARCH64_PACKED_MUL_HIGH_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1113);
pub const AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1114);
pub const AARCH64_PACKED_MUL_HIGH_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1115);
pub const AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1116);
pub const AARCH64_PACKED_ADD_U64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1118);
pub const AARCH64_PACKED_SUB_U64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1119);
pub const AARCH64_PACKED_MAX_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1120);
pub const AARCH64_PACKED_CMPEQ_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1121);
pub const AARCH64_PACKED_ADD_U64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1122);
pub const AARCH64_PACKED_SUB_U64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1123);
pub const AARCH64_PACKED_MAX_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1124);
pub const AARCH64_PACKED_CMPEQ_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1125);
pub const AARCH64_PACKED_SATURATING_ADD_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1126);
pub const AARCH64_PACKED_SATURATING_SUB_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1127);
pub const AARCH64_PACKED_SATURATING_ADD_I8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1128);
pub const AARCH64_PACKED_SATURATING_SUB_I8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1129);
pub const AARCH64_PACKED_SATURATING_ADD_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1130);
pub const AARCH64_PACKED_SATURATING_SUB_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1131);
pub const AARCH64_PACKED_SATURATING_ADD_U16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1132);
pub const AARCH64_PACKED_SATURATING_SUB_U16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1133);
pub const AARCH64_PACKED_SATURATING_ADD_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1134);
pub const AARCH64_PACKED_SATURATING_SUB_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1135);
pub const AARCH64_PACKED_SATURATING_ADD_I8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1136);
pub const AARCH64_PACKED_SATURATING_SUB_I8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1137);
pub const AARCH64_PACKED_SATURATING_ADD_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1138);
pub const AARCH64_PACKED_SATURATING_SUB_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1139);
pub const AARCH64_PACKED_SATURATING_ADD_U16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1140);
pub const AARCH64_PACKED_SATURATING_SUB_U16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1141);
pub const AARCH64_PACKED_MIN_I8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1142);
pub const AARCH64_PACKED_MAX_I8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1143);
pub const AARCH64_PACKED_MIN_U16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1144);
pub const AARCH64_PACKED_MAX_U16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1145);
pub const AARCH64_PACKED_MIN_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1146);
pub const AARCH64_PACKED_MAX_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1147);
pub const AARCH64_PACKED_MIN_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1148);
pub const AARCH64_PACKED_MAX_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1149);
pub const AARCH64_PACKED_MIN_I8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1150);
pub const AARCH64_PACKED_MAX_I8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1151);
pub const AARCH64_PACKED_MIN_U16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1152);
pub const AARCH64_PACKED_MAX_U16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1153);
pub const AARCH64_PACKED_MIN_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1154);
pub const AARCH64_PACKED_MAX_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1155);
pub const AARCH64_PACKED_MIN_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1156);
pub const AARCH64_PACKED_MAX_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1157);
pub const AARCH64_PACKED_AVG_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1158);
pub const AARCH64_PACKED_AVG_U16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1159);
pub const AARCH64_PACKED_MUL_HIGH_U16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1160);
pub const AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1161);
pub const AARCH64_PACKED_CMPEQ_U64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1162);
pub const AARCH64_PACKED_CMPGT_I64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1163);
pub const AARCH64_PACKED_AVG_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1164);
pub const AARCH64_PACKED_AVG_U16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1165);
pub const AARCH64_PACKED_MUL_HIGH_U16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1166);
pub const AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1167);
pub const AARCH64_PACKED_CMPEQ_U64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1168);
pub const AARCH64_PACKED_CMPGT_I64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1169);
pub const AARCH64_PACKED_SQRT_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1170);
pub const AARCH64_PACKED_SQRT_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1171);
pub const AARCH64_PACKED_SQRT_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1172);
pub const AARCH64_PACKED_SQRT_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1173);
pub const AARCH64_PACKED_SHIFT_LEFT_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1174);
pub const AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1175);
pub const AARCH64_PACKED_SHIFT_LEFT_U64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1176);
pub const AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1177);
pub const AARCH64_PACKED_SHIFT_LEFT_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1178);
pub const AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1179);
pub const AARCH64_PACKED_SHIFT_LEFT_U64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1180);
pub const AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1181);
pub const AARCH64_PACKED_CMPEQ_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1182);
pub const AARCH64_PACKED_CMPLT_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1183);
pub const AARCH64_PACKED_CMPLE_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1184);
pub const AARCH64_PACKED_CMPEQ_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1185);
pub const AARCH64_PACKED_CMPLT_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1186);
pub const AARCH64_PACKED_CMPLE_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1187);
pub const AARCH64_PACKED_CMPEQ_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1188);
pub const AARCH64_PACKED_CMPLT_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1189);
pub const AARCH64_PACKED_CMPLE_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1190);
pub const AARCH64_PACKED_CMPEQ_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1191);
pub const AARCH64_PACKED_CMPLT_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1192);
pub const AARCH64_PACKED_CMPLE_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1193);
pub const AARCH64_PACKED_FMA_F64X2: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1194);
pub const AARCH64_PACKED_ABS_I8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1195);
pub const AARCH64_PACKED_ABS_I32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1196);
pub const AARCH64_PACKED_FMA_F64X2_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1197);
pub const AARCH64_PACKED_ABS_I8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1198);
pub const AARCH64_PACKED_ABS_I32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1199);
pub const AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1200);
pub const AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1201);
pub const AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1202);
pub const AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1203);
pub const AARCH64_PACKED_CONVERT_I32X4_TO_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1204);
pub const AARCH64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1205);
pub const AARCH64_PACKED_CONVERT_I32X4_TO_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1206);
pub const AARCH64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1207);
pub const AARCH64_PACKED_ALIGN_RIGHT_BYTES_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1208);
pub const AARCH64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1209);
pub const AARCH64_PACKED_SHUFFLE_U32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1210);
pub const AARCH64_PACKED_SHUFFLE_U32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1211);
pub const AARCH64_PACKED_TABLE_LOOKUP_2_U8X16: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1232);
pub const AARCH64_PACKED_TABLE_LOOKUP_2_U8X16_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1233);
pub const AARCH64_PACKED_NEG_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1234);
pub const AARCH64_PACKED_BIT_SELECT_F32X4: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1235);
pub const AARCH64_PACKED_NEG_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1236);
pub const AARCH64_PACKED_BIT_SELECT_F32X4_REG: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1237);
pub const AARCH64_PACKED_LOAD32_INDEXED: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1238);
pub const AARCH64_PACKED_STORE32_INDEXED: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1239);
pub const AARCH64_LOAD_INDEXED: RegisterConstraintKey = RegisterConstraintKey::instruction(1240);
pub const AARCH64_STORE_INDEXED: RegisterConstraintKey = RegisterConstraintKey::instruction(1241);
pub const AARCH64_LOAD64_PAIR: RegisterConstraintKey = RegisterConstraintKey::instruction(1253);
pub const AARCH64_STORE64_PAIR: RegisterConstraintKey = RegisterConstraintKey::instruction(1254);
pub const AARCH64_PACKED_LOAD128_PAIR: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1255);
pub const AARCH64_PACKED_STORE128_PAIR: RegisterConstraintKey =
    RegisterConstraintKey::instruction(1256);

pub const AARCH64_STORE: RegisterConstraintKey = RegisterConstraintKey::instruction(15);

pub const AARCH64_ADDRESS_OFFSET: RegisterConstraintKey = RegisterConstraintKey::instruction(16);

pub const AARCH64_STORE64: RegisterConstraintKey = RegisterConstraintKey::instruction(12);

pub const AARCH64_FRAME_ADDRESS: RegisterConstraintKey = RegisterConstraintKey::instruction(13);

pub const AARCH64_BYTE_LITERAL_IMAGE_ADDRESS: RegisterConstraintKey =
    RegisterConstraintKey::instruction(791);

// Static base roster of required AArch64 constraints; `constraint_catalog`
// appends dynamic call-family and Linux syscall keys to `catalog.required`.
pub const AARCH64_REQUIRED_REGISTER_CONSTRAINTS: [RegisterConstraintKey; 429] = [
    AARCH64_AAPCS64_CALL,
    AARCH64_DARWIN_CALL,
    AARCH64_AAPCS64_CALL_I64_PAIR_TO_I64,
    RegisterConstraintKey::call(3),
    RegisterConstraintKey::call(4),
    RegisterConstraintKey::call(5),
    RegisterConstraintKey::call(6),
    RegisterConstraintKey::call(7),
    RegisterConstraintKey::call(8),
    RegisterConstraintKey::call(9),
    RegisterConstraintKey::call(10),
    RegisterConstraintKey::call(11),
    RegisterConstraintKey::call(12),
    RegisterConstraintKey::call(13),
    RegisterConstraintKey::call(14),
    RegisterConstraintKey::call(15),
    RegisterConstraintKey::call(16),
    RegisterConstraintKey::call(17),
    RegisterConstraintKey::call(18),
    RegisterConstraintKey::call(19),
    RegisterConstraintKey::call(700),
    RegisterConstraintKey::call(701),
    RegisterConstraintKey::call(702),
    RegisterConstraintKey::call(703),
    RegisterConstraintKey::call(704),
    RegisterConstraintKey::call(705),
    RegisterConstraintKey::call(706),
    RegisterConstraintKey::call(707),
    RegisterConstraintKey::call(708),
    RegisterConstraintKey::call(720),
    RegisterConstraintKey::call(721),
    RegisterConstraintKey::call(722),
    RegisterConstraintKey::call(723),
    RegisterConstraintKey::call(724),
    RegisterConstraintKey::call(725),
    RegisterConstraintKey::call(726),
    RegisterConstraintKey::call(727),
    RegisterConstraintKey::call(728),
    AARCH64_AAPCS64_RETURN,
    AARCH64_DARWIN_RETURN,
    AARCH64_AAPCS64_RETURN_UNIT,
    AARCH64_DARWIN_RETURN_UNIT,
    AARCH64_LINUX_SYSTEM_CALL,
    AARCH64_INLINE_ASSEMBLY_DEFAULT,
    AARCH64_MATERIALIZE_I64,
    AARCH64_COPY_I64,
    AARCH64_COMPARE_I64_ZERO,
    AARCH64_CONDITIONAL_BRANCH,
    AARCH64_ADD_I64,
    AARCH64_ADD_I64_IMMEDIATE,
    AARCH64_SUBTRACT_I64,
    AARCH64_SUBTRACT_I64_IMMEDIATE,
    AARCH64_COMPARE_I64,
    AARCH64_JUMP,
    AARCH64_LOAD64,
    AARCH64_LOAD8_INDEXED,
    AARCH64_STORE64,
    AARCH64_FRAME_ADDRESS,
    AARCH64_HOSTED_WRITE_BYTE_I32,
    AARCH64_STORE,
    AARCH64_ADDRESS_OFFSET,
    AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32,
    AARCH64_COMPARE_I64_IMMEDIATE,
    AARCH64_SATURATING_SUBTRACT_UNSIGNED,
    AARCH64_SATURATING_ADD_U64,
    AARCH64_DIVIDE_U64,
    AARCH64_REMAINDER_I64,
    AARCH64_SATURATING_ADD_CLAMPED,
    AARCH64_SATURATING_SUBTRACT_CLAMPED,
    AARCH64_SATURATING_DIVIDE_SIGNED,
    AARCH64_MULTIPLY_I64,
    AARCH64_DIVIDE_I64,
    AARCH64_REMAINDER_U64,
    AARCH64_SHIFT_I64,
    AARCH64_SATURATING_MULTIPLY_CLAMPED,
    AARCH64_SATURATING_MULTIPLY_U64,
    AARCH64_TRAPPING_BINARY,
    AARCH64_TRAPPING_FIXED_PAIR,
    AARCH64_TRAPPING_SHIFT,
    AARCH64_TRAPPING_CONVERT,
    AARCH64_FLOAT32_TO_BITS,
    AARCH64_FLOAT64_TO_BITS,
    AARCH64_BITS_TO_FLOAT32,
    AARCH64_BITS_TO_FLOAT64,
    AARCH64_LOAD32,
    AARCH64_HOSTED_EXIT_PROCESS_I32,
    AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32,
    AARCH64_LOAD8,
    AARCH64_LOAD16,
    AARCH64_MATERIALIZE_BOOLEAN,
    AARCH64_LOAD_PACKED,
    AARCH64_STORE_PACKED,
    AARCH64_COPY_BYTES,
    AARCH64_SAVE_FLOATING_CONTROL,
    AARCH64_RESTORE_FLOATING_CONTROL,
    AARCH64_CRASH,
    AARCH64_ATOMIC_LOAD,
    AARCH64_ATOMIC_STORE,
    AARCH64_ATOMIC_UPDATE,
    AARCH64_ATOMIC_COMPARE_EXCHANGE,
    AARCH64_IEEE_FLOAT_ARITHMETIC,
    AARCH64_IEEE_FLOAT_UNARY,
    AARCH64_IEEE_FLOAT_TERNARY,
    AARCH64_FLOAT_RESULT_TRAPPING,
    AARCH64_FLOAT_RESULT_SATURATING,
    AARCH64_BYTE_LITERAL_IMAGE_ADDRESS,
    AARCH64_SCAN_BYTE_SEQUENCE,
    AARCH64_COMPARE_BYTE_SEQUENCES,
    AARCH64_ZERO_BYTES,
    AARCH64_LOAD_ENCODED_SCALAR,
    AARCH64_STORE_ENCODED_SCALAR,
    AARCH64_ATOMIC_FENCE,
    AARCH64_MEMORY_FENCE,
    AARCH64_ATOMIC_COMPARE_EXCHANGE_ONCE,
    AARCH64_EXTEND_INTEGER_WORD,
    AARCH64_ACCESSOR_READ,
    AARCH64_ACCESSOR_WRITE,
    AARCH64_SYSTEM_REGISTER_READ,
    AARCH64_SYSTEM_REGISTER_WRITE,
    AARCH64_CPU_FEATURE_PROBE,
    AARCH64_SCALED_INDEXED_LOAD,
    AARCH64_PACKED_ADD_I16X8,
    AARCH64_PACKED_SUB_I16X8,
    AARCH64_PACKED_WIDEN_U8X8_TO_I16X8,
    AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING,
    AARCH64_PACKED_ADD_U8X16,
    AARCH64_PACKED_MIN_I16X8,
    AARCH64_PACKED_CMPGT_I16X8,
    AARCH64_PACKED_BIT_AND_I16X8,
    AARCH64_PACKED_BIT_ANDNOT_I16X8,
    AARCH64_PACKED_ABS_I16X8,
    AARCH64_PACKED_SHIFT_RIGHT_I16X8,
    AARCH64_PACKED_LOAD_I16X4_ZERO_EXTEND,
    AARCH64_PACKED_WIDEN_U8X4_TO_I16X8,
    AARCH64_PACKED_NARROW_I16X8_TO_U8X4_SATURATING,
    AARCH64_PACKED_SHUFFLE_I16X8,
    AARCH64_PACKED_SHUFFLE_GENERAL_I16X8,
    AARCH64_PACKED_LOAD_128,
    AARCH64_PACKED_STORE_128,
    AARCH64_PACKED_LOAD_64_ZERO_EXTEND,
    AARCH64_PACKED_STORE_64,
    AARCH64_PACKED_LOAD_32_ZERO_EXTEND,
    AARCH64_PACKED_STORE_32,
    AARCH64_PACKED_MATERIALIZE_ZERO,
    AARCH64_PACKED_FROM_GPR64_ZERO_EXTEND,
    AARCH64_PACKED_FROM_GPR64_PAIR,
    AARCH64_PACKED_ADD_I16X8_REG,
    AARCH64_PACKED_SUB_I16X8_REG,
    AARCH64_PACKED_SHIFT_RIGHT_I16X8_REG,
    AARCH64_PACKED_SHUFFLE_I16X8_REG,
    AARCH64_PACKED_WIDEN_U8X8_TO_I16X8_REG,
    AARCH64_PACKED_NARROW_I16X8_TO_U8X8_SATURATING_REG,
    AARCH64_PACKED_ADD_U8X16_REG,
    AARCH64_PACKED_MIN_I16X8_REG,
    AARCH64_PACKED_CMPGT_I16X8_REG,
    AARCH64_PACKED_BIT_AND_I16X8_REG,
    AARCH64_PACKED_BIT_ANDNOT_I16X8_REG,
    AARCH64_PACKED_ABS_I16X8_REG,
    AARCH64_PACKED_ADD_U32X4,
    AARCH64_PACKED_UDOT_U8X16_TO_U32X4,
    AARCH64_PACKED_BIT_XOR_U64X2,
    AARCH64_PACKED_CLMUL_STEP_U64X2,
    AARCH64_PACKED_ADD_U32X4_REG,
    AARCH64_PACKED_UDOT_U8X16_TO_U32X4_REG,
    AARCH64_PACKED_BIT_XOR_U64X2_REG,
    AARCH64_PACKED_CLMUL_STEP_U64X2_REG,
    AARCH64_PACKED_CLMUL_XOR_U64X2_REG,
    AARCH64_PACKED_ADD_F32X4,
    AARCH64_PACKED_SUB_F32X4,
    AARCH64_PACKED_MUL_F32X4,
    AARCH64_PACKED_FMA_F32X4,
    AARCH64_PACKED_ADD_F32X4_REG,
    AARCH64_PACKED_SUB_F32X4_REG,
    AARCH64_PACKED_MUL_F32X4_REG,
    AARCH64_PACKED_FMA_F32X4_REG,
    AARCH64_PACKED_ABS_DIFF_I16X8,
    AARCH64_PACKED_MUL_I16X8,
    AARCH64_PACKED_TBL_U8X16,
    AARCH64_PACKED_BIT_OR_U8X16,
    AARCH64_PACKED_MUL_I32X4,
    AARCH64_PACKED_SHIFT_RIGHT_I32X4,
    AARCH64_PACKED_WIDEN_I16X4_TO_I32X4,
    AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING,
    AARCH64_PACKED_ABS_DIFF_I16X8_REG,
    AARCH64_PACKED_BIT_SELECT_I16X8_REG,
    AARCH64_PACKED_MUL_I16X8_REG,
    AARCH64_PACKED_TBL_U8X16_REG,
    AARCH64_PACKED_BIT_OR_U8X16_REG,
    AARCH64_PACKED_MUL_I32X4_REG,
    AARCH64_PACKED_SHIFT_RIGHT_I32X4_REG,
    AARCH64_PACKED_WIDEN_I16X4_TO_I32X4_REG,
    AARCH64_PACKED_NARROW_I32X4_TO_I16X4_SATURATING_REG,
    AARCH64_PACKED_SUB_I32X4,
    AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING,
    AARCH64_PACKED_DEINTERLEAVE3_U8X16,
    AARCH64_PACKED_INTERLEAVE3_U8X16,
    AARCH64_PACKED_CONCAT_U8X8,
    AARCH64_PACKED_DEINTERLEAVE4_U8X16,
    AARCH64_PACKED_SUB_I32X4_REG,
    AARCH64_PACKED_PACK_I32X4_PAIR_TO_I16X8_SATURATING_REG,
    AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING,
    AARCH64_PACKED_INTERLEAVE4_U8X16,
    AARCH64_PACKED_INTERLEAVE4_U8X8,
    AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8,
    AARCH64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4,
    AARCH64_PACKED_NARROW_PAIR_I16X8_TO_U8X16_SATURATING_REG,
    AARCH64_PACKED_WIDEN_DUP_U8X4_TO_I16X8_REG,
    AARCH64_PACKED_ROUNDING_SHIFT_RIGHT_I32X4_REG,
    AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4,
    AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4,
    AARCH64_PACKED_WIDEN_LOW_I16X8_TO_I32X4_REG,
    AARCH64_PACKED_WIDEN_HIGH_I16X8_TO_I32X4_REG,
    AARCH64_PACKED_CMPEQ_U8X16,
    AARCH64_PACKED_CMPGT_I8X16,
    AARCH64_PACKED_BIT_AND_U8X16,
    AARCH64_PACKED_MOVEMASK_U8X16,
    AARCH64_PACKED_CMPEQ_U8X16_REG,
    AARCH64_PACKED_CMPGT_I8X16_REG,
    AARCH64_PACKED_BIT_AND_U8X16_REG,
    AARCH64_PACKED_SHIFT_LEFT_U32X4,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4,
    AARCH64_PACKED_BIT_AND_U32X4,
    AARCH64_PACKED_BIT_ANDNOT_U32X4,
    AARCH64_PACKED_BIT_XOR_U32X4,
    AARCH64_PACKED_BIT_OR_U32X4,
    AARCH64_PACKED_SHIFT_LEFT_U32X4_REG,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U32X4_REG,
    AARCH64_PACKED_BIT_AND_U32X4_REG,
    AARCH64_PACKED_BIT_ANDNOT_U32X4_REG,
    AARCH64_PACKED_BIT_XOR_U32X4_REG,
    AARCH64_PACKED_BIT_OR_U32X4_REG,
    AARCH64_PACKED_COPY_128_REG,
    AARCH64_PACKED_CONCAT_U8X8_REG,
    AARCH64_PACKED_SHUFFLE_GENERAL_I16X8_REG,
    AARCH64_PACKED_DEINTERLEAVE3_U8X16_MEM_TO_REGS,
    AARCH64_PACKED_INTERLEAVE3_U8X16_REGS_TO_MEM,
    AARCH64_PACKED_DEINTERLEAVE4_U8X16_MEM_TO_REGS,
    AARCH64_PACKED_INTERLEAVE4_U8X16_REGS_TO_MEM,
    AARCH64_PACKED_INTERLEAVE4_U8X8_REGS_TO_MEM,
    AARCH64_SCALAR_FLOAT_BINARY_REG,
    AARCH64_SCALAR_FLOAT_UNARY_REG,
    AARCH64_SCALAR_FLOAT_COMPARE_REG,
    AARCH64_PACKED_TO_GPR64,
    AARCH64_FLOAT64_TO_VECTOR128,
    AARCH64_VECTOR128_TO_FLOAT64,
    AARCH64_MATERIALIZE_SCALAR_FLOAT_IMMEDIATE,
    AARCH64_SCALAR_FLOAT_COMPARE_FLAGS,
    AARCH64_COPY_FLOAT64,
    AARCH64_PACKED_SUB_U8X16,
    AARCH64_PACKED_MIN_U8X16,
    AARCH64_PACKED_MAX_U8X16,
    AARCH64_PACKED_CMPEQ_U32X4,
    AARCH64_PACKED_CMPGT_I32X4,
    AARCH64_PACKED_SUB_U8X16_REG,
    AARCH64_PACKED_MIN_U8X16_REG,
    AARCH64_PACKED_MAX_U8X16_REG,
    AARCH64_PACKED_CMPEQ_U32X4_REG,
    AARCH64_PACKED_CMPGT_I32X4_REG,
    AARCH64_PACKED_DIV_F32X4,
    AARCH64_PACKED_ADD_F64X2,
    AARCH64_PACKED_SUB_F64X2,
    AARCH64_PACKED_MUL_F64X2,
    AARCH64_PACKED_DIV_F64X2,
    AARCH64_PACKED_DIV_F32X4_REG,
    AARCH64_PACKED_ADD_F64X2_REG,
    AARCH64_PACKED_SUB_F64X2_REG,
    AARCH64_PACKED_MUL_F64X2_REG,
    AARCH64_PACKED_DIV_F64X2_REG,
    AARCH64_PACKED_MUL_HIGH_I16X8,
    AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8,
    AARCH64_PACKED_MUL_HIGH_I16X8_REG,
    AARCH64_PACKED_MUL_HIGH_ROUND_SCALE_I16X8_REG,
    AARCH64_PACKED_HIGH_TO_GPR64,
    AARCH64_PACKED_ADD_U64X2,
    AARCH64_PACKED_SUB_U64X2,
    AARCH64_PACKED_MAX_I16X8,
    AARCH64_PACKED_CMPEQ_I16X8,
    AARCH64_PACKED_ADD_U64X2_REG,
    AARCH64_PACKED_SUB_U64X2_REG,
    AARCH64_PACKED_MAX_I16X8_REG,
    AARCH64_PACKED_CMPEQ_I16X8_REG,
    AARCH64_PACKED_SATURATING_ADD_U8X16,
    AARCH64_PACKED_SATURATING_SUB_U8X16,
    AARCH64_PACKED_SATURATING_ADD_I8X16,
    AARCH64_PACKED_SATURATING_SUB_I8X16,
    AARCH64_PACKED_SATURATING_ADD_I16X8,
    AARCH64_PACKED_SATURATING_SUB_I16X8,
    AARCH64_PACKED_SATURATING_ADD_U16X8,
    AARCH64_PACKED_SATURATING_SUB_U16X8,
    AARCH64_PACKED_SATURATING_ADD_U8X16_REG,
    AARCH64_PACKED_SATURATING_SUB_U8X16_REG,
    AARCH64_PACKED_SATURATING_ADD_I8X16_REG,
    AARCH64_PACKED_SATURATING_SUB_I8X16_REG,
    AARCH64_PACKED_SATURATING_ADD_I16X8_REG,
    AARCH64_PACKED_SATURATING_SUB_I16X8_REG,
    AARCH64_PACKED_SATURATING_ADD_U16X8_REG,
    AARCH64_PACKED_SATURATING_SUB_U16X8_REG,
    AARCH64_PACKED_MIN_I8X16,
    AARCH64_PACKED_MAX_I8X16,
    AARCH64_PACKED_MIN_U16X8,
    AARCH64_PACKED_MAX_U16X8,
    AARCH64_PACKED_MIN_I32X4,
    AARCH64_PACKED_MAX_I32X4,
    AARCH64_PACKED_MIN_U32X4,
    AARCH64_PACKED_MAX_U32X4,
    AARCH64_PACKED_MIN_I8X16_REG,
    AARCH64_PACKED_MAX_I8X16_REG,
    AARCH64_PACKED_MIN_U16X8_REG,
    AARCH64_PACKED_MAX_U16X8_REG,
    AARCH64_PACKED_MIN_I32X4_REG,
    AARCH64_PACKED_MAX_I32X4_REG,
    AARCH64_PACKED_MIN_U32X4_REG,
    AARCH64_PACKED_MAX_U32X4_REG,
    AARCH64_PACKED_AVG_U8X16,
    AARCH64_PACKED_AVG_U16X8,
    AARCH64_PACKED_MUL_HIGH_U16X8,
    AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4,
    AARCH64_PACKED_CMPEQ_U64X2,
    AARCH64_PACKED_CMPGT_I64X2,
    AARCH64_PACKED_AVG_U8X16_REG,
    AARCH64_PACKED_AVG_U16X8_REG,
    AARCH64_PACKED_MUL_HIGH_U16X8_REG,
    AARCH64_PACKED_MUL_ADD_WORDS_TO_I32X4_REG,
    AARCH64_PACKED_CMPEQ_U64X2_REG,
    AARCH64_PACKED_CMPGT_I64X2_REG,
    AARCH64_PACKED_SQRT_F32X4,
    AARCH64_PACKED_SQRT_F64X2,
    AARCH64_PACKED_SQRT_F32X4_REG,
    AARCH64_PACKED_SQRT_F64X2_REG,
    AARCH64_PACKED_SHIFT_LEFT_I16X8,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8,
    AARCH64_PACKED_SHIFT_LEFT_U64X2,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2,
    AARCH64_PACKED_SHIFT_LEFT_I16X8_REG,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_I16X8_REG,
    AARCH64_PACKED_SHIFT_LEFT_U64X2_REG,
    AARCH64_PACKED_SHIFT_RIGHT_LOGICAL_U64X2_REG,
    AARCH64_PACKED_CMPEQ_F32X4,
    AARCH64_PACKED_CMPLT_F32X4,
    AARCH64_PACKED_CMPLE_F32X4,
    AARCH64_PACKED_CMPEQ_F64X2,
    AARCH64_PACKED_CMPLT_F64X2,
    AARCH64_PACKED_CMPLE_F64X2,
    AARCH64_PACKED_CMPEQ_F32X4_REG,
    AARCH64_PACKED_CMPLT_F32X4_REG,
    AARCH64_PACKED_CMPLE_F32X4_REG,
    AARCH64_PACKED_CMPEQ_F64X2_REG,
    AARCH64_PACKED_CMPLT_F64X2_REG,
    AARCH64_PACKED_CMPLE_F64X2_REG,
    AARCH64_PACKED_FMA_F64X2,
    AARCH64_PACKED_ABS_I8X16,
    AARCH64_PACKED_ABS_I32X4,
    AARCH64_PACKED_FMA_F64X2_REG,
    AARCH64_PACKED_ABS_I8X16_REG,
    AARCH64_PACKED_ABS_I32X4_REG,
    AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16,
    AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16,
    AARCH64_PACKED_SHIFT_LEFT_BYTES_U8X16_REG,
    AARCH64_PACKED_SHIFT_RIGHT_BYTES_U8X16_REG,
    AARCH64_PACKED_CONVERT_I32X4_TO_F32X4,
    AARCH64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING,
    AARCH64_PACKED_CONVERT_I32X4_TO_F32X4_REG,
    AARCH64_PACKED_CONVERT_F32X4_TO_I32X4_SATURATING_REG,
    AARCH64_PACKED_ALIGN_RIGHT_BYTES_U8X16,
    AARCH64_PACKED_ALIGN_RIGHT_BYTES_U8X16_REG,
    AARCH64_PACKED_SHUFFLE_U32X4,
    AARCH64_PACKED_SHUFFLE_U32X4_REG,
    AARCH64_SELECT_I64,
    AARCH64_BRANCH_IF_ZERO,
    AARCH64_LOAD8_FRAME,
    AARCH64_LOAD16_FRAME,
    AARCH64_LOAD32_FRAME,
    AARCH64_LOAD64_FRAME,
    AARCH64_STORE8_FRAME,
    AARCH64_STORE16_FRAME,
    AARCH64_STORE32_FRAME,
    AARCH64_PACKED_LOAD_128_FRAME,
    AARCH64_PACKED_STORE_128_FRAME,
    AARCH64_PACKED_MIN_F32X4,
    AARCH64_PACKED_MAX_F32X4,
    AARCH64_PACKED_MIN_F64X2,
    AARCH64_PACKED_MAX_F64X2,
    AARCH64_PACKED_MIN_F32X4_REG,
    AARCH64_PACKED_MAX_F32X4_REG,
    AARCH64_PACKED_MIN_F64X2_REG,
    AARCH64_PACKED_MAX_F64X2_REG,
    AARCH64_MULTIPLY_ADD_I64,
    AARCH64_PACKED_TABLE_LOOKUP_2_U8X16,
    AARCH64_PACKED_TABLE_LOOKUP_2_U8X16_REG,
    AARCH64_PACKED_NEG_F32X4,
    AARCH64_PACKED_BIT_SELECT_F32X4,
    AARCH64_PACKED_NEG_F32X4_REG,
    AARCH64_PACKED_BIT_SELECT_F32X4_REG,
    AARCH64_PACKED_LOAD32_INDEXED,
    AARCH64_PACKED_STORE32_INDEXED,
    AARCH64_LOAD_INDEXED,
    AARCH64_STORE_INDEXED,
    AARCH64_PACKED_BROADCAST_GPR,
    AARCH64_PACKED_MOVEMASK_U8X16_REG,
    AARCH64_CONDITIONAL_COMPARE_I64,
    AARCH64_CONDITIONAL_COMPARE_I64_IMMEDIATE,
    AARCH64_PACKED_MUL_ADD_I16X8_REG,
    AARCH64_PACKED_MOVEMASK_U32X4,
    AARCH64_PACKED_MOVEMASK_U64X2,
    AARCH64_PACKED_MOVEMASK_U32X4_REG,
    AARCH64_PACKED_MOVEMASK_U64X2_REG,
    AARCH64_LOAD_FLOAT64_FRAME,
    AARCH64_STORE_FLOAT64_FRAME,
    AARCH64_LOAD64_PAIR,
    AARCH64_STORE64_PAIR,
    AARCH64_PACKED_LOAD128_PAIR,
    AARCH64_PACKED_STORE128_PAIR,
    AARCH64_PACKED_LOAD_128_FRAME_PAIR,
    AARCH64_PACKED_STORE_128_FRAME_PAIR,
    AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4,
    AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_NEON,
    AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG,
    AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG_NEON,
    AARCH64_PACKED_REDUCE_INT_REG,
    AARCH64_PACKED_SHIFT_LANES_I16X8_REG,
    AARCH64_PACKED_USDOT_ADD_U8_I8X16_TO_I32X4,
    AARCH64_PACKED_USDOT_ADD_U8_I8X16_TO_I32X4_REG,
    AARCH64_PACKED_CONVERT_F16X4_F32X4_REG,
    AARCH64_PACKED_TBL_U8X16_RAW_REG,
    AARCH64_PACKED_CONVERT_F16X8_F32X8_REG,
    AARCH64_CPU_PAUSE,
    AARCH64_PREFETCH_READ,
    AARCH64_STREAMING_COPY,
    AARCH64_ATOMIC_COMPARE_EXCHANGE_WIDE,
];

pub const AARCH64_CPU_FEATURE_PROBE: RegisterConstraintKey =
    RegisterConstraintKey::instruction(904);

pub const AARCH64_SYSTEM_REGISTER_READ: RegisterConstraintKey =
    RegisterConstraintKey::instruction(902);

pub const AARCH64_SYSTEM_REGISTER_WRITE: RegisterConstraintKey =
    RegisterConstraintKey::instruction(903);

pub const AARCH64_ACCESSOR_READ: RegisterConstraintKey = RegisterConstraintKey::instruction(900);

pub const AARCH64_ACCESSOR_WRITE: RegisterConstraintKey = RegisterConstraintKey::instruction(901);
