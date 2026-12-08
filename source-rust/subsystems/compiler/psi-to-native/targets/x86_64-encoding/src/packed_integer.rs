//! SSE2 operations for 8-lane 16-bit and 8-bit packed integer arrays.
//! Omega arrays only guarantee their element alignment, so 16-byte memory forms use MOVDQU
//! and 8-byte memory forms use MOVQ.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Instruction {
    LoadUnaligned {
        destination_xmm: u8,
        base: u8,
    },
    StoreUnaligned {
        base: u8,
        source_xmm: u8,
    },
    LoadQuad {
        destination_xmm: u8,
        base: u8,
    },
    StoreQuad {
        base: u8,
        source_xmm: u8,
    },
    LoadDword {
        destination_xmm: u8,
        base: u8,
    },
    StoreDword {
        base: u8,
        source_xmm: u8,
    },
    AddWords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    SubWords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MulLowWords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MulHighWords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MulHighRoundScaleWords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    CompareEqualWords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AddBytes {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AddDoublewords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AddQuadwords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    SubQuadwords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MinWordsSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MaxWordsSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AddBytesUnsignedSaturating {
        destination_xmm: u8,
        source_xmm: u8,
    },
    SubBytesUnsignedSaturating {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AddBytesSignedSaturating {
        destination_xmm: u8,
        source_xmm: u8,
    },
    SubBytesSignedSaturating {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AddWordsSignedSaturating {
        destination_xmm: u8,
        source_xmm: u8,
    },
    SubWordsSignedSaturating {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AddWordsUnsignedSaturating {
        destination_xmm: u8,
        source_xmm: u8,
    },
    SubWordsUnsignedSaturating {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MinBytesSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MaxBytesSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MinWordsUnsigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MaxWordsUnsigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MinDoublewordsSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MaxDoublewordsSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MinDoublewordsUnsigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MaxDoublewordsUnsigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AvgBytesUnsigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AvgWordsUnsigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MulHighWordsUnsigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MulAddWordsSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    CompareEqualQuadwords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    CompareGreaterQuadwordsSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    CompareGreaterWordsSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    CompareEqualBytes {
        destination_xmm: u8,
        source_xmm: u8,
    },
    CompareGreaterBytesSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    SubBytes {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MinBytesUnsigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MaxBytesUnsigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    CompareEqualDoublewords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    CompareGreaterDoublewordsSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MoveMaskBytes {
        destination_gpr: u8,
        source_xmm: u8,
    },
    StoreDwordFromGpr {
        base: u8,
        source_gpr: u8,
    },
    BitwiseAndPacked {
        destination_xmm: u8,
        source_xmm: u8,
    },
    BitwiseAndNotPacked {
        destination_xmm: u8,
        source_xmm: u8,
    },
    BitwiseOrPacked {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AbsWordsSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    UnpackLowBytes {
        destination_xmm: u8,
        source_xmm: u8,
    },
    UnpackLowWords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    UnpackHighWords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    UnpackLowDoublewords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    UnpackHighDoublewords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    UnpackLowQuadwords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    UnpackHighQuadwords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    XorPacked {
        destination_xmm: u8,
        source_xmm: u8,
    },
    PackUnsignedSaturatingWordsToBytes {
        destination_xmm: u8,
        source_xmm: u8,
    },
    ShiftRightArithmeticWords {
        xmm: u8,
        count: u8,
    },
    ShiftLeftWords {
        xmm: u8,
        count: u8,
    },
    ShiftRightLogicalWords {
        xmm: u8,
        count: u8,
    },
    ShiftLeftQuadwords {
        xmm: u8,
        count: u8,
    },
    ShiftRightLogicalQuadwords {
        xmm: u8,
        count: u8,
    },
    ShiftLeftDoublewords {
        xmm: u8,
        count: u8,
    },
    ShiftRightLogicalDoublewords {
        xmm: u8,
        count: u8,
    },
    ExtractWord {
        destination_gpr: u8,
        source_xmm: u8,
        lane: u8,
    },
    InsertWord {
        destination_xmm: u8,
        source_gpr: u8,
        lane: u8,
    },
    VmovdquLoad {
        destination_xmm: u8,
        base: u8,
        disp: i32,
    },
    VmovdquStore {
        base: u8,
        disp: i32,
        source_xmm: u8,
    },
    VmovqLoad {
        destination_xmm: u8,
        base: u8,
        disp: i32,
    },
    VmovqStore {
        base: u8,
        disp: i32,
        source_xmm: u8,
    },
    VmovdLoad {
        destination_xmm: u8,
        base: u8,
        disp: i32,
    },
    VmovdStore {
        base: u8,
        disp: i32,
        source_xmm: u8,
    },
    VmovqFromGpr {
        destination_xmm: u8,
        source_gpr: u8,
    },
    VmovqToGpr {
        destination_gpr: u8,
        source_xmm: u8,
    },
    Vpextrq {
        destination_gpr: u8,
        source_xmm: u8,
        lane: u8,
    },
    Vpinsrq {
        destination_xmm: u8,
        source_xmm: u8,
        source_gpr: u8,
        lane: u8,
    },
    Vpxor {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpaddw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpsubw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmullw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmulhw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmulhrsw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpcmpeqw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpaddb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpaddd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpaddq {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpsubq {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpminsw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmaxsw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpaddusb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpsubusb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpaddsb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpsubsb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpaddsw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpsubsw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpaddusw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpsubusw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpminsb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmaxsb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpminuw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmaxuw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpminsd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmaxsd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpminud {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmaxud {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpavgb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpavgw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmulhuw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpcmpeqq {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpcmpgtq {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpcmpgtw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpshufb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpcmpeqb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpcmpgtb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpsubb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpminub {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmaxub {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpcmpeqd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpcmpgtd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpand {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpandn {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpor {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpabsw {
        destination_xmm: u8,
        source_xmm: u8,
    },
    Vpabsb {
        destination_xmm: u8,
        source_xmm: u8,
    },
    Vpabsd {
        destination_xmm: u8,
        source_xmm: u8,
    },
    VpsrawImm {
        destination_xmm: u8,
        source_xmm: u8,
        count: u8,
    },
    VpsllwImm {
        destination_xmm: u8,
        source_xmm: u8,
        count: u8,
    },
    VpsrlwImm {
        destination_xmm: u8,
        source_xmm: u8,
        count: u8,
    },
    VpsllqImm {
        destination_xmm: u8,
        source_xmm: u8,
        count: u8,
    },
    VpsrlqImm {
        destination_xmm: u8,
        source_xmm: u8,
        count: u8,
    },
    VpslldImm {
        destination_xmm: u8,
        source_xmm: u8,
        count: u8,
    },
    VpsradImm {
        destination_xmm: u8,
        source_xmm: u8,
        count: u8,
    },
    VpsrldImm {
        destination_xmm: u8,
        source_xmm: u8,
        count: u8,
    },
    VpslldqImm {
        destination_xmm: u8,
        source_xmm: u8,
        count: u8,
    },
    VpsrldqImm {
        destination_xmm: u8,
        source_xmm: u8,
        count: u8,
    },
    Vpextrw {
        destination_gpr: u8,
        source_xmm: u8,
        lane: u8,
    },
    Vpinsrw {
        destination_xmm: u8,
        source_xmm: u8,
        source_gpr: u8,
        lane: u8,
    },
    MovabsGprImm64 {
        destination_gpr: u8,
        immediate: u64,
    },
    Vpunpcklbw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpunpckhbw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpunpcklwd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpunpckhwd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpunpckldq {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpunpckhdq {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpunpcklqdq {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpunpckhqdq {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmovsxwd {
        destination_xmm: u8,
        source_xmm: u8,
    },
    Vpmovzxbw {
        destination_xmm: u8,
        source_xmm: u8,
    },
    Vpmaddwd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmulld {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpsubd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vphaddd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpackssdw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpackuswb {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vaddps {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vsubps {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vmulps {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vdivps {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vaddpd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vsubpd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vmulpd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vdivpd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vcmpps {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
        predicate: u8,
    },
    Vcmppd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
        predicate: u8,
    },
    Vsqrtps {
        destination_xmm: u8,
        source_xmm: u8,
    },
    Vsqrtpd {
        destination_xmm: u8,
        source_xmm: u8,
    },
    VmovapsReg {
        destination_xmm: u8,
        source_xmm: u8,
    },
    Vpclmulqdq {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
        high: bool,
    },
    Vfmadd231ps {
        destination_xmm: u8,
        a_xmm: u8,
        b_xmm: u8,
    },
    Vfmadd132ps {
        destination_xmm: u8,
        c_xmm: u8,
        b_xmm: u8,
    },
    Vfmadd231pd {
        destination_xmm: u8,
        a_xmm: u8,
        b_xmm: u8,
    },
    Vfmadd132pd {
        destination_xmm: u8,
        c_xmm: u8,
        b_xmm: u8,
    },
    Vzeroupper,
    VmovupsYmmLoad {
        destination_ymm: u8,
        base: u8,
        disp: i32,
    },
    VmovupsYmmStore {
        base: u8,
        disp: i32,
        source_ymm: u8,
    },
    VmovapsYmmReg {
        destination_ymm: u8,
        source_ymm: u8,
    },
    VbroadcastssYmm {
        destination_ymm: u8,
        source_xmm: u8,
    },
    VaddpsYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VsubpsYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VmulpsYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    Vfmadd231psYmm {
        destination_ymm: u8,
        a_ymm: u8,
        b_ymm: u8,
    },
    Vfmadd132psYmm {
        destination_ymm: u8,
        c_ymm: u8,
        b_ymm: u8,
    },
    Vextractf128Hi {
        destination_xmm: u8,
        source_ymm: u8,
    },
    Vhaddps {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
}

#[derive(Clone, Copy)]
struct VexSpec {
    map: u8, // 1 = 0F, 2 = 0F38, 3 = 0F3A
    pp: u8,  // 0 = none, 1 = 66, 2 = F3, 3 = F2
    w: bool,
    vvvv: u8,
    opcode: u8,
    reg: u8,
    rm: u8,
    mem_disp: Option<i32>,
    imm8: Option<u8>,
}

impl Instruction {
    fn vex_spec(self) -> Option<VexSpec> {
        let reg_bin = |pp: u8, opcode: u8, dst: u8, lhs: u8, rhs: u8| {
            Some(VexSpec {
                map: 1,
                pp,
                w: false,
                vvvv: lhs,
                opcode,
                reg: dst,
                rm: rhs,
                mem_disp: None,
                imm8: None,
            })
        };
        let mem = |pp: u8, opcode: u8, reg: u8, base: u8, disp: i32| {
            Some(VexSpec {
                map: 1,
                pp,
                w: false,
                vvvv: 0,
                opcode,
                reg,
                rm: base,
                mem_disp: Some(disp),
                imm8: None,
            })
        };
        match self {
            Self::VmovdquLoad {
                destination_xmm,
                base,
                disp,
            } => mem(2, 0x6f, destination_xmm, base, disp),
            Self::VmovdquStore {
                base,
                disp,
                source_xmm,
            } => mem(2, 0x7f, source_xmm, base, disp),
            Self::VmovqLoad {
                destination_xmm,
                base,
                disp,
            } => mem(2, 0x7e, destination_xmm, base, disp),
            Self::VmovqStore {
                base,
                disp,
                source_xmm,
            } => mem(1, 0xd6, source_xmm, base, disp),
            Self::VmovdLoad {
                destination_xmm,
                base,
                disp,
            } => mem(1, 0x6e, destination_xmm, base, disp),
            Self::VmovdStore {
                base,
                disp,
                source_xmm,
            } => mem(1, 0x7e, source_xmm, base, disp),
            Self::VmovqFromGpr {
                destination_xmm,
                source_gpr,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: true,
                vvvv: 0,
                opcode: 0x6e,
                reg: destination_xmm,
                rm: source_gpr,
                mem_disp: None,
                imm8: None,
            }),
            Self::VmovqToGpr {
                destination_gpr,
                source_xmm,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: true,
                vvvv: 0,
                opcode: 0x7e,
                reg: source_xmm,
                rm: destination_gpr,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpextrq {
                destination_gpr,
                source_xmm,
                lane,
            } => Some(VexSpec {
                map: 3,
                pp: 1,
                w: true,
                vvvv: 0,
                opcode: 0x16,
                reg: source_xmm,
                rm: destination_gpr,
                mem_disp: None,
                imm8: Some(lane),
            }),
            Self::Vpinsrq {
                destination_xmm,
                source_xmm,
                source_gpr,
                lane,
            } => Some(VexSpec {
                map: 3,
                pp: 1,
                w: true,
                vvvv: source_xmm,
                opcode: 0x22,
                reg: destination_xmm,
                rm: source_gpr,
                mem_disp: None,
                imm8: Some(lane),
            }),
            Self::Vpxor {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xef, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xfd, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xf9, destination_xmm, left_xmm, right_xmm),
            Self::Vpmullw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xd5, destination_xmm, left_xmm, right_xmm),
            Self::Vpmulhw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe5, destination_xmm, left_xmm, right_xmm),
            Self::Vpmulhrsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x0b,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpcmpeqw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x75, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xfc, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xfe, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xd4, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xfb, destination_xmm, left_xmm, right_xmm),
            Self::Vpminsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xea, destination_xmm, left_xmm, right_xmm),
            Self::Vpmaxsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xee, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddusb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xdc, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubusb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xd8, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddsb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xec, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubsb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe8, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xed, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubsw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe9, destination_xmm, left_xmm, right_xmm),
            Self::Vpaddusw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xdd, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubusw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xd9, destination_xmm, left_xmm, right_xmm),
            Self::Vpminsb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x38,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmaxsb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3c,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpminuw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3a,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmaxuw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3e,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpminsd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x39,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmaxsd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3d,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpminud {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3b,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmaxud {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x3f,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpavgb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe0, destination_xmm, left_xmm, right_xmm),
            Self::Vpavgw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe3, destination_xmm, left_xmm, right_xmm),
            Self::Vpmulhuw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xe4, destination_xmm, left_xmm, right_xmm),
            Self::Vpcmpeqq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x29,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpcmpgtq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x37,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpcmpgtw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x65, destination_xmm, left_xmm, right_xmm),
            Self::Vpshufb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpcmpeqb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x74, destination_xmm, left_xmm, right_xmm),
            Self::Vpcmpgtb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x64, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xf8, destination_xmm, left_xmm, right_xmm),
            Self::Vpminub {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xda, destination_xmm, left_xmm, right_xmm),
            Self::Vpmaxub {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xde, destination_xmm, left_xmm, right_xmm),
            Self::Vpcmpeqd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x76, destination_xmm, left_xmm, right_xmm),
            Self::Vpcmpgtd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x66, destination_xmm, left_xmm, right_xmm),
            Self::Vpand {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xdb, destination_xmm, left_xmm, right_xmm),
            Self::Vpandn {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xdf, destination_xmm, left_xmm, right_xmm),
            Self::Vpor {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xeb, destination_xmm, left_xmm, right_xmm),
            Self::Vpabsw {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1d,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpabsb {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1c,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpabsd {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x1e,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VpsrawImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x71,
                reg: 4,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsllwImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x71,
                reg: 6,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsrlwImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x71,
                reg: 2,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsllqImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x73,
                reg: 6,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsrlqImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x73,
                reg: 2,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpslldImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x72,
                reg: 6,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsradImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x72,
                reg: 4,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsrldImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x72,
                reg: 2,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpslldqImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x73,
                reg: 7,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::VpsrldqImm {
                destination_xmm,
                source_xmm,
                count,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: destination_xmm,
                opcode: 0x73,
                reg: 3,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(count),
            }),
            Self::Vpextrw {
                destination_gpr,
                source_xmm,
                lane,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0xc5,
                reg: destination_gpr,
                rm: source_xmm,
                mem_disp: None,
                imm8: Some(lane),
            }),
            Self::Vpinsrw {
                destination_xmm,
                source_xmm,
                source_gpr,
                lane,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: source_xmm,
                opcode: 0xc4,
                reg: destination_xmm,
                rm: source_gpr,
                mem_disp: None,
                imm8: Some(lane),
            }),
            Self::Vpunpcklbw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x60, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpckhbw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x68, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpcklwd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x61, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpckhwd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x69, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpckldq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x62, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpckhdq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x6a, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpcklqdq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x6c, destination_xmm, left_xmm, right_xmm),
            Self::Vpunpckhqdq {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x6d, destination_xmm, left_xmm, right_xmm),
            Self::Vpmovsxwd {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x23,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmovzxbw {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x30,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpmaddwd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xf5, destination_xmm, left_xmm, right_xmm),
            Self::Vpsubd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0xfa, destination_xmm, left_xmm, right_xmm),
            Self::Vpmulld {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x40,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vphaddd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x02,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpackssdw {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x6b, destination_xmm, left_xmm, right_xmm),
            Self::Vpackuswb {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x67, destination_xmm, left_xmm, right_xmm),
            Self::Vaddps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(0, 0x58, destination_xmm, left_xmm, right_xmm),
            Self::Vsubps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(0, 0x5c, destination_xmm, left_xmm, right_xmm),
            Self::Vmulps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(0, 0x59, destination_xmm, left_xmm, right_xmm),
            Self::Vdivps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(0, 0x5e, destination_xmm, left_xmm, right_xmm),
            Self::Vaddpd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x58, destination_xmm, left_xmm, right_xmm),
            Self::Vsubpd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x5c, destination_xmm, left_xmm, right_xmm),
            Self::Vmulpd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x59, destination_xmm, left_xmm, right_xmm),
            Self::Vdivpd {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(1, 0x5e, destination_xmm, left_xmm, right_xmm),
            Self::Vcmpps {
                destination_xmm,
                left_xmm,
                right_xmm,
                predicate,
            } => (predicate < 32).then_some(VexSpec {
                map: 1,
                pp: 0,
                w: false,
                vvvv: left_xmm,
                opcode: 0xc2,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: Some(predicate),
            }),
            Self::Vcmppd {
                destination_xmm,
                left_xmm,
                right_xmm,
                predicate,
            } => (predicate < 32).then_some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0xc2,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: Some(predicate),
            }),
            Self::Vsqrtps {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                map: 1,
                pp: 0,
                w: false,
                vvvv: 0,
                opcode: 0x51,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vsqrtpd {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                map: 1,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x51,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VmovapsReg {
                destination_xmm,
                source_xmm,
            } => Some(VexSpec {
                map: 1,
                pp: 0,
                w: false,
                vvvv: 0,
                opcode: 0x28,
                reg: destination_xmm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vpclmulqdq {
                destination_xmm,
                left_xmm,
                right_xmm,
                high,
            } => Some(VexSpec {
                map: 3,
                pp: 1,
                w: false,
                vvvv: left_xmm,
                opcode: 0x44,
                reg: destination_xmm,
                rm: right_xmm,
                mem_disp: None,
                imm8: Some(if high { 0x11 } else { 0 }),
            }),
            Self::Vfmadd231ps {
                destination_xmm,
                a_xmm,
                b_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: a_xmm,
                opcode: 0xb8,
                reg: destination_xmm,
                rm: b_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vfmadd132ps {
                destination_xmm,
                c_xmm,
                b_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: c_xmm,
                opcode: 0x98,
                reg: destination_xmm,
                rm: b_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vfmadd231pd {
                destination_xmm,
                a_xmm,
                b_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: true,
                vvvv: a_xmm,
                opcode: 0xb8,
                reg: destination_xmm,
                rm: b_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vfmadd132pd {
                destination_xmm,
                c_xmm,
                b_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: true,
                vvvv: c_xmm,
                opcode: 0x98,
                reg: destination_xmm,
                rm: b_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VmovupsYmmLoad {
                destination_ymm,
                base,
                disp,
            } => mem(0, 0x10, destination_ymm, base, disp),
            Self::VmovupsYmmStore {
                base,
                disp,
                source_ymm,
            } => mem(0, 0x11, source_ymm, base, disp),
            Self::VmovapsYmmReg {
                destination_ymm,
                source_ymm,
            } => reg_bin(0, 0x28, destination_ymm, 0, source_ymm),
            Self::VbroadcastssYmm {
                destination_ymm,
                source_xmm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x18,
                reg: destination_ymm,
                rm: source_xmm,
                mem_disp: None,
                imm8: None,
            }),
            Self::VaddpsYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin(0, 0x58, destination_ymm, left_ymm, right_ymm),
            Self::VsubpsYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin(0, 0x5c, destination_ymm, left_ymm, right_ymm),
            Self::VmulpsYmm {
                destination_ymm,
                left_ymm,
                right_ymm,
            } => reg_bin(0, 0x59, destination_ymm, left_ymm, right_ymm),
            Self::Vfmadd231psYmm {
                destination_ymm,
                a_ymm,
                b_ymm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: a_ymm,
                opcode: 0xb8,
                reg: destination_ymm,
                rm: b_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vfmadd132psYmm {
                destination_ymm,
                c_ymm,
                b_ymm,
            } => Some(VexSpec {
                map: 2,
                pp: 1,
                w: false,
                vvvv: c_ymm,
                opcode: 0x98,
                reg: destination_ymm,
                rm: b_ymm,
                mem_disp: None,
                imm8: None,
            }),
            Self::Vextractf128Hi {
                destination_xmm,
                source_ymm,
            } => Some(VexSpec {
                map: 3,
                pp: 1,
                w: false,
                vvvv: 0,
                opcode: 0x19,
                reg: source_ymm,
                rm: destination_xmm,
                mem_disp: None,
                imm8: Some(1),
            }),
            Self::Vhaddps {
                destination_xmm,
                left_xmm,
                right_xmm,
            } => reg_bin(3, 0x7c, destination_xmm, left_xmm, right_xmm),
            _ => None,
        }
    }

    fn is_vex256(self) -> bool {
        matches!(
            self,
            Self::VmovupsYmmLoad { .. }
                | Self::VmovupsYmmStore { .. }
                | Self::VmovapsYmmReg { .. }
                | Self::VbroadcastssYmm { .. }
                | Self::VaddpsYmm { .. }
                | Self::VsubpsYmm { .. }
                | Self::VmulpsYmm { .. }
                | Self::Vfmadd231psYmm { .. }
                | Self::Vfmadd132psYmm { .. }
                | Self::Vextractf128Hi { .. }
        )
    }

    fn encode_vex(spec: VexSpec, is_256: bool, output: &mut Vec<u8>) -> Option<()> {
        if spec.reg >= 16 || spec.rm >= 16 || spec.vvvv >= 16 {
            return None;
        }
        match spec.opcode {
            0x71 if spec.imm8.is_some_and(|c| c >= 16) => return None,
            0x73 if matches!(spec.reg, 3 | 7) && spec.imm8.is_some_and(|c| c >= 16) => return None,
            0x73 if matches!(spec.reg, 2 | 6) && spec.imm8.is_some_and(|c| c >= 64) => return None,
            0x72 if spec.imm8.is_some_and(|c| c >= 32) => return None,
            0xc4 | 0xc5 if spec.imm8.is_some_and(|l| l >= 8) => return None,
            0x22 if spec.imm8.is_some_and(|l| l >= 2) => return None,
            _ => {}
        }
        let inv_r = ((spec.reg >> 3) ^ 1) << 7;
        let inv_vvvv = ((!spec.vvvv) & 0x0f) << 3;
        let l_bit = u8::from(is_256) << 2;
        if spec.map == 1 && !spec.w && spec.rm < 8 {
            output.extend([0xc5, inv_r | inv_vvvv | l_bit | spec.pp]);
        } else {
            let inv_b = ((spec.rm >> 3) ^ 1) << 5;
            let b1 = inv_r | 0x40 | inv_b | spec.map;
            let b2 = (u8::from(spec.w) << 7) | inv_vvvv | l_bit | spec.pp;
            output.extend([0xc4, b1, b2]);
        }
        output.push(spec.opcode);
        let low_rm = spec.rm & 7;
        match spec.mem_disp {
            None => {
                output.push(0xc0 | ((spec.reg & 7) << 3) | low_rm);
            }
            Some(disp) => {
                let (mode, disp_len) = if disp == 0 && low_rm != 5 {
                    (0_u8, 0_usize)
                } else if i8::try_from(disp).is_ok() {
                    (1, 1)
                } else {
                    (2, 4)
                };
                output.push((mode << 6) | ((spec.reg & 7) << 3) | low_rm);
                if low_rm == 4 {
                    output.push(0x24);
                }
                match disp_len {
                    0 => {}
                    1 => output.push((disp as i8) as u8),
                    4 => output.extend(disp.to_le_bytes()),
                    _ => unreachable!(),
                }
            }
        }
        if let Some(imm) = spec.imm8 {
            output.push(imm);
        }
        Some(())
    }

    fn decode_vex(bytes: &[u8]) -> Option<(Self, &[u8])> {
        if bytes.starts_with(&[0xc5, 0xf8, 0x77]) {
            return Some((Self::Vzeroupper, &bytes[3..]));
        }
        let (&lead, rest) = bytes.split_first()?;
        let (map, r_high, b_high, w, is_256, vvvv, pp, after_vex) = match lead {
            0xc5 => {
                let (&b1, tail) = rest.split_first()?;
                let is_256 = (b1 & 0x04) != 0;
                let r_high = ((b1 >> 7) ^ 1) << 3;
                let vvvv = (!(b1 >> 3)) & 0x0f;
                (1_u8, r_high, 0_u8, false, is_256, vvvv, b1 & 3, tail)
            }
            0xc4 => {
                let (&b1, tail) = rest.split_first()?;
                let (&b2, tail) = tail.split_first()?;
                if (b1 & 0x40) == 0 {
                    return None; // X=0 (~X=1) required
                }
                let map = b1 & 0x1f;
                let r_high = ((b1 >> 7) ^ 1) << 3;
                let b_high = (((b1 >> 5) & 1) ^ 1) << 3;
                let w = (b2 >> 7) != 0;
                let is_256 = (b2 & 0x04) != 0;
                let vvvv = (!(b2 >> 3)) & 0x0f;
                let pp = b2 & 3;
                if map == 1 && !w && b_high == 0 {
                    return None; // Non-canonical 3-byte VEX when 2-byte applies
                }
                (map, r_high, b_high, w, is_256, vvvv, pp, tail)
            }
            _ => return None,
        };
        let (&opcode, after_op) = after_vex.split_first()?;
        let (&modrm, after_modrm) = after_op.split_first()?;
        let mode = modrm >> 6;
        let reg = r_high | ((modrm >> 3) & 7);
        let rm = b_high | (modrm & 7);
        let low_rm = rm & 7;
        if mode == 3 {
            if is_256 {
                let (instruction, tail) = match (map, pp, w, opcode) {
                    (1, 0, false, 0x58) => (
                        Self::VaddpsYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 0, false, 0x5c) => (
                        Self::VsubpsYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 0, false, 0x59) => (
                        Self::VmulpsYmm {
                            destination_ymm: reg,
                            left_ymm: vvvv,
                            right_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (1, 0, false, 0x28) if vvvv == 0 => (
                        Self::VmovapsYmmReg {
                            destination_ymm: reg,
                            source_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x18) if vvvv == 0 => (
                        Self::VbroadcastssYmm {
                            destination_ymm: reg,
                            source_xmm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0xb8) => (
                        Self::Vfmadd231psYmm {
                            destination_ymm: reg,
                            a_ymm: vvvv,
                            b_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (2, 1, false, 0x98) => (
                        Self::Vfmadd132psYmm {
                            destination_ymm: reg,
                            c_ymm: vvvv,
                            b_ymm: rm,
                        },
                        after_modrm,
                    ),
                    (3, 1, false, 0x19) if vvvv == 0 => {
                        let (&imm, tail) = after_modrm.split_first()?;
                        if imm != 1 {
                            return None;
                        }
                        (
                            Self::Vextractf128Hi {
                                destination_xmm: rm,
                                source_ymm: reg,
                            },
                            tail,
                        )
                    }
                    _ => return None,
                };
                return Some((instruction, tail));
            }
            let (instruction, tail) = match (map, pp, w, opcode) {
                (3, 1, false, 0x44) => {
                    let (&halves, tail) = after_modrm.split_first()?;
                    let high = match halves {
                        0x00 => false,
                        0x11 => true,
                        _ => return None,
                    };
                    (
                        Self::Vpclmulqdq {
                            destination_xmm: reg,
                            left_xmm: vvvv,
                            right_xmm: rm,
                            high,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0xef) => (
                    Self::Vpxor {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xfd) => (
                    Self::Vpaddw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xfe) => (
                    Self::Vpaddd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xd4) => (
                    Self::Vpaddq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xfb) => (
                    Self::Vpsubq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x58) => (
                    Self::Vaddps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x5c) => (
                    Self::Vsubps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x59) => (
                    Self::Vmulps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x5e) => (
                    Self::Vdivps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x58) => (
                    Self::Vaddpd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x5c) => (
                    Self::Vsubpd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x59) => (
                    Self::Vmulpd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x5e) => (
                    Self::Vdivpd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0xc2) => {
                    let (&predicate, tail) = after_modrm.split_first()?;
                    if predicate >= 32 {
                        return None;
                    }
                    (
                        Self::Vcmpps {
                            destination_xmm: reg,
                            left_xmm: vvvv,
                            right_xmm: rm,
                            predicate,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0xc2) => {
                    let (&predicate, tail) = after_modrm.split_first()?;
                    if predicate >= 32 {
                        return None;
                    }
                    (
                        Self::Vcmppd {
                            destination_xmm: reg,
                            left_xmm: vvvv,
                            right_xmm: rm,
                            predicate,
                        },
                        tail,
                    )
                }
                (1, 0, false, 0x51) if vvvv == 0 => (
                    Self::Vsqrtps {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x51) if vvvv == 0 => (
                    Self::Vsqrtpd {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 0, false, 0x28) if vvvv == 0 => (
                    Self::VmovapsReg {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0xb8) => (
                    Self::Vfmadd231ps {
                        destination_xmm: reg,
                        a_xmm: vvvv,
                        b_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x98) => (
                    Self::Vfmadd132ps {
                        destination_xmm: reg,
                        c_xmm: vvvv,
                        b_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, true, 0xb8) => (
                    Self::Vfmadd231pd {
                        destination_xmm: reg,
                        a_xmm: vvvv,
                        b_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, true, 0x98) => (
                    Self::Vfmadd132pd {
                        destination_xmm: reg,
                        c_xmm: vvvv,
                        b_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xf9) => (
                    Self::Vpsubw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xd5) => (
                    Self::Vpmullw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe5) => (
                    Self::Vpmulhw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x0b) => (
                    Self::Vpmulhrsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x75) => (
                    Self::Vpcmpeqw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xfc) => (
                    Self::Vpaddb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xea) => (
                    Self::Vpminsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xee) => (
                    Self::Vpmaxsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xdc) => (
                    Self::Vpaddusb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xd8) => (
                    Self::Vpsubusb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xec) => (
                    Self::Vpaddsb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe8) => (
                    Self::Vpsubsb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xed) => (
                    Self::Vpaddsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe9) => (
                    Self::Vpsubsw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xdd) => (
                    Self::Vpaddusw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xd9) => (
                    Self::Vpsubusw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x38) => (
                    Self::Vpminsb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3c) => (
                    Self::Vpmaxsb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3a) => (
                    Self::Vpminuw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3e) => (
                    Self::Vpmaxuw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x39) => (
                    Self::Vpminsd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3d) => (
                    Self::Vpmaxsd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3b) => (
                    Self::Vpminud {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x3f) => (
                    Self::Vpmaxud {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe0) => (
                    Self::Vpavgb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe3) => (
                    Self::Vpavgw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xe4) => (
                    Self::Vpmulhuw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x29) => (
                    Self::Vpcmpeqq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x37) => (
                    Self::Vpcmpgtq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x65) => (
                    Self::Vpcmpgtw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x00) => (
                    Self::Vpshufb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x74) => (
                    Self::Vpcmpeqb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x64) => (
                    Self::Vpcmpgtb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xf8) => (
                    Self::Vpsubb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xda) => (
                    Self::Vpminub {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xde) => (
                    Self::Vpmaxub {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x76) => (
                    Self::Vpcmpeqd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x66) => (
                    Self::Vpcmpgtd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xdb) => (
                    Self::Vpand {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xdf) => (
                    Self::Vpandn {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xeb) => (
                    Self::Vpor {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x1d) if vvvv == 0 => (
                    Self::Vpabsw {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x1c) if vvvv == 0 => (
                    Self::Vpabsb {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x1e) if vvvv == 0 => (
                    Self::Vpabsd {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x61) => (
                    Self::Vpunpcklwd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x69) => (
                    Self::Vpunpckhwd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x62) => (
                    Self::Vpunpckldq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x6a) => (
                    Self::Vpunpckhdq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x6c) => (
                    Self::Vpunpcklqdq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x6d) => (
                    Self::Vpunpckhqdq {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xf5) => (
                    Self::Vpmaddwd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x40) => (
                    Self::Vpmulld {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0xfa) => (
                    Self::Vpsubd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 3, false, 0x7c) => (
                    Self::Vhaddps {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x02) => (
                    Self::Vphaddd {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x6b) => (
                    Self::Vpackssdw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x67) => (
                    Self::Vpackuswb {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x71) if reg == 4 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 16 {
                        return None;
                    }
                    (
                        Self::VpsrawImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x71) if reg == 6 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 16 {
                        return None;
                    }
                    (
                        Self::VpsllwImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x71) if reg == 2 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 16 {
                        return None;
                    }
                    (
                        Self::VpsrlwImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x73) if reg == 6 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 64 {
                        return None;
                    }
                    (
                        Self::VpsllqImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x73) if reg == 2 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 64 {
                        return None;
                    }
                    (
                        Self::VpsrlqImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x72) if reg == 6 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 32 {
                        return None;
                    }
                    (
                        Self::VpslldImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x72) if reg == 4 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 32 {
                        return None;
                    }
                    (
                        Self::VpsradImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x72) if reg == 2 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 32 {
                        return None;
                    }
                    (
                        Self::VpsrldImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x73) if reg == 7 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 16 {
                        return None;
                    }
                    (
                        Self::VpslldqImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x73) if reg == 3 => {
                    let (&count, tail) = after_modrm.split_first()?;
                    if count >= 16 {
                        return None;
                    }
                    (
                        Self::VpsrldqImm {
                            destination_xmm: vvvv,
                            source_xmm: rm,
                            count,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0xc5) if vvvv == 0 => {
                    let (&lane, tail) = after_modrm.split_first()?;
                    if lane >= 8 {
                        return None;
                    }
                    (
                        Self::Vpextrw {
                            destination_gpr: reg,
                            source_xmm: rm,
                            lane,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0xc4) => {
                    let (&lane, tail) = after_modrm.split_first()?;
                    if lane >= 8 {
                        return None;
                    }
                    (
                        Self::Vpinsrw {
                            destination_xmm: reg,
                            source_xmm: vvvv,
                            source_gpr: rm,
                            lane,
                        },
                        tail,
                    )
                }
                (1, 1, false, 0x60) => (
                    Self::Vpunpcklbw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, false, 0x68) => (
                    Self::Vpunpckhbw {
                        destination_xmm: reg,
                        left_xmm: vvvv,
                        right_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x23) if vvvv == 0 => (
                    Self::Vpmovsxwd {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (2, 1, false, 0x30) if vvvv == 0 => (
                    Self::Vpmovzxbw {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    after_modrm,
                ),
                (1, 1, true, 0x6e) if vvvv == 0 => (
                    Self::VmovqFromGpr {
                        destination_xmm: reg,
                        source_gpr: rm,
                    },
                    after_modrm,
                ),
                (1, 1, true, 0x7e) if vvvv == 0 => (
                    Self::VmovqToGpr {
                        destination_gpr: rm,
                        source_xmm: reg,
                    },
                    after_modrm,
                ),
                (3, 1, true, 0x16) if vvvv == 0 => {
                    let (&lane, tail) = after_modrm.split_first()?;
                    if lane >= 2 {
                        return None;
                    }
                    (
                        Self::Vpextrq {
                            destination_gpr: rm,
                            source_xmm: reg,
                            lane,
                        },
                        tail,
                    )
                }
                (3, 1, true, 0x22) => {
                    let (&lane, tail) = after_modrm.split_first()?;
                    if lane >= 2 {
                        return None;
                    }
                    (
                        Self::Vpinsrq {
                            destination_xmm: reg,
                            source_xmm: vvvv,
                            source_gpr: rm,
                            lane,
                        },
                        tail,
                    )
                }
                _ => return None,
            };
            return Some((instruction, tail));
        }
        if vvvv != 0 || w {
            return None;
        }
        let after_sib = if low_rm == 4 {
            let (&sib, tail) = after_modrm.split_first()?;
            if sib != 0x24 {
                return None;
            }
            tail
        } else {
            after_modrm
        };
        let (disp, tail) = match (mode, low_rm) {
            (0, 5) => return None,
            (0, _) => (0_i32, after_sib),
            (1, _) => {
                let (&d8, tail) = after_sib.split_first()?;
                let disp = i32::from(d8 as i8);
                if disp == 0 && low_rm != 5 {
                    return None; // Must use mod=0 when disp==0 and base!=rbp/r13
                }
                (disp, tail)
            }
            (2, _) => {
                let (d_bytes, tail) = after_sib.split_at_checked(4)?;
                let disp = i32::from_le_bytes([d_bytes[0], d_bytes[1], d_bytes[2], d_bytes[3]]);
                if i8::try_from(disp).is_ok() {
                    return None; // Must use mod=0 or mod=1
                }
                (disp, tail)
            }
            _ => return None,
        };
        let instruction = match (is_256, map, pp, opcode) {
            (true, 1, 0, 0x10) => Self::VmovupsYmmLoad {
                destination_ymm: reg,
                base: rm,
                disp,
            },
            (true, 1, 0, 0x11) => Self::VmovupsYmmStore {
                base: rm,
                disp,
                source_ymm: reg,
            },
            (false, 1, 2, 0x6f) => Self::VmovdquLoad {
                destination_xmm: reg,
                base: rm,
                disp,
            },
            (false, 1, 2, 0x7f) => Self::VmovdquStore {
                base: rm,
                disp,
                source_xmm: reg,
            },
            (false, 1, 2, 0x7e) => Self::VmovqLoad {
                destination_xmm: reg,
                base: rm,
                disp,
            },
            (false, 1, 1, 0xd6) => Self::VmovqStore {
                base: rm,
                disp,
                source_xmm: reg,
            },
            (false, 1, 1, 0x6e) => Self::VmovdLoad {
                destination_xmm: reg,
                base: rm,
                disp,
            },
            (false, 1, 1, 0x7e) => Self::VmovdStore {
                base: rm,
                disp,
                source_xmm: reg,
            },
            _ => return None,
        };
        Some((instruction, tail))
    }
}

impl Instruction {
    /// Append one instruction. Invalid register numbers or immediates leave the output intact.
    pub fn encode(self, output: &mut Vec<u8>) -> Option<()> {
        if matches!(self, Self::Vzeroupper) {
            output.extend([0xc5, 0xf8, 0x77]);
            return Some(());
        }
        if let Self::MovabsGprImm64 {
            destination_gpr,
            immediate,
        } = self
        {
            if destination_gpr >= 16 {
                return None;
            }
            output.push(0x48 | (destination_gpr >> 3));
            output.push(0xb8 | (destination_gpr & 7));
            output.extend(immediate.to_le_bytes());
            return Some(());
        }
        if let Some(vex) = self.vex_spec() {
            return Self::encode_vex(vex, self.is_vex256(), output);
        }
        if let Self::StoreDwordFromGpr { base, source_gpr } = self {
            if base >= 16 || source_gpr >= 16 {
                return None;
            }
            let rex = 0x40 | ((source_gpr >> 3) << 2) | (base >> 3);
            if rex != 0x40 {
                output.push(rex);
            }
            let low_rm = base & 7;
            let mode = u8::from(low_rm == 5);
            output.extend([0x89, (mode << 6) | ((source_gpr & 7) << 3) | low_rm]);
            match low_rm {
                4 => output.push(0x24),
                5 => output.push(0),
                _ => {}
            }
            return Some(());
        }
        if let Self::AbsWordsSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MulHighRoundScaleWords {
            destination_xmm,
            source_xmm,
        }
        | Self::MinBytesSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MaxBytesSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MinWordsUnsigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MaxWordsUnsigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MinDoublewordsSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MaxDoublewordsSigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MinDoublewordsUnsigned {
            destination_xmm,
            source_xmm,
        }
        | Self::MaxDoublewordsUnsigned {
            destination_xmm,
            source_xmm,
        }
        | Self::CompareEqualQuadwords {
            destination_xmm,
            source_xmm,
        }
        | Self::CompareGreaterQuadwordsSigned {
            destination_xmm,
            source_xmm,
        } = self
        {
            if destination_xmm >= 16 || source_xmm >= 16 {
                return None;
            }
            let op3 = match self {
                Self::AbsWordsSigned { .. } => 0x1d,
                Self::MulHighRoundScaleWords { .. } => 0x0b,
                Self::CompareEqualQuadwords { .. } => 0x29,
                Self::CompareGreaterQuadwordsSigned { .. } => 0x37,
                Self::MinBytesSigned { .. } => 0x38,
                Self::MinDoublewordsSigned { .. } => 0x39,
                Self::MinWordsUnsigned { .. } => 0x3a,
                Self::MinDoublewordsUnsigned { .. } => 0x3b,
                Self::MaxBytesSigned { .. } => 0x3c,
                Self::MaxDoublewordsSigned { .. } => 0x3d,
                Self::MaxWordsUnsigned { .. } => 0x3e,
                Self::MaxDoublewordsUnsigned { .. } => 0x3f,
                _ => unreachable!(),
            };
            output.push(0x66);
            let rex = 0x40 | ((destination_xmm >> 3) << 2) | (source_xmm >> 3);
            if rex != 0x40 {
                output.push(rex);
            }
            output.extend([
                0x0f,
                0x38,
                op3,
                0xc0 | ((destination_xmm & 7) << 3) | (source_xmm & 7),
            ]);
            return Some(());
        }
        let (prefix, opcode, reg, rm, register_operand, immediate) = match self {
            Self::LoadUnaligned {
                destination_xmm,
                base,
            } => (0xf3, 0x6f, destination_xmm, base, false, None),
            Self::StoreUnaligned { base, source_xmm } => {
                (0xf3, 0x7f, source_xmm, base, false, None)
            }
            Self::LoadQuad {
                destination_xmm,
                base,
            } => (0xf3, 0x7e, destination_xmm, base, false, None),
            Self::StoreQuad { base, source_xmm } => (0x66, 0xd6, source_xmm, base, false, None),
            Self::LoadDword {
                destination_xmm,
                base,
            } => (0x66, 0x6e, destination_xmm, base, false, None),
            Self::StoreDword { base, source_xmm } => (0x66, 0x7e, source_xmm, base, false, None),
            Self::AddWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xfd, destination_xmm, source_xmm, true, None),
            Self::SubWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xf9, destination_xmm, source_xmm, true, None),
            Self::MulLowWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xd5, destination_xmm, source_xmm, true, None),
            Self::MulHighWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe5, destination_xmm, source_xmm, true, None),
            Self::CompareEqualWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x75, destination_xmm, source_xmm, true, None),
            Self::AddBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xfc, destination_xmm, source_xmm, true, None),
            Self::AddDoublewords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xfe, destination_xmm, source_xmm, true, None),
            Self::AddQuadwords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xd4, destination_xmm, source_xmm, true, None),
            Self::SubQuadwords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xfb, destination_xmm, source_xmm, true, None),
            Self::MinWordsSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xea, destination_xmm, source_xmm, true, None),
            Self::MaxWordsSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xee, destination_xmm, source_xmm, true, None),
            Self::AddBytesUnsignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xdc, destination_xmm, source_xmm, true, None),
            Self::SubBytesUnsignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xd8, destination_xmm, source_xmm, true, None),
            Self::AddBytesSignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xec, destination_xmm, source_xmm, true, None),
            Self::SubBytesSignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe8, destination_xmm, source_xmm, true, None),
            Self::AddWordsSignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xed, destination_xmm, source_xmm, true, None),
            Self::SubWordsSignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe9, destination_xmm, source_xmm, true, None),
            Self::AddWordsUnsignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xdd, destination_xmm, source_xmm, true, None),
            Self::SubWordsUnsignedSaturating {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xd9, destination_xmm, source_xmm, true, None),
            Self::AvgBytesUnsigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe0, destination_xmm, source_xmm, true, None),
            Self::AvgWordsUnsigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe3, destination_xmm, source_xmm, true, None),
            Self::MulHighWordsUnsigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xe4, destination_xmm, source_xmm, true, None),
            Self::MulAddWordsSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xf5, destination_xmm, source_xmm, true, None),
            Self::CompareGreaterWordsSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x65, destination_xmm, source_xmm, true, None),
            Self::CompareEqualBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x74, destination_xmm, source_xmm, true, None),
            Self::CompareGreaterBytesSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x64, destination_xmm, source_xmm, true, None),
            Self::SubBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xf8, destination_xmm, source_xmm, true, None),
            Self::MinBytesUnsigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xda, destination_xmm, source_xmm, true, None),
            Self::MaxBytesUnsigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xde, destination_xmm, source_xmm, true, None),
            Self::CompareEqualDoublewords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x76, destination_xmm, source_xmm, true, None),
            Self::CompareGreaterDoublewordsSigned {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x66, destination_xmm, source_xmm, true, None),
            Self::MoveMaskBytes {
                destination_gpr,
                source_xmm,
            } => (0x66, 0xd7, destination_gpr, source_xmm, true, None),
            Self::BitwiseAndPacked {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xdb, destination_xmm, source_xmm, true, None),
            Self::BitwiseAndNotPacked {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xdf, destination_xmm, source_xmm, true, None),
            Self::BitwiseOrPacked {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xeb, destination_xmm, source_xmm, true, None),
            Self::UnpackLowBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x60, destination_xmm, source_xmm, true, None),
            Self::UnpackLowWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x61, destination_xmm, source_xmm, true, None),
            Self::UnpackHighWords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x69, destination_xmm, source_xmm, true, None),
            Self::UnpackLowDoublewords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x62, destination_xmm, source_xmm, true, None),
            Self::UnpackHighDoublewords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x6a, destination_xmm, source_xmm, true, None),
            Self::UnpackLowQuadwords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x6c, destination_xmm, source_xmm, true, None),
            Self::UnpackHighQuadwords {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x6d, destination_xmm, source_xmm, true, None),
            Self::XorPacked {
                destination_xmm,
                source_xmm,
            } => (0x66, 0xef, destination_xmm, source_xmm, true, None),
            Self::PackUnsignedSaturatingWordsToBytes {
                destination_xmm,
                source_xmm,
            } => (0x66, 0x67, destination_xmm, source_xmm, true, None),
            Self::ShiftRightArithmeticWords { xmm, count } => {
                if count >= 16 {
                    return None;
                }
                (0x66, 0x71, 4, xmm, true, Some(count))
            }
            Self::ShiftLeftWords { xmm, count } => {
                if count >= 16 {
                    return None;
                }
                (0x66, 0x71, 6, xmm, true, Some(count))
            }
            Self::ShiftRightLogicalWords { xmm, count } => {
                if count >= 16 {
                    return None;
                }
                (0x66, 0x71, 2, xmm, true, Some(count))
            }
            Self::ShiftLeftQuadwords { xmm, count } => {
                if count >= 64 {
                    return None;
                }
                (0x66, 0x73, 6, xmm, true, Some(count))
            }
            Self::ShiftRightLogicalQuadwords { xmm, count } => {
                if count >= 64 {
                    return None;
                }
                (0x66, 0x73, 2, xmm, true, Some(count))
            }
            Self::ShiftLeftDoublewords { xmm, count } => {
                if count >= 32 {
                    return None;
                }
                (0x66, 0x72, 6, xmm, true, Some(count))
            }
            Self::ShiftRightLogicalDoublewords { xmm, count } => {
                if count >= 32 {
                    return None;
                }
                (0x66, 0x72, 2, xmm, true, Some(count))
            }
            Self::ExtractWord {
                destination_gpr,
                source_xmm,
                lane,
            } => {
                if lane >= 8 {
                    return None;
                }
                (0x66, 0xc5, destination_gpr, source_xmm, true, Some(lane))
            }
            Self::InsertWord {
                destination_xmm,
                source_gpr,
                lane,
            } => {
                if lane >= 8 {
                    return None;
                }
                (0x66, 0xc4, destination_xmm, source_gpr, true, Some(lane))
            }
            _ => return None,
        };
        if reg >= 16 || rm >= 16 {
            return None;
        }
        output.push(prefix);
        let rex = 0x40 | ((reg >> 3) << 2) | (rm >> 3);
        if rex != 0x40 {
            output.push(rex);
        }
        let low_rm = rm & 7;
        // In memory operands RSP/R12 need a SIB and RBP/R13 need a displacement.
        let mode = if register_operand {
            3
        } else {
            u8::from(low_rm == 5)
        };
        output.extend([0x0f, opcode, mode << 6 | ((reg & 7) << 3) | low_rm]);
        if !register_operand {
            match low_rm {
                4 => output.push(0x24),
                5 => output.push(0),
                _ => {}
            }
        }
        if let Some(imm) = immediate {
            output.push(imm);
        }
        Some(())
    }

    /// Decode the canonical selected form and return the bytes left after it.
    pub fn decode(bytes: &[u8]) -> Option<(Self, &[u8])> {
        let (&prefix, rest_after_prefix) = bytes.split_first()?;
        if matches!(prefix, 0xc4 | 0xc5) {
            return Self::decode_vex(bytes);
        }
        if matches!(prefix, 0x48 | 0x49) {
            if let [rex @ (0x48 | 0x49), op @ 0xb8..=0xbf, imm @ ..] = bytes {
                let (imm_bytes, tail) = imm.split_at_checked(8)?;
                let immediate = u64::from_le_bytes(imm_bytes.try_into().ok()?);
                return Some((
                    Self::MovabsGprImm64 {
                        destination_gpr: ((rex & 1) << 3) | (op & 7),
                        immediate,
                    },
                    tail,
                ));
            }
            return None;
        }
        if matches!(prefix, 0x41 | 0x44 | 0x45 | 0x89) {
            let (reg_high, rm_high, rest) = match bytes {
                [rex @ (0x41 | 0x44 | 0x45), rest @ ..] => ((rex & 4) << 1, (rex & 1) << 3, rest),
                _ => (0, 0, bytes),
            };
            let [0x89, modrm, after_modrm @ ..] = rest else {
                return None;
            };
            let mode = modrm >> 6;
            let source_gpr = reg_high | ((modrm >> 3) & 7);
            let base = rm_high | (modrm & 7);
            let low_rm = base & 7;
            if mode != u8::from(low_rm == 5) {
                return None;
            }
            let tail = match low_rm {
                4 => {
                    let (&sib, tail) = after_modrm.split_first()?;
                    if sib != 0x24 {
                        return None;
                    }
                    tail
                }
                5 => {
                    let (&disp, tail) = after_modrm.split_first()?;
                    if disp != 0 {
                        return None;
                    }
                    tail
                }
                _ => after_modrm,
            };
            return Some((Self::StoreDwordFromGpr { base, source_gpr }, tail));
        }
        let bytes = rest_after_prefix;
        let (reg_high, rm_high, bytes) = match bytes {
            [rex @ (0x41 | 0x44 | 0x45), rest @ ..] => ((rex & 4) << 1, (rex & 1) << 3, rest),
            _ => (0, 0, bytes),
        };
        if let [
            0x0f,
            0x38,
            op3 @ (0x1d | 0x0b | 0x29 | 0x37 | 0x38 | 0x39 | 0x3a | 0x3b | 0x3c | 0x3d | 0x3e
            | 0x3f),
            modrm,
            rest @ ..,
        ] = bytes
        {
            if prefix == 0x66 && (modrm >> 6) == 3 {
                let destination_xmm = reg_high | ((modrm >> 3) & 7);
                let source_xmm = rm_high | (modrm & 7);
                let insn = match op3 {
                    0x1d => Self::AbsWordsSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x0b => Self::MulHighRoundScaleWords {
                        destination_xmm,
                        source_xmm,
                    },
                    0x29 => Self::CompareEqualQuadwords {
                        destination_xmm,
                        source_xmm,
                    },
                    0x37 => Self::CompareGreaterQuadwordsSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x38 => Self::MinBytesSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x39 => Self::MinDoublewordsSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3a => Self::MinWordsUnsigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3b => Self::MinDoublewordsUnsigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3c => Self::MaxBytesSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3d => Self::MaxDoublewordsSigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3e => Self::MaxWordsUnsigned {
                        destination_xmm,
                        source_xmm,
                    },
                    0x3f => Self::MaxDoublewordsUnsigned {
                        destination_xmm,
                        source_xmm,
                    },
                    _ => unreachable!(),
                };
                return Some((insn, rest));
            }
            return None;
        }
        let [0x0f, opcode, modrm, rest @ ..] = bytes else {
            return None;
        };
        let reg = reg_high | ((modrm >> 3) & 7);
        let rm = rm_high | (modrm & 7);
        if (prefix, modrm >> 6) == (0x66, 3) {
            return match opcode {
                0xfd => Some((
                    Self::AddWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xf9 => Some((
                    Self::SubWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xd5 => Some((
                    Self::MulLowWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe5 => Some((
                    Self::MulHighWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x75 => Some((
                    Self::CompareEqualWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xfc => Some((
                    Self::AddBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xfe => Some((
                    Self::AddDoublewords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xd4 => Some((
                    Self::AddQuadwords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xfb => Some((
                    Self::SubQuadwords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xea => Some((
                    Self::MinWordsSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xee => Some((
                    Self::MaxWordsSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xdc => Some((
                    Self::AddBytesUnsignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xd8 => Some((
                    Self::SubBytesUnsignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xec => Some((
                    Self::AddBytesSignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe8 => Some((
                    Self::SubBytesSignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xed => Some((
                    Self::AddWordsSignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe9 => Some((
                    Self::SubWordsSignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xdd => Some((
                    Self::AddWordsUnsignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xd9 => Some((
                    Self::SubWordsUnsignedSaturating {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe0 => Some((
                    Self::AvgBytesUnsigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe3 => Some((
                    Self::AvgWordsUnsigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xe4 => Some((
                    Self::MulHighWordsUnsigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xf5 => Some((
                    Self::MulAddWordsSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x74 => Some((
                    Self::CompareEqualBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x64 => Some((
                    Self::CompareGreaterBytesSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xf8 => Some((
                    Self::SubBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xda => Some((
                    Self::MinBytesUnsigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xde => Some((
                    Self::MaxBytesUnsigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x76 => Some((
                    Self::CompareEqualDoublewords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x66 => Some((
                    Self::CompareGreaterDoublewordsSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xd7 => Some((
                    Self::MoveMaskBytes {
                        destination_gpr: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x65 => Some((
                    Self::CompareGreaterWordsSigned {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xdb => Some((
                    Self::BitwiseAndPacked {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xdf => Some((
                    Self::BitwiseAndNotPacked {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xeb => Some((
                    Self::BitwiseOrPacked {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x60 => Some((
                    Self::UnpackLowBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x61 => Some((
                    Self::UnpackLowWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x69 => Some((
                    Self::UnpackHighWords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x62 => Some((
                    Self::UnpackLowDoublewords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x6a => Some((
                    Self::UnpackHighDoublewords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x6c => Some((
                    Self::UnpackLowQuadwords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x6d => Some((
                    Self::UnpackHighQuadwords {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0xef => Some((
                    Self::XorPacked {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x67 => Some((
                    Self::PackUnsignedSaturatingWordsToBytes {
                        destination_xmm: reg,
                        source_xmm: rm,
                    },
                    rest,
                )),
                0x71 if reg == 4 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 16)
                        .then_some((Self::ShiftRightArithmeticWords { xmm: rm, count }, tail))
                }
                0x71 if reg == 6 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 16).then_some((Self::ShiftLeftWords { xmm: rm, count }, tail))
                }
                0x71 if reg == 2 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 16).then_some((Self::ShiftRightLogicalWords { xmm: rm, count }, tail))
                }
                0x73 if reg == 6 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 64).then_some((Self::ShiftLeftQuadwords { xmm: rm, count }, tail))
                }
                0x73 if reg == 2 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 64)
                        .then_some((Self::ShiftRightLogicalQuadwords { xmm: rm, count }, tail))
                }
                0x72 if reg == 6 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 32).then_some((Self::ShiftLeftDoublewords { xmm: rm, count }, tail))
                }
                0x72 if reg == 2 => {
                    let (&count, tail) = rest.split_first()?;
                    (count < 32)
                        .then_some((Self::ShiftRightLogicalDoublewords { xmm: rm, count }, tail))
                }
                0xc5 => {
                    let (&lane, tail) = rest.split_first()?;
                    (lane < 8).then_some((
                        Self::ExtractWord {
                            destination_gpr: reg,
                            source_xmm: rm,
                            lane,
                        },
                        tail,
                    ))
                }
                0xc4 => {
                    let (&lane, tail) = rest.split_first()?;
                    (lane < 8).then_some((
                        Self::InsertWord {
                            destination_xmm: reg,
                            source_gpr: rm,
                            lane,
                        },
                        tail,
                    ))
                }
                _ => None,
            };
        }
        let rest = match (modrm >> 6, rm & 7, rest) {
            (0, 4, [0x24, tail @ ..]) | (1, 5, [0, tail @ ..]) => tail,
            (0, 0..=3 | 6..=7, tail) => tail,
            _ => return None,
        };
        let instruction = match (prefix, opcode) {
            (0xf3, 0x6f) => Self::LoadUnaligned {
                destination_xmm: reg,
                base: rm,
            },
            (0xf3, 0x7f) => Self::StoreUnaligned {
                base: rm,
                source_xmm: reg,
            },
            (0xf3, 0x7e) => Self::LoadQuad {
                destination_xmm: reg,
                base: rm,
            },
            (0x66, 0xd6) => Self::StoreQuad {
                base: rm,
                source_xmm: reg,
            },
            (0x66, 0x6e) => Self::LoadDword {
                destination_xmm: reg,
                base: rm,
            },
            (0x66, 0x7e) => Self::StoreDword {
                base: rm,
                source_xmm: reg,
            },
            _ => return None,
        };
        Some((instruction, rest))
    }
}

#[cfg(test)]
mod tests {
    use super::Instruction::*;
    use super::*;

    #[test]
    fn sse2_encodes_unaligned_addresses_and_register_extensions() {
        for (instruction, expected) in [
            (
                LoadUnaligned {
                    destination_xmm: 0,
                    base: 0,
                },
                &[0xf3, 0x0f, 0x6f, 0x00][..],
            ),
            (
                LoadUnaligned {
                    destination_xmm: 15,
                    base: 12,
                },
                &[0xf3, 0x45, 0x0f, 0x6f, 0x3c, 0x24],
            ),
            (
                StoreUnaligned {
                    base: 13,
                    source_xmm: 0,
                },
                &[0xf3, 0x41, 0x0f, 0x7f, 0x45, 0],
            ),
            (
                AddWords {
                    destination_xmm: 3,
                    source_xmm: 11,
                },
                &[0x66, 0x41, 0x0f, 0xfd, 0xdb],
            ),
            (
                LoadDword {
                    destination_xmm: 0,
                    base: 12,
                },
                &[0x66, 0x41, 0x0f, 0x6e, 0x04, 0x24],
            ),
            (
                StoreDword {
                    base: 13,
                    source_xmm: 9,
                },
                &[0x66, 0x45, 0x0f, 0x7e, 0x4d, 0x00],
            ),
        ] {
            let mut bytes = Vec::new();
            instruction.encode(&mut bytes).unwrap();
            assert_eq!(bytes, expected);
            assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
            for length in 0..bytes.len() {
                assert!(Instruction::decode(&bytes[..length]).is_none());
            }
        }
    }

    #[test]
    fn each_register_and_base_round_trips_without_aliasing() {
        for first in 0..16 {
            for second in 0..16 {
                for instruction in [
                    LoadUnaligned {
                        destination_xmm: first,
                        base: second,
                    },
                    StoreUnaligned {
                        base: second,
                        source_xmm: first,
                    },
                    AddWords {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    SubWords {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    MulLowWords {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    AddBytes {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    MinWordsSigned {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    CompareGreaterWordsSigned {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    BitwiseAndPacked {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    BitwiseAndNotPacked {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    AbsWordsSigned {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    UnpackLowBytes {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    UnpackLowWords {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    UnpackLowDoublewords {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    UnpackHighDoublewords {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    UnpackLowQuadwords {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    UnpackHighQuadwords {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    XorPacked {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    PackUnsignedSaturatingWordsToBytes {
                        destination_xmm: first,
                        source_xmm: second,
                    },
                    LoadQuad {
                        destination_xmm: first,
                        base: second,
                    },
                    StoreQuad {
                        base: second,
                        source_xmm: first,
                    },
                    LoadDword {
                        destination_xmm: first,
                        base: second,
                    },
                    StoreDword {
                        base: second,
                        source_xmm: first,
                    },
                    ShiftRightArithmeticWords {
                        xmm: first,
                        count: second & 15,
                    },
                    ExtractWord {
                        destination_gpr: first,
                        source_xmm: second,
                        lane: first & 7,
                    },
                    InsertWord {
                        destination_xmm: first,
                        source_gpr: second,
                        lane: second & 7,
                    },
                ] {
                    let mut bytes = Vec::new();
                    instruction.encode(&mut bytes).unwrap();
                    bytes.push(0xcc);
                    assert_eq!(
                        Instruction::decode(&bytes),
                        Some((instruction, &[0xcc][..]))
                    );
                }
            }
        }
        for invalid in [
            ShiftRightArithmeticWords { xmm: 0, count: 16 },
            ExtractWord {
                destination_gpr: 0,
                source_xmm: 0,
                lane: 8,
            },
            InsertWord {
                destination_xmm: 0,
                source_gpr: 0,
                lane: 8,
            },
        ] {
            let mut bytes = vec![0xcc];
            assert_eq!(invalid.encode(&mut bytes), None);
            assert_eq!(bytes, [0xcc]);
        }
        let mut bytes = vec![0xcc];
        assert_eq!(
            AddWords {
                destination_xmm: 16,
                source_xmm: 0
            }
            .encode(&mut bytes),
            None
        );
        assert_eq!(bytes, [0xcc]);
    }

    #[test]
    fn vex_encodes_ffmpeg_matching_bytes_and_round_trips_all_registers_and_displacements() {
        for (instruction, expected) in [
            (
                VmovqLoad {
                    destination_xmm: 0,
                    base: 2,
                    disp: 0,
                },
                &[0xc5, 0xfa, 0x7e, 0x02][..],
            ),
            (
                VpsrawImm {
                    destination_xmm: 4,
                    source_xmm: 1,
                    count: 1,
                },
                &[0xc5, 0xd9, 0x71, 0xe1, 0x01],
            ),
            (
                Vpaddw {
                    destination_xmm: 3,
                    left_xmm: 2,
                    right_xmm: 0,
                },
                &[0xc5, 0xe9, 0xfd, 0xd8],
            ),
            (
                Vpxor {
                    destination_xmm: 6,
                    left_xmm: 6,
                    right_xmm: 6,
                },
                &[0xc5, 0xc9, 0xef, 0xf6],
            ),
            (
                VmovdLoad {
                    destination_xmm: 5,
                    base: 1,
                    disp: 0,
                },
                &[0xc5, 0xf9, 0x6e, 0x29],
            ),
            (
                VmovdStore {
                    base: 1,
                    disp: 0,
                    source_xmm: 5,
                },
                &[0xc5, 0xf9, 0x7e, 0x29],
            ),
        ] {
            let mut bytes = Vec::new();
            instruction.encode(&mut bytes).unwrap();
            assert_eq!(bytes, expected, "{instruction:?}");
            assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
        }

        for r0 in 0..16 {
            for r1 in 0..16 {
                for disp in [0, 8, -128, 127, 128, 0x1000] {
                    for instruction in [
                        VmovdquLoad {
                            destination_xmm: r0,
                            base: r1,
                            disp,
                        },
                        VmovdquStore {
                            base: r1,
                            disp,
                            source_xmm: r0,
                        },
                        VmovqLoad {
                            destination_xmm: r0,
                            base: r1,
                            disp,
                        },
                        VmovqStore {
                            base: r1,
                            disp,
                            source_xmm: r0,
                        },
                        VmovdLoad {
                            destination_xmm: r0,
                            base: r1,
                            disp,
                        },
                        VmovdStore {
                            base: r1,
                            disp,
                            source_xmm: r0,
                        },
                    ] {
                        let mut bytes = Vec::new();
                        instruction.encode(&mut bytes).unwrap();
                        bytes.push(0xcc);
                        assert_eq!(
                            Instruction::decode(&bytes),
                            Some((instruction, &[0xcc][..])),
                            "{instruction:?}"
                        );
                    }
                }
                for instruction in [
                    VmovqFromGpr {
                        destination_xmm: r0,
                        source_gpr: r1,
                    },
                    VmovqToGpr {
                        destination_gpr: r1,
                        source_xmm: r0,
                    },
                    Vpextrq {
                        destination_gpr: r1,
                        source_xmm: r0,
                        lane: 1,
                    },
                    Vpinsrq {
                        destination_xmm: r0,
                        source_xmm: (r0 + 1) & 15,
                        source_gpr: r1,
                        lane: 1,
                    },
                    Vpxor {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 ^ r1) & 15,
                    },
                    Vpaddw {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 3) & 15,
                    },
                    Vpsubw {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 5) & 15,
                    },
                    Vpmullw {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 5) & 15,
                    },
                    Vpaddb {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 6) & 15,
                    },
                    Vpminsw {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 7) & 15,
                    },
                    Vpcmpgtw {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 8) & 15,
                    },
                    Vpand {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 9) & 15,
                    },
                    Vpandn {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 10) & 15,
                    },
                    Vpabsw {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    Vpabsb {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    Vpabsd {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    Vfmadd231pd {
                        destination_xmm: r0,
                        a_xmm: r1,
                        b_xmm: (r0 + 3) & 15,
                    },
                    Vfmadd132pd {
                        destination_xmm: r0,
                        c_xmm: r1,
                        b_xmm: (r0 + 3) & 15,
                    },
                    VpsrawImm {
                        destination_xmm: r0,
                        source_xmm: r1,
                        count: (r0 + r1) & 15,
                    },
                    Vpunpcklwd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 1) & 15,
                    },
                    Vpunpckhwd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 1) & 15,
                    },
                    Vpunpckldq {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 2) & 15,
                    },
                    Vpunpckhdq {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 3) & 15,
                    },
                    Vpunpcklqdq {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 4) & 15,
                    },
                    Vpunpckhqdq {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 5) & 15,
                    },
                    Vpmovzxbw {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    Vpackuswb {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: r1,
                    },
                ] {
                    let mut bytes = Vec::new();
                    instruction.encode(&mut bytes).unwrap();
                    bytes.push(0xcc);
                    assert_eq!(
                        Instruction::decode(&bytes),
                        Some((instruction, &[0xcc][..])),
                        "{instruction:?}"
                    );
                }
            }
        }
        for (sse2, vex) in [
            (
                UnpackHighWords {
                    destination_xmm: 2,
                    source_xmm: 9,
                },
                Vpunpckhwd {
                    destination_xmm: 2,
                    left_xmm: 5,
                    right_xmm: 9,
                },
            ),
            (
                UnpackHighWords {
                    destination_xmm: 9,
                    source_xmm: 2,
                },
                Vpunpckhwd {
                    destination_xmm: 9,
                    left_xmm: 2,
                    right_xmm: 4,
                },
            ),
        ] {
            for bytes_target in [encode_check(sse2), encode_check(vex)] {
                assert!(!bytes_target.is_empty());
            }
        }
    }

    #[test]
    fn widening_packing_and_signed_shift_match_gnu_assembler() {
        assert_eq!(
            encode_check(Vpmovsxwd {
                destination_xmm: 9,
                source_xmm: 10
            }),
            [0xc4, 0x42, 0x79, 0x23, 0xca]
        );
        assert_eq!(
            encode_check(Vpackssdw {
                destination_xmm: 8,
                left_xmm: 9,
                right_xmm: 10
            }),
            [0xc4, 0x41, 0x31, 0x6b, 0xc2]
        );
        assert_eq!(
            encode_check(VpsradImm {
                destination_xmm: 9,
                source_xmm: 10,
                count: 31
            }),
            [0xc4, 0xc1, 0x31, 0x72, 0xe2, 0x1f]
        );
    }

    #[test]
    fn byte_shuffle_registers_match_the_vex_encoding() {
        assert_eq!(
            encode_check(Vpshufb {
                destination_xmm: 8,
                left_xmm: 9,
                right_xmm: 10
            }),
            [0xc4, 0x42, 0x31, 0x00, 0xc2]
        );
    }

    #[test]
    fn byte_compare_movemask_and_store_dword_round_trip() {
        use Instruction::*;
        assert_eq!(
            encode_check(CompareEqualBytes {
                destination_xmm: 0,
                source_xmm: 1,
            }),
            [0x66, 0x0f, 0x74, 0xc1]
        );
        assert_eq!(
            encode_check(CompareGreaterBytesSigned {
                destination_xmm: 0,
                source_xmm: 1,
            }),
            [0x66, 0x0f, 0x64, 0xc1]
        );
        assert_eq!(
            encode_check(MoveMaskBytes {
                destination_gpr: 0,
                source_xmm: 0,
            }),
            [0x66, 0x0f, 0xd7, 0xc0]
        );
        assert_eq!(
            encode_check(MoveMaskBytes {
                destination_gpr: 8,
                source_xmm: 0,
            }),
            [0x66, 0x44, 0x0f, 0xd7, 0xc0]
        );
        assert_eq!(
            encode_check(StoreDwordFromGpr {
                base: 6, // rsi
                source_gpr: 0,
            }),
            [0x89, 0x06]
        );
        assert_eq!(
            encode_check(StoreDwordFromGpr {
                base: 4, // rsp needs SIB
                source_gpr: 0,
            }),
            [0x89, 0x04, 0x24]
        );
        assert_eq!(
            encode_check(StoreDwordFromGpr {
                base: 5, // rbp needs disp8=0
                source_gpr: 8,
            }),
            [0x44, 0x89, 0x45, 0x00]
        );
        assert_eq!(
            encode_check(Vpcmpeqb {
                destination_xmm: 0,
                left_xmm: 1,
                right_xmm: 2,
            }),
            [0xc5, 0xf1, 0x74, 0xc2]
        );
        assert_eq!(
            encode_check(Vpcmpgtb {
                destination_xmm: 0,
                left_xmm: 1,
                right_xmm: 2,
            }),
            [0xc5, 0xf1, 0x64, 0xc2]
        );
        for r0 in 0..16u8 {
            for r1 in [0u8, 4, 5, 7, 8, 12, 13, 15] {
                for instruction in [
                    CompareEqualBytes {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    CompareGreaterBytesSigned {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    MoveMaskBytes {
                        destination_gpr: r0,
                        source_xmm: r1,
                    },
                    StoreDwordFromGpr {
                        base: r1,
                        source_gpr: r0,
                    },
                    Vpcmpeqb {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 3) & 15,
                    },
                    Vpcmpgtb {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 5) & 15,
                    },
                    SubBytes {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    MinBytesUnsigned {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    MaxBytesUnsigned {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    CompareEqualDoublewords {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    CompareGreaterDoublewordsSigned {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    Vpsubb {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 3) & 15,
                    },
                    Vpminub {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 5) & 15,
                    },
                    Vpmaxub {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 7) & 15,
                    },
                    Vpcmpeqd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 9) & 15,
                    },
                    Vpcmpgtd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 11) & 15,
                    },
                    Vdivps {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 1) & 15,
                    },
                    Vaddpd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 2) & 15,
                    },
                    Vsubpd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 4) & 15,
                    },
                    Vmulpd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 6) & 15,
                    },
                    Vdivpd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 8) & 15,
                    },
                    Vcmpps {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 8) & 15,
                        predicate: 0,
                    },
                    Vcmpps {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 8) & 15,
                        predicate: 1,
                    },
                    Vcmpps {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 8) & 15,
                        predicate: 2,
                    },
                    Vcmppd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 8) & 15,
                        predicate: 0,
                    },
                    Vcmppd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 8) & 15,
                        predicate: 1,
                    },
                    Vcmppd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 8) & 15,
                        predicate: 2,
                    },
                    Vsqrtps {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    Vsqrtpd {
                        destination_xmm: r0,
                        source_xmm: (r1 + 3) & 15,
                    },
                ] {
                    let mut bytes = Vec::new();
                    instruction.encode(&mut bytes).unwrap();
                    bytes.push(0xcc);
                    assert_eq!(
                        Instruction::decode(&bytes),
                        Some((instruction, &[0xcc][..])),
                        "{instruction:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn u32x4_shift_and_or_instructions_round_trip() {
        assert_eq!(
            encode_check(BitwiseOrPacked {
                destination_xmm: 0,
                source_xmm: 1,
            }),
            [0x66, 0x0f, 0xeb, 0xc1]
        );
        assert_eq!(
            encode_check(ShiftLeftDoublewords { xmm: 0, count: 0 }),
            [0x66, 0x0f, 0x72, 0xf0, 0x00]
        );
        assert_eq!(
            encode_check(ShiftLeftDoublewords { xmm: 0, count: 31 }),
            [0x66, 0x0f, 0x72, 0xf0, 0x1f]
        );
        assert_eq!(
            encode_check(ShiftRightLogicalDoublewords { xmm: 0, count: 0 }),
            [0x66, 0x0f, 0x72, 0xd0, 0x00]
        );
        assert_eq!(
            encode_check(ShiftRightLogicalDoublewords { xmm: 0, count: 31 }),
            [0x66, 0x0f, 0x72, 0xd0, 0x1f]
        );
        assert_eq!(
            encode_check(Vpor {
                destination_xmm: 0,
                left_xmm: 1,
                right_xmm: 2,
            }),
            [0xc5, 0xf1, 0xeb, 0xc2]
        );
        assert_eq!(
            encode_check(VpslldImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 0,
            }),
            [0xc5, 0xf9, 0x72, 0xf1, 0x00]
        );
        assert_eq!(
            encode_check(VpslldImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 31,
            }),
            [0xc5, 0xf9, 0x72, 0xf1, 0x1f]
        );
        assert_eq!(
            encode_check(VpsrldImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 0,
            }),
            [0xc5, 0xf9, 0x72, 0xd1, 0x00]
        );
        assert_eq!(
            encode_check(VpsrldImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 31,
            }),
            [0xc5, 0xf9, 0x72, 0xd1, 0x1f]
        );
        assert_eq!(
            encode_check(ShiftRightLogicalWords { xmm: 0, count: 15 }),
            [0x66, 0x0f, 0x71, 0xd0, 0x0f]
        );
        assert_eq!(
            encode_check(ShiftLeftQuadwords { xmm: 0, count: 40 }),
            [0x66, 0x0f, 0x73, 0xf0, 0x28]
        );
        assert_eq!(
            encode_check(ShiftRightLogicalQuadwords { xmm: 0, count: 63 }),
            [0x66, 0x0f, 0x73, 0xd0, 0x3f]
        );
        assert_eq!(
            encode_check(VpsrlwImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 15,
            }),
            [0xc5, 0xf9, 0x71, 0xd1, 0x0f]
        );
        assert_eq!(
            encode_check(VpsllqImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 40,
            }),
            [0xc5, 0xf9, 0x73, 0xf1, 0x28]
        );
        assert_eq!(
            encode_check(VpsrlqImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 63,
            }),
            [0xc5, 0xf9, 0x73, 0xd1, 0x3f]
        );
        for invalid in [
            ShiftLeftDoublewords { xmm: 0, count: 32 },
            ShiftRightLogicalDoublewords { xmm: 0, count: 32 },
            ShiftRightLogicalWords { xmm: 0, count: 16 },
            ShiftLeftQuadwords { xmm: 0, count: 64 },
            ShiftRightLogicalQuadwords { xmm: 0, count: 64 },
            VpslldImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 32,
            },
            VpsrldImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 32,
            },
            VpsrlwImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 16,
            },
            VpsllqImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 64,
            },
            VpsrlqImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 64,
            },
        ] {
            let mut out = Vec::new();
            assert!(invalid.encode(&mut out).is_none(), "{invalid:?}");
            assert!(out.is_empty());
        }
        assert_eq!(
            encode_check(AddDoublewords {
                destination_xmm: 0,
                source_xmm: 1,
            }),
            [0x66, 0x0f, 0xfe, 0xc1]
        );
        assert_eq!(
            encode_check(Vpaddd {
                destination_xmm: 0,
                left_xmm: 1,
                right_xmm: 2,
            }),
            [0xc5, 0xf1, 0xfe, 0xc2]
        );
        for r0 in 0..16u8 {
            for r1 in [0u8, 1, 7, 8, 15] {
                for count in [0u8, 7, 18, 31] {
                    for instruction in [
                        AddDoublewords {
                            destination_xmm: r0,
                            source_xmm: r1,
                        },
                        BitwiseOrPacked {
                            destination_xmm: r0,
                            source_xmm: r1,
                        },
                        ShiftLeftDoublewords { xmm: r0, count },
                        ShiftRightLogicalDoublewords { xmm: r0, count },
                        Vpaddd {
                            destination_xmm: r0,
                            left_xmm: r1,
                            right_xmm: (r0 + 3) & 15,
                        },
                        Vpor {
                            destination_xmm: r0,
                            left_xmm: r1,
                            right_xmm: (r0 + 3) & 15,
                        },
                        VpslldImm {
                            destination_xmm: r0,
                            source_xmm: r1,
                            count,
                        },
                        VpsrldImm {
                            destination_xmm: r0,
                            source_xmm: r1,
                            count,
                        },
                    ] {
                        let mut bytes = Vec::new();
                        instruction.encode(&mut bytes).unwrap();
                        bytes.push(0xcc);
                        assert_eq!(
                            Instruction::decode(&bytes),
                            Some((instruction, &[0xcc][..])),
                            "{instruction:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn vex256_and_vzeroupper_round_trip() {
        use Instruction::*;
        assert_eq!(encode_check(Vzeroupper), [0xc5, 0xf8, 0x77]);
        assert_eq!(
            encode_check(VaddpsYmm {
                destination_ymm: 0,
                left_ymm: 1,
                right_ymm: 2,
            }),
            [0xc5, 0xf4, 0x58, 0xc2]
        );
        assert_eq!(
            encode_check(Vfmadd231psYmm {
                destination_ymm: 0,
                a_ymm: 1,
                b_ymm: 2,
            }),
            [0xc4, 0xe2, 0x75, 0xb8, 0xc2]
        );
        assert_eq!(
            encode_check(Vextractf128Hi {
                destination_xmm: 1,
                source_ymm: 0,
            }),
            [0xc4, 0xe3, 0x7d, 0x19, 0xc1, 0x01]
        );
        assert_eq!(
            encode_check(VbroadcastssYmm {
                destination_ymm: 0,
                source_xmm: 1,
            }),
            [0xc4, 0xe2, 0x7d, 0x18, 0xc1]
        );
        assert_eq!(
            encode_check(Vhaddps {
                destination_xmm: 0,
                left_xmm: 0,
                right_xmm: 0,
            }),
            [0xc5, 0xfb, 0x7c, 0xc0]
        );
        for r0 in [0u8, 1, 7, 8, 12, 15] {
            for r1 in [0u8, 4, 5, 7, 8, 12, 13, 15] {
                let r2 = (r0 + 5) & 15;
                for instruction in [
                    VmovapsYmmReg {
                        destination_ymm: r0,
                        source_ymm: r1,
                    },
                    VbroadcastssYmm {
                        destination_ymm: r0,
                        source_xmm: r1,
                    },
                    VaddpsYmm {
                        destination_ymm: r0,
                        left_ymm: r1,
                        right_ymm: r2,
                    },
                    VsubpsYmm {
                        destination_ymm: r0,
                        left_ymm: r1,
                        right_ymm: r2,
                    },
                    VmulpsYmm {
                        destination_ymm: r0,
                        left_ymm: r1,
                        right_ymm: r2,
                    },
                    Vfmadd231psYmm {
                        destination_ymm: r0,
                        a_ymm: r1,
                        b_ymm: r2,
                    },
                    Vextractf128Hi {
                        destination_xmm: r0,
                        source_ymm: r1,
                    },
                    Vhaddps {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: r2,
                    },
                ] {
                    let mut bytes = Vec::new();
                    instruction.encode(&mut bytes).unwrap();
                    bytes.push(0xcc);
                    assert_eq!(
                        Instruction::decode(&bytes),
                        Some((instruction, &[0xcc][..])),
                        "{instruction:?}"
                    );
                }
                for disp in [0i32, 32, -128, 127, 128, 1024, -4096] {
                    for instruction in [
                        VmovupsYmmLoad {
                            destination_ymm: r0,
                            base: r1,
                            disp,
                        },
                        VmovupsYmmStore {
                            base: r1,
                            disp,
                            source_ymm: r0,
                        },
                    ] {
                        let mut bytes = Vec::new();
                        instruction.encode(&mut bytes).unwrap();
                        assert!(
                            (4..=10).contains(&bytes.len()),
                            "len {} for {instruction:?}",
                            bytes.len()
                        );
                        bytes.push(0xcc);
                        assert_eq!(
                            Instruction::decode(&bytes),
                            Some((instruction, &[0xcc][..])),
                            "{instruction:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn byte_unpack_byte_shifts_word_extract_insert_and_movabs_round_trip() {
        for r0 in [0_u8, 7, 8, 15] {
            for r1 in [0_u8, 5, 11, 14] {
                for r2 in [0_u8, 4, 12, 15] {
                    for instruction in [
                        Vpunpcklbw {
                            destination_xmm: r0,
                            left_xmm: r1,
                            right_xmm: r2,
                        },
                        Vpunpckhbw {
                            destination_xmm: r0,
                            left_xmm: r1,
                            right_xmm: r2,
                        },
                        VpslldqImm {
                            destination_xmm: r0,
                            source_xmm: r1,
                            count: 5,
                        },
                        VpsrldqImm {
                            destination_xmm: r0,
                            source_xmm: r1,
                            count: 11,
                        },
                        Vpextrw {
                            destination_gpr: r0,
                            source_xmm: r1,
                            lane: 6,
                        },
                        Vpinsrw {
                            destination_xmm: r0,
                            source_xmm: r1,
                            source_gpr: r2,
                            lane: 7,
                        },
                        MovabsGprImm64 {
                            destination_gpr: r0,
                            immediate: 0x0e0b_0805_020f_0c09,
                        },
                    ] {
                        let mut bytes = Vec::new();
                        instruction.encode(&mut bytes).unwrap();
                        bytes.push(0xcc);
                        assert_eq!(
                            Instruction::decode(&bytes),
                            Some((instruction, &[0xcc][..])),
                            "{instruction:?}"
                        );
                    }
                }
            }
        }
        for invalid in [
            VpslldqImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 16,
            },
            VpsrldqImm {
                destination_xmm: 0,
                source_xmm: 1,
                count: 16,
            },
            Vpextrw {
                destination_gpr: 0,
                source_xmm: 1,
                lane: 8,
            },
            Vpinsrw {
                destination_xmm: 0,
                source_xmm: 1,
                source_gpr: 2,
                lane: 8,
            },
            MovabsGprImm64 {
                destination_gpr: 16,
                immediate: 0,
            },
        ] {
            let mut bytes = Vec::new();
            assert_eq!(invalid.encode(&mut bytes), None);
            assert!(bytes.is_empty());
        }
    }

    fn encode_check(instruction: Instruction) -> Vec<u8> {
        let mut bytes = Vec::new();
        instruction.encode(&mut bytes).unwrap();
        assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
        bytes
    }
}
