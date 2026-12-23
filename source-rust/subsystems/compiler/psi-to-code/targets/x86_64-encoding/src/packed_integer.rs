// Anchor for x86-64 packed vector instruction encoding and canonical decoding.
//
// `Instruction` covers the packed integer, floating-point, and crypto vector
// forms emitted by the x86-64 backend across four encoding families:
// - Legacy SSE2/SSSE3/SSE4.1 (`sse.rs`) and AES-NI/SHA-NI (`crypto.rs`)
// - 128-bit and 256-bit VEX/AVX2/FMA/F16C (`vex_encode.rs`, `vex_decode.rs`)
// - Unmasked EVEX AVX-512 and AVX-512 VL/VNNI (`evex.rs`)
//
// Because Omega arrays only guarantee element alignment, 16-byte memory forms
// use `MOVDQU`/`VMOVDQU`, 32- and 64-byte forms use `VMOVUPS`, and 8-byte
// forms use `MOVQ`. Every instruction encodes into a fixed 15-byte stack
// buffer (x86-64's architectural length ceiling) via `encode_fixed` and round-
// trips through `decode`, which rejects non-canonical prefixes, redundant
// 3-byte VEX, and overlong displacements.

// Provenance: exhaustive register/displacement round-trip tests and GNU
// `as`/`objdump` byte-oracle checks live in `packed_integer_tests.rs`.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Instruction {
    BroadcastGprZmm {
        lane: ZmmLane,
        destination_zmm: u8,
        source_gpr: u8,
    },
    BinaryZmm {
        operation: ZmmBinary,
        destination_zmm: u8,
        left_zmm: u8,
        right_zmm: u8,
    },
    CompareZmmToMask {
        operation: ZmmCompare,
        destination_k: u8,
        left_zmm: u8,
        right_zmm: u8,
    },
    MaskToZmm {
        lane: ZmmLane,
        destination_zmm: u8,
        source_k: u8,
    },
    UnaryZmm {
        operation: ZmmUnary,
        destination_zmm: u8,
        source: u8,
    },
    ShiftZmm {
        operation: ZmmShift,
        destination_zmm: u8,
        source_zmm: u8,
        count: u8,
    },
    InsertI64x4 {
        destination_zmm: u8,
        low_zmm: u8,
        high_ymm: u8,
    },
    ExtractI64x4 {
        destination_ymm: u8,
        source_zmm: u8,
        high: bool,
    },
    LoadIntegerZmm {
        lane: ZmmLane,
        destination_zmm: u8,
        base: u8,
        displacement: i32,
    },
    StoreIntegerZmm {
        lane: ZmmLane,
        source_zmm: u8,
        base: u8,
        displacement: i32,
    },
    Vpternlogd {
        length_code: u8,
        destination: u8,
        left: u8,
        right: u8,
        imm8: u8,
    },
    Vfmadd231psZmm {
        accumulator_zmm: u8,
        left_zmm: u8,
        right_zmm: u8,
    },
    VpdpbusdZmm {
        accumulator_zmm: u8,
        unsigned_bytes_zmm: u8,
        signed_bytes_zmm: u8,
    },
    VaddpsZmm {
        destination_zmm: u8,
        left_zmm: u8,
        right_zmm: u8,
    },
    VmulpsZmm {
        destination_zmm: u8,
        left_zmm: u8,
        right_zmm: u8,
    },
    VmovupsZmm {
        destination_zmm: u8,
        source_zmm: u8,
    },
    VmovupsLoadZmm {
        destination_zmm: u8,
        base: u8,
        displacement: i32,
    },
    VmovupsStoreZmm {
        source_zmm: u8,
        base: u8,
        displacement: i32,
    },
    Crypto(super::crypto::CryptoInstruction),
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
    SubDoublewords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MulLowDoublewords {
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
    ShiftLeftWordsUniform {
        destination_xmm: u8,
        count_xmm: u8,
    },
    SadUnsignedBytes {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AbsDoublewordsSigned {
        destination_xmm: u8,
        source_xmm: u8,
    },
    SignExtendWordsToDoublewords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    ZeroExtendBytesToWords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    ZeroExtendBytesToDoublewords {
        destination_xmm: u8,
        source_xmm: u8,
    },
    AddFloat32 {
        destination_xmm: u8,
        source_xmm: u8,
    },
    SubFloat32 {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MulFloat32 {
        destination_xmm: u8,
        source_xmm: u8,
    },
    MoveDwordToGpr {
        destination_gpr: u8,
        source_xmm: u8,
    },
    MoveQuadFromGpr {
        destination_xmm: u8,
        source_gpr: u8,
    },
    CopyPacked {
        destination_xmm: u8,
        source_xmm: u8,
    },
    CopyLowQuadZeroExtend {
        destination_xmm: u8,
        source_xmm: u8,
    },
    ShuffleLowWords {
        destination_xmm: u8,
        source_xmm: u8,
        control: u8,
    },
    ShuffleHighWords {
        destination_xmm: u8,
        source_xmm: u8,
        control: u8,
    },
    ShuffleDoublewords {
        destination_xmm: u8,
        source_xmm: u8,
        control: u8,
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
    ShiftRightArithmeticDoublewords {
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
    VmovntdqStore {
        base: u8,
        disp: i32,
        source_xmm: u8,
    },
    VmovntpsYmmStore {
        base: u8,
        disp: i32,
        source_ymm: u8,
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
    VpsllwUniform {
        destination_xmm: u8,
        source_xmm: u8,
        count_xmm: u8,
    },
    Vpmullw {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vpmaddubsw {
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
    Vminps {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vmaxps {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vminpd {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    Vmaxpd {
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
    Vcvtph2ps {
        destination_xmm: u8,
        source_xmm: u8,
    },
    Vcvtps2ph {
        destination_xmm: u8,
        source_xmm: u8,
    },
    Vcvtdq2ps {
        destination_xmm: u8,
        source_xmm: u8,
    },
    Vcvttps2dq {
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
    Vpalignr {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
        count: u8,
    },
    Vpmovmskb {
        destination_gpr: u8,
        source_xmm: u8,
    },
    VpmovmskbYmm {
        destination_gpr: u8,
        source_ymm: u8,
    },
    Vmovmskps {
        destination_gpr: u8,
        source_xmm: u8,
    },
    Vmovmskpd {
        destination_gpr: u8,
        source_xmm: u8,
    },
    Vpshufd {
        destination_xmm: u8,
        source_xmm: u8,
        control: u8,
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
    VmovdquYmmLoad {
        destination_ymm: u8,
        base: u8,
        disp: i32,
    },
    VmovdquYmmStore {
        base: u8,
        disp: i32,
        source_ymm: u8,
    },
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
    Vinserti128Hi {
        destination_ymm: u8,
        low_ymm: u8,
        high_xmm: u8,
    },
    Vhaddps {
        destination_xmm: u8,
        left_xmm: u8,
        right_xmm: u8,
    },
    VpaddwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpsubwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmaddubswYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    Vcvtph2psYmm {
        destination_ymm: u8,
        source_xmm: u8,
    },
    Vcvtps2phYmm {
        destination_xmm: u8,
        source_ymm: u8,
    },
    VpmaddwdYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpadddYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpsubdYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmulldYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpackssdwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpackuswbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpermqYmm {
        destination_ymm: u8,
        source_ymm: u8,
        imm: u8,
    },
    VpsrawImmYmm {
        destination_ymm: u8,
        source_ymm: u8,
        count: u8,
    },
    VpsradImmYmm {
        destination_ymm: u8,
        source_ymm: u8,
        count: u8,
    },
    VpsrldImmYmm {
        destination_ymm: u8,
        source_ymm: u8,
        count: u8,
    },
    VpminsdYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmaxsdYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpgatherddYmm {
        destination_ymm: u8,
        base_gpr: u8,
        indices_ymm: u8,
        mask_ymm: u8,
    },
    VgatherdpsYmm {
        destination_ymm: u8,
        base_gpr: u8,
        indices_ymm: u8,
        mask_ymm: u8,
    },
    VpermdYmm {
        destination_ymm: u8,
        indices_ymm: u8,
        values_ymm: u8,
    },
    VpalignrYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
        count: u8,
    },
    Vperm2i128Ymm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
        imm: u8,
    },
    VpminswYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmaxswYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpminuwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmaxuwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpminudYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmaxudYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpsadbwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpabsbYmm {
        destination_ymm: u8,
        source_ymm: u8,
    },
    VpabswYmm {
        destination_ymm: u8,
        source_ymm: u8,
    },
    VpabsdYmm {
        destination_ymm: u8,
        source_ymm: u8,
    },
    VpcmpgtwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmovzxbwYmm {
        destination_ymm: u8,
        source_xmm: u8,
    },
    VpmovsxwdYmm {
        destination_ymm: u8,
        source_xmm: u8,
    },
    VpmovzxbdYmm {
        destination_ymm: u8,
        source_xmm: u8,
    },
    VpaddbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpsubbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpaddsbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpadduswYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpsubuswYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpaddqYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpsubqYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpcmpeqqYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpcmpgtqYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpsubsbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpminsbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmaxsbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpaddusbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpsubusbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpaddswYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpsubswYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpxorYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpandYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VporYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpminubYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpshufbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmaxubYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpcmpeqbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpunpcklwdYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpunpckhwdYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpunpckldqYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpunpckhdqYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpunpcklqdqYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpunpckhqdqYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpunpcklbwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpunpckhbwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpsrlwImmYmm {
        destination_ymm: u8,
        source_ymm: u8,
        count: u8,
    },
    VpsllwImmYmm {
        destination_ymm: u8,
        source_ymm: u8,
        count: u8,
    },
    VpmullwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmulhwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpmulhrswYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpcmpeqwYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpblenddYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
        imm: u8,
    },
    VpbroadcastbYmmXmm {
        destination_ymm: u8,
        source_xmm: u8,
    },
    VpbroadcastwYmmXmm {
        destination_ymm: u8,
        source_xmm: u8,
    },
    VpbroadcastdYmmXmm {
        destination_ymm: u8,
        source_xmm: u8,
    },
    VpbroadcastqYmmXmm {
        destination_ymm: u8,
        source_xmm: u8,
    },
    VpbroadcastqYmmLoad {
        destination_ymm: u8,
        base: u8,
        disp: i32,
    },
    Vbroadcasti128Load {
        destination_ymm: u8,
        base: u8,
        disp: i32,
    },
    VminpsYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VmaxpsYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VcmppsYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
        predicate: u8,
    },
    VpsignbYmm {
        destination_ymm: u8,
        magnitude_ymm: u8,
        sign_ymm: u8,
    },
    VpcmpgtbYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    /// Unmasked AVX-512 VL/VNNI wrapping byte dot product.
    EvexVpdpbusdYmm {
        accumulator_ymm: u8,
        unsigned_bytes_ymm: u8,
        signed_bytes_ymm: u8,
    },
    /// AVX-VNNI wrapping dot product of unsigned and signed bytes.
    VpdpbusdYmm {
        accumulator_ymm: u8,
        unsigned_bytes_ymm: u8,
        signed_bytes_ymm: u8,
    },
    VpandnYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpcmpeqdYmm {
        destination_ymm: u8,
        left_ymm: u8,
        right_ymm: u8,
    },
    VpslldImmYmm {
        destination_ymm: u8,
        source_ymm: u8,
        count: u8,
    },
    Vcvtdq2psYmm {
        destination_ymm: u8,
        source_ymm: u8,
    },
    Vcvttps2dqYmm {
        destination_ymm: u8,
        source_ymm: u8,
    },
}

mod sse;
mod vex_decode;
mod vex_encode;

#[cfg(test)]
#[path = "packed_integer_tests.rs"]
mod tests;

mod evex;
pub use evex::{ZmmBinary, ZmmCompare, ZmmLane, ZmmShift, ZmmUnary};
