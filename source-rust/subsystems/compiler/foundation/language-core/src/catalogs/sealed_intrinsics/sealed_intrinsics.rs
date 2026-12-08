/*
The sealed intrinsic catalog is the one list of bundled declarations that may
receive compiler custody: the compiler, not an authored body or foreign symbol,
supplies their behaviour. Every stage that asks "is this declaration compiler
owned?" reads this table instead of keeping its own file-name or member-name
recognizer, so adding or removing compiler custody is one row here.

Each row identifies a bundled file and a declaration inside it. During source
compilation, source_symbols checks toolchain origin and bundled-declarations
compares every byte. A saved-program consumer already has the exact owner
revision and declaration in Psi. It compares that revision with its installed
catalog before realizing the operation.

Matching a row grants identity only. Each consumer still authenticates the
declaration's signature, supply mode and contracts against the operation it
realizes before it uses the row.
*/

use crate::bundled_files::BundledFile;
use crate::byte_predicates::ByteSequencePredicate;
use crate::static_interrupts::StaticInterruptOperation;
use std::path::Path;

/// Compiler-supplied operation identified by a catalog row.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SealedIntrinsic {
    /// Core's structural equality synthesis protocol; not an executable primitive.
    EqualityProtocol,
    /// Core equality evidence traits (`EqualImpliesIdentity`, `IdentityImpliesEqual`)
    /// inheriting `Equatable` so `equals` can appear in proof clauses
    /// (wiki/spec/proofs/contracts.md, "Equality bridges and comparison facts").
    EqualityEvidence,
    /// Bodyless machine implemented by the compiler's portable primitive catalog.
    CompilerPrimitive(CompilerPrimitive),
    /// Public `Float`, `F32`, `F64`, or float-to-integer conversion in `float_operations.omg`.
    FloatOperationRequirement,
    /// Opaque `LayoutTarget` data in `layout.omg`.
    LayoutTargetData,
    /// Opaque `LayoutStorage` data in `layout.omg`.
    LayoutStorageData,
    /// `layout_target_facts` snapshot query in `layout.omg`.
    LayoutTargetFacts,
    /// Control transfer handled by the execution engine rather than a foreign provider.
    OwnedActivation(ActivationOperation),
    /// Bounded activation-local storage claim operation in `activation.omg`
    /// (resources/activation_storage.md). Each lowers to its own Terminal
    /// operation; none is a call.
    ActivationClaim(ActivationClaimOperation),
    /// Opaque linear `ActivationClaim` data in `activation.omg`: the
    /// exclusive byte descriptor of one live claim.
    ActivationClaimData,
    /// Releases the backing of an empty core `Run`.
    EmptyRunRelease,
    /// Core identity body that also records a private-slot placement.
    PrivateLayoutPlacement,
    /// Free placed `read`/`write`/`take`/`swap` primitive in `layout.omg`.
    PlacedPrimitive(PlacedPrimitiveOperation),
    /// Sealed placement-lifecycle operation on an `Access` or `Run` profile.
    PlacementLifecycle {
        operation: PlacementOperation,
        content: PlacementContent,
    },
    /// One of the four static-interrupt operations in `static_interrupt.omg`.
    StaticInterrupt(StaticInterruptOperation),
    /// Owned runtime provider wrapper `Provider<R>` in `provider.omg`.
    OwnedProviderData,
    /// `TaskRuntime::start` in `task.omg`.
    TaskRuntimeStart,
    /// `TaskRuntime::try_start` in `task.omg`.
    TaskRuntimeTryStart,
    /// Restricted scalar accessor template in `layout.omg`.
    PlacedAccessorTemplate,
    /// Source trait requirement satisfied by a compiler-owned hosted primitive.
    HostedRequirement(HostedOperation),
    /// Compiler-owned hosted primitive, separate from ordinary provider bodies.
    HostedPrimitive(HostedOperation),
    /// UEFI fixed-image requirement in bundled core source.
    FixedImageRequirement(FixedImageOperation),
    /// Bundled `uefi_x86_64` implementation of a fixed-image requirement.
    FixedImageRealization(FixedImageOperation),
    /// Wasm target primitive requirement in bundled core source.
    WasmRequirement(WasmOperation),
    /// Bundled Wasm target implementation of a Wasm primitive requirement.
    WasmRealization(WasmOperation),
    /// Compiler-owned UEFI x86-64 OS handoff terminal edge in bundled core source.
    UefiHandoffTermination(UefiHandoffOperation),
}

impl SealedIntrinsic {
    /// Returns true if specialization publishes a closed copy of the bodyless header.
    pub fn specializes_bodyless_header(self) -> bool {
        matches!(
            self,
            Self::OwnedActivation(_)
                | Self::EmptyRunRelease
                | Self::StaticInterrupt(_)
                | Self::CompilerPrimitive(
                    CompilerPrimitive::RunPartition(_)
                        | CompilerPrimitive::RunSlice(_)
                        | CompilerPrimitive::ByteRun(_)
                        | CompilerPrimitive::ZeroedRun
                        | CompilerPrimitive::Collection(_)
                )
        )
    }
}

/// Catalog ID only; the machine declaration owns its signature and contract,
/// and each consumer still validates the supplied operation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CompilerPrimitive {
    PackedInteger(PackedIntegerPrimitive),
    AtomicFence,
    /// Pure observation of one borrowed byte sequence.
    ByteObservation(ByteSequencePredicate),
    FloatProjection,
    FloatSemantics,
    NaturalRanking,
    Collection(CollectionPrimitive),
    RunPartition(RunPartitionOperation),
    RunSlice(RunSliceOperation),
    ByteRun(ByteRunOperation),
    ZeroedRun,
    NativeBorrow(NativeBorrow),
    ScalarBit(ScalarBitPrimitive),
    ByteWordAccess(ByteWordAccessPrimitive),
}

/// Checked unaligned little-endian scalar word load/store primitives in
/// `core/collections/byte_observation.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ByteWordAccessPrimitive {
    LoadU32Le,
    LoadU64Le,
    StoreU32Le,
    StoreU64Le,
}

/// Hardware scalar bit-count and byte-order primitives in `core/numeric/integer.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScalarBitPrimitive {
    TrailingZerosU64,
    TrailingZerosU32,
    LeadingZerosU64,
    LeadingZerosU32,
    SwapBytesU64,
    SwapBytesU32,
}

/// Creates a typed reference at an explicit native trust boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NativeBorrow {
    SharedAt,
    MutableAt,
    Upgrade,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ActivationOperation {
    Park,
    Prepare,
    StepFixed,
    StepFixedProgress,
    StepSplit,
    StepSplitProgress,
    Resume,
    ParkShared,
    ParkMutable,
    OpenLease,
    LeaseGet,
    LeaseGetMutable,
    ResumeLease,
}

/// The bounded activation-storage operations of core `activation.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ActivationClaimOperation {
    /// `Activation::try_claim<const Bound: u64>(committed)`.
    TryClaim,
    /// `ActivationClaim::bytes(@mutable claim)`.
    Bytes,
    /// `ActivationClaim::release(claim)`.
    Release,
}

/// The checked packed-integer instructions. Each one is the contract of one
/// `asm` mnemonic in core `assembly_packed_integer.omg`: shared fixed arrays in,
/// one owned array out.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PackedIntegerPrimitive {
    WrappingAddI16x8,
    WrappingSubI16x8,
    UnpackLowWords,
    UnpackHighWords,
    UnpackLowDoublewords,
    UnpackHighDoublewords,
    UnpackLowQuadwords,
    UnpackHighQuadwords,
    ShiftRightI16x8,
    WidenU8x8ToI16x8,
    NarrowI16x8ToU8x8Saturating,
    WidenU8x4ToI16x8,
    NarrowI16x8ToU8x4Saturating,
    LoadI16x4ZeroExtend,
    WrappingAddU8x16,
    MinI16x8,
    CmpGtI16x8,
    BitAndI16x8,
    BitAndNotI16x8,
    AbsI16x8,
    WrappingAddU32x4,
    UdotU8x16ToU32x4,
    BitXorU64x2,
    ClmulStepU64x2,
    AddF32x4,
    SubF32x4,
    MulF32x4,
    FmaF32x4,
    AbsDiffI16x8,
    WrappingMulI16x8,
    ShuffleBytesU8x16,
    BitOrU8x16,
    WrappingAddI32x4,
    WrappingMulI32x4,
    ShiftRightI32x4,
    WidenI16x4ToI32x4,
    NarrowI32x4ToI16x4Saturating,
    WrappingSubI32x4,
    PackI32x4PairToI16x8Saturating,
    Deinterleave3U8x16,
    Interleave3U8x16,
    ConcatU8x8,
    Deinterleave4U8x16,
    Interleave4U8x16,
    Interleave4U8x8,
    NarrowPairI16x8ToU8x16Saturating,
    WidenDupU8x4ToI16x8,
    RoundingShiftRightI32x4,
    WidenLowI16x8ToI32x4,
    WidenHighI16x8ToI32x4,
    CmpEqU8x16,
    CmpGtI8x16,
    BitAndU8x16,
    MovemaskU8x16,
    ShiftLeftU32x4,
    ShiftRightLogicalU32x4,
    BitAndU32x4,
    BitAndNotU32x4,
    BitXorU32x4,
    BitOrU32x4,
    LoadLeU32x4,
    UnpackLowDoublewordsU32x4,
    UnpackHighDoublewordsU32x4,
    UnpackLowQuadwordsU32x4,
    UnpackHighQuadwordsU32x4,
    AddF32x8,
    SubF32x8,
    MulF32x8,
    FmaF32x8,
    SplatF32x8,
    HsumF32x8,
    WrappingSubU8x16,
    MinU8x16,
    MaxU8x16,
    CmpEqU32x4,
    CmpGtI32x4,
    DivF32x4,
    AddF64x2,
    SubF64x2,
    MulF64x2,
    DivF64x2,
    MulHighI16x8,
    MulHighRoundScaleI16x8,
    WrappingAddU64x2,
    WrappingSubU64x2,
    MaxI16x8,
    CmpEqI16x8,
    WrappingSubU32x4,
    SaturatingAddU8x16,
    SaturatingSubU8x16,
    SaturatingAddI8x16,
    SaturatingSubI8x16,
    SaturatingAddI16x8,
    SaturatingSubI16x8,
    SaturatingAddU16x8,
    SaturatingSubU16x8,
    MinI8x16,
    MaxI8x16,
    MinU16x8,
    MaxU16x8,
    MinI32x4,
    MaxI32x4,
    MinU32x4,
    MaxU32x4,
    AvgU8x16,
    AvgU16x8,
    MulHighU16x8,
    MulAddWordsToI32x4,
    CmpEqU64x2,
    CmpGtI64x2,
    SqrtF32x4,
    SqrtF64x2,
    ShiftLeftI16x8,
    ShiftRightLogicalI16x8,
    ShiftLeftU64x2,
    ShiftRightLogicalU64x2,
    CmpEqF32x4,
    CmpLtF32x4,
    CmpLeF32x4,
    CmpEqF64x2,
    CmpLtF64x2,
    CmpLeF64x2,
    FmaF64x2,
    AbsI8x16,
    AbsI32x4,
    ShiftLeftBytesU8x16,
    ShiftRightBytesU8x16,
    ConvertI32x4ToF32x4,
    ConvertF32x4ToI32x4Saturating,
    AlignRightBytesU8x16,
    ShuffleU32x4,
    MinF32x4,
    MaxF32x4,
    MinF64x2,
    MaxF64x2,
    TableLookup2U8x16,
    NegF32x4,
    BitSelectF32x4,
}

impl PackedIntegerPrimitive {
    pub const ALL: [Self; 138] = [
        Self::WrappingAddI16x8,
        Self::WrappingSubI16x8,
        Self::UnpackLowWords,
        Self::UnpackHighWords,
        Self::UnpackLowDoublewords,
        Self::UnpackHighDoublewords,
        Self::UnpackLowQuadwords,
        Self::UnpackHighQuadwords,
        Self::ShiftRightI16x8,
        Self::WidenU8x8ToI16x8,
        Self::NarrowI16x8ToU8x8Saturating,
        Self::WidenU8x4ToI16x8,
        Self::NarrowI16x8ToU8x4Saturating,
        Self::LoadI16x4ZeroExtend,
        Self::WrappingAddU8x16,
        Self::MinI16x8,
        Self::CmpGtI16x8,
        Self::BitAndI16x8,
        Self::BitAndNotI16x8,
        Self::AbsI16x8,
        Self::WrappingAddU32x4,
        Self::UdotU8x16ToU32x4,
        Self::BitXorU64x2,
        Self::ClmulStepU64x2,
        Self::AddF32x4,
        Self::SubF32x4,
        Self::MulF32x4,
        Self::FmaF32x4,
        Self::AbsDiffI16x8,
        Self::WrappingMulI16x8,
        Self::ShuffleBytesU8x16,
        Self::BitOrU8x16,
        Self::WrappingAddI32x4,
        Self::WrappingMulI32x4,
        Self::ShiftRightI32x4,
        Self::WidenI16x4ToI32x4,
        Self::NarrowI32x4ToI16x4Saturating,
        Self::WrappingSubI32x4,
        Self::PackI32x4PairToI16x8Saturating,
        Self::Deinterleave3U8x16,
        Self::Interleave3U8x16,
        Self::ConcatU8x8,
        Self::Deinterleave4U8x16,
        Self::Interleave4U8x16,
        Self::Interleave4U8x8,
        Self::NarrowPairI16x8ToU8x16Saturating,
        Self::WidenDupU8x4ToI16x8,
        Self::RoundingShiftRightI32x4,
        Self::WidenLowI16x8ToI32x4,
        Self::WidenHighI16x8ToI32x4,
        Self::CmpEqU8x16,
        Self::CmpGtI8x16,
        Self::BitAndU8x16,
        Self::MovemaskU8x16,
        Self::ShiftLeftU32x4,
        Self::ShiftRightLogicalU32x4,
        Self::BitAndU32x4,
        Self::BitAndNotU32x4,
        Self::BitXorU32x4,
        Self::BitOrU32x4,
        Self::LoadLeU32x4,
        Self::UnpackLowDoublewordsU32x4,
        Self::UnpackHighDoublewordsU32x4,
        Self::UnpackLowQuadwordsU32x4,
        Self::UnpackHighQuadwordsU32x4,
        Self::AddF32x8,
        Self::SubF32x8,
        Self::MulF32x8,
        Self::FmaF32x8,
        Self::SplatF32x8,
        Self::HsumF32x8,
        Self::WrappingSubU8x16,
        Self::MinU8x16,
        Self::MaxU8x16,
        Self::CmpEqU32x4,
        Self::CmpGtI32x4,
        Self::DivF32x4,
        Self::AddF64x2,
        Self::SubF64x2,
        Self::MulF64x2,
        Self::DivF64x2,
        Self::MulHighI16x8,
        Self::MulHighRoundScaleI16x8,
        Self::WrappingAddU64x2,
        Self::WrappingSubU64x2,
        Self::MaxI16x8,
        Self::CmpEqI16x8,
        Self::WrappingSubU32x4,
        Self::SaturatingAddU8x16,
        Self::SaturatingSubU8x16,
        Self::SaturatingAddI8x16,
        Self::SaturatingSubI8x16,
        Self::SaturatingAddI16x8,
        Self::SaturatingSubI16x8,
        Self::SaturatingAddU16x8,
        Self::SaturatingSubU16x8,
        Self::MinI8x16,
        Self::MaxI8x16,
        Self::MinU16x8,
        Self::MaxU16x8,
        Self::MinI32x4,
        Self::MaxI32x4,
        Self::MinU32x4,
        Self::MaxU32x4,
        Self::AvgU8x16,
        Self::AvgU16x8,
        Self::MulHighU16x8,
        Self::MulAddWordsToI32x4,
        Self::CmpEqU64x2,
        Self::CmpGtI64x2,
        Self::SqrtF32x4,
        Self::SqrtF64x2,
        Self::ShiftLeftI16x8,
        Self::ShiftRightLogicalI16x8,
        Self::ShiftLeftU64x2,
        Self::ShiftRightLogicalU64x2,
        Self::CmpEqF32x4,
        Self::CmpLtF32x4,
        Self::CmpLeF32x4,
        Self::CmpEqF64x2,
        Self::CmpLtF64x2,
        Self::CmpLeF64x2,
        Self::FmaF64x2,
        Self::AbsI8x16,
        Self::AbsI32x4,
        Self::ShiftLeftBytesU8x16,
        Self::ShiftRightBytesU8x16,
        Self::ConvertI32x4ToF32x4,
        Self::ConvertF32x4ToI32x4Saturating,
        Self::AlignRightBytesU8x16,
        Self::ShuffleU32x4,
        Self::MinF32x4,
        Self::MaxF32x4,
        Self::MinF64x2,
        Self::MaxF64x2,
        Self::TableLookup2U8x16,
        Self::NegF32x4,
        Self::BitSelectF32x4,
    ];

    /// The x86-64 mnemonic that spells this instruction in `asm`; it is also
    /// the name of its contract declaration.
    pub const fn mnemonic(self) -> &'static str {
        match self {
            Self::WrappingAddI16x8 => "vpaddw",
            Self::WrappingSubI16x8 => "vpsubw",
            Self::UnpackLowWords => "vpunpcklwd",
            Self::UnpackHighWords => "vpunpckhwd",
            Self::UnpackLowDoublewords => "vpunpckldq",
            Self::UnpackHighDoublewords => "vpunpckhdq",
            Self::UnpackLowQuadwords => "vpunpcklqdq",
            Self::UnpackHighQuadwords => "vpunpckhqdq",
            Self::ShiftRightI16x8 => "vpsraw",
            Self::WidenU8x8ToI16x8 => "vpmovzxbw",
            Self::NarrowI16x8ToU8x8Saturating => "vpackuswb",
            // The four-byte forms are the x86-64 pairs `vmovd` + `vpmovzxbw`
            // and `vpackuswb` + `vmovd`, which read or write exactly four
            // bytes; the eight-byte mnemonics would touch eight.
            Self::WidenU8x4ToI16x8 => "vpmovzxbw_low4",
            Self::NarrowI16x8ToU8x4Saturating => "vpackuswb_low4",
            Self::LoadI16x4ZeroExtend => "vmovq",
            Self::WrappingAddU8x16 => "vpaddb",
            Self::MinI16x8 => "vpminsw",
            Self::CmpGtI16x8 => "vpcmpgtw",
            Self::BitAndI16x8 => "vpand",
            Self::BitAndNotI16x8 => "vpandn",
            Self::AbsI16x8 => "vpabsw",
            Self::WrappingAddU32x4 => "vpaddd",
            Self::UdotU8x16ToU32x4 => "vudot",
            Self::BitXorU64x2 => "vpxor",
            Self::ClmulStepU64x2 => "vclmul_step",
            Self::AddF32x4 => "vaddps",
            Self::SubF32x4 => "vsubps",
            Self::MulF32x4 => "vmulps",
            Self::FmaF32x4 => "vfmaddps",
            Self::AbsDiffI16x8 => "vpabsdiffw",
            Self::WrappingMulI16x8 => "vpmullw",
            Self::ShuffleBytesU8x16 => "vpshufb",
            Self::BitOrU8x16 => "vpor",
            Self::WrappingAddI32x4 => "vpaddd_i32",
            Self::WrappingMulI32x4 => "vpmulld",
            Self::ShiftRightI32x4 => "vpsrad",
            Self::WidenI16x4ToI32x4 => "vpmovsxwd_low4",
            Self::NarrowI32x4ToI16x4Saturating => "vpackssdw_low4",
            Self::WrappingSubI32x4 => "vpsubd_i32",
            Self::PackI32x4PairToI16x8Saturating => "vpackssdw_i16x8",
            Self::Deinterleave3U8x16 => "vdeinterleave3_u8x16",
            Self::Interleave3U8x16 => "vinterleave3_u8x16",
            Self::ConcatU8x8 => "vconcat_u8x8",
            Self::Deinterleave4U8x16 => "vdeinterleave4_u8x16",
            Self::Interleave4U8x16 => "vinterleave4_u8x16",
            Self::Interleave4U8x8 => "vinterleave4_u8x8",
            Self::NarrowPairI16x8ToU8x16Saturating => "vpackuswb_u8x16",
            Self::WidenDupU8x4ToI16x8 => "vwiden_dup_u8x4_i16x8",
            Self::RoundingShiftRightI32x4 => "vsrshrd",
            Self::WidenLowI16x8ToI32x4 => "vwiden_low_i16x8",
            Self::WidenHighI16x8ToI32x4 => "vwiden_high_i16x8",
            Self::CmpEqU8x16 => "vpcmpeqb",
            Self::CmpGtI8x16 => "vpcmpgtb",
            Self::BitAndU8x16 => "vpand_u8x16",
            Self::MovemaskU8x16 => "vpmovmskb",
            Self::ShiftLeftU32x4 => "vpslld",
            Self::ShiftRightLogicalU32x4 => "vpsrld",
            Self::BitAndU32x4 => "vpand_u32x4",
            Self::BitAndNotU32x4 => "vpandn_u32x4",
            Self::BitXorU32x4 => "vpxor_u32x4",
            Self::BitOrU32x4 => "vpor_u32x4",
            Self::LoadLeU32x4 => "vload_le_u32x4",
            Self::UnpackLowDoublewordsU32x4 => "vpunpckldq_u32x4",
            Self::UnpackHighDoublewordsU32x4 => "vpunpckhdq_u32x4",
            Self::UnpackLowQuadwordsU32x4 => "vpunpcklqdq_u32x4",
            Self::UnpackHighQuadwordsU32x4 => "vpunpckhqdq_u32x4",
            Self::AddF32x8 => "add_f32x8",
            Self::SubF32x8 => "sub_f32x8",
            Self::MulF32x8 => "mul_f32x8",
            Self::FmaF32x8 => "fma_f32x8",
            Self::SplatF32x8 => "splat_f32x8",
            Self::HsumF32x8 => "hsum_f32x8",
            Self::WrappingSubU8x16 => "vpsubb",
            Self::MinU8x16 => "vpminub",
            Self::MaxU8x16 => "vpmaxub",
            Self::CmpEqU32x4 => "vpcmpeqd",
            Self::CmpGtI32x4 => "vpcmpgtd",
            Self::DivF32x4 => "vdivps",
            Self::AddF64x2 => "vaddpd",
            Self::SubF64x2 => "vsubpd",
            Self::MulF64x2 => "vmulpd",
            Self::DivF64x2 => "vdivpd",
            Self::MulHighI16x8 => "vpmulhw",
            Self::MulHighRoundScaleI16x8 => "vpmulhrsw",
            Self::WrappingAddU64x2 => "vpaddq",
            Self::WrappingSubU64x2 => "vpsubq",
            Self::MaxI16x8 => "vpmaxsw",
            Self::CmpEqI16x8 => "vpcmpeqw",
            Self::WrappingSubU32x4 => "vpsubd",
            Self::SaturatingAddU8x16 => "vpaddusb",
            Self::SaturatingSubU8x16 => "vpsubusb",
            Self::SaturatingAddI8x16 => "vpaddsb",
            Self::SaturatingSubI8x16 => "vpsubsb",
            Self::SaturatingAddI16x8 => "vpaddsw",
            Self::SaturatingSubI16x8 => "vpsubsw",
            Self::SaturatingAddU16x8 => "vpaddusw",
            Self::SaturatingSubU16x8 => "vpsubusw",
            Self::MinI8x16 => "vpminsb",
            Self::MaxI8x16 => "vpmaxsb",
            Self::MinU16x8 => "vpminuw",
            Self::MaxU16x8 => "vpmaxuw",
            Self::MinI32x4 => "vpminsd",
            Self::MaxI32x4 => "vpmaxsd",
            Self::MinU32x4 => "vpminud",
            Self::MaxU32x4 => "vpmaxud",
            Self::AvgU8x16 => "vpavgb",
            Self::AvgU16x8 => "vpavgw",
            Self::MulHighU16x8 => "vpmulhuw",
            Self::MulAddWordsToI32x4 => "vpmaddwd",
            Self::CmpEqU64x2 => "vpcmpeqq",
            Self::CmpGtI64x2 => "vpcmpgtq",
            Self::SqrtF32x4 => "vsqrtps",
            Self::SqrtF64x2 => "vsqrtpd",
            Self::ShiftLeftI16x8 => "vpsllw",
            Self::ShiftRightLogicalI16x8 => "vpsrlw",
            Self::ShiftLeftU64x2 => "vpsllq",
            Self::ShiftRightLogicalU64x2 => "vpsrlq",
            Self::CmpEqF32x4 => "vcmpeqps",
            Self::CmpLtF32x4 => "vcmpltps",
            Self::CmpLeF32x4 => "vcmpleps",
            Self::CmpEqF64x2 => "vcmpeqpd",
            Self::CmpLtF64x2 => "vcmpltpd",
            Self::CmpLeF64x2 => "vcmplepd",
            Self::FmaF64x2 => "vfmaddpd",
            Self::AbsI8x16 => "vpabsb",
            Self::AbsI32x4 => "vpabsd",
            Self::ShiftLeftBytesU8x16 => "vpslldq",
            Self::ShiftRightBytesU8x16 => "vpsrldq",
            Self::ConvertI32x4ToF32x4 => "vcvtdq2ps",
            Self::ConvertF32x4ToI32x4Saturating => "vcvttps2dq",
            Self::AlignRightBytesU8x16 => "vpalignr",
            Self::ShuffleU32x4 => "vpshufd",
            Self::MinF32x4 => "vminps",
            Self::MaxF32x4 => "vmaxps",
            Self::MinF64x2 => "vminpd",
            Self::MaxF64x2 => "vmaxpd",
            Self::TableLookup2U8x16 => "vtbl2_u8x16",
            Self::NegF32x4 => "vnegps",
            Self::BitSelectF32x4 => "vbslps",
        }
    }

    pub fn from_mnemonic(mnemonic: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|primitive| primitive.mnemonic() == mnemonic)
    }

    pub fn inputs(self) -> usize {
        match self {
            Self::WrappingAddI16x8
            | Self::WrappingSubI16x8
            | Self::UnpackLowWords
            | Self::UnpackHighWords
            | Self::UnpackLowDoublewords
            | Self::UnpackHighDoublewords
            | Self::UnpackLowQuadwords
            | Self::UnpackHighQuadwords
            | Self::WrappingAddU8x16
            | Self::AlignRightBytesU8x16
            | Self::MinI16x8
            | Self::CmpGtI16x8
            | Self::BitAndI16x8
            | Self::BitAndNotI16x8
            | Self::WrappingAddU32x4
            | Self::UdotU8x16ToU32x4
            | Self::BitXorU64x2
            | Self::ClmulStepU64x2
            | Self::AddF32x4
            | Self::SubF32x4
            | Self::MulF32x4
            | Self::AbsDiffI16x8
            | Self::WrappingMulI16x8
            | Self::ShuffleBytesU8x16
            | Self::BitOrU8x16
            | Self::WrappingAddI32x4
            | Self::WrappingMulI32x4
            | Self::WrappingSubI32x4
            | Self::PackI32x4PairToI16x8Saturating
            | Self::ConcatU8x8
            | Self::NarrowPairI16x8ToU8x16Saturating
            | Self::CmpEqU8x16
            | Self::CmpGtI8x16
            | Self::BitAndU8x16
            | Self::BitAndU32x4
            | Self::BitAndNotU32x4
            | Self::BitXorU32x4
            | Self::BitOrU32x4
            | Self::UnpackLowDoublewordsU32x4
            | Self::UnpackHighDoublewordsU32x4
            | Self::UnpackLowQuadwordsU32x4
            | Self::UnpackHighQuadwordsU32x4
            | Self::AddF32x8
            | Self::SubF32x8
            | Self::MulF32x8
            | Self::WrappingSubU8x16
            | Self::MinU8x16
            | Self::MaxU8x16
            | Self::CmpEqU32x4
            | Self::CmpGtI32x4
            | Self::DivF32x4
            | Self::AddF64x2
            | Self::SubF64x2
            | Self::MulF64x2
            | Self::DivF64x2
            | Self::MulHighI16x8
            | Self::MulHighRoundScaleI16x8
            | Self::WrappingAddU64x2
            | Self::WrappingSubU64x2
            | Self::MaxI16x8
            | Self::CmpEqI16x8
            | Self::WrappingSubU32x4
            | Self::SaturatingAddU8x16
            | Self::SaturatingSubU8x16
            | Self::SaturatingAddI8x16
            | Self::SaturatingSubI8x16
            | Self::SaturatingAddI16x8
            | Self::SaturatingSubI16x8
            | Self::SaturatingAddU16x8
            | Self::SaturatingSubU16x8
            | Self::MinI8x16
            | Self::MaxI8x16
            | Self::MinU16x8
            | Self::MaxU16x8
            | Self::MinI32x4
            | Self::MaxI32x4
            | Self::MinU32x4
            | Self::MaxU32x4
            | Self::AvgU8x16
            | Self::AvgU16x8
            | Self::MulHighU16x8
            | Self::MulAddWordsToI32x4
            | Self::CmpEqU64x2
            | Self::CmpGtI64x2
            | Self::CmpEqF32x4
            | Self::CmpLtF32x4
            | Self::CmpLeF32x4
            | Self::CmpEqF64x2
            | Self::CmpLtF64x2
            | Self::CmpLeF64x2
            | Self::MinF32x4
            | Self::MaxF32x4
            | Self::MinF64x2
            | Self::MaxF64x2 => 2,
            Self::FmaF32x4
            | Self::FmaF32x8
            | Self::FmaF64x2
            | Self::TableLookup2U8x16
            | Self::BitSelectF32x4 => 3,
            Self::ShiftRightI16x8
            | Self::WidenU8x8ToI16x8
            | Self::NarrowI16x8ToU8x8Saturating
            | Self::WidenU8x4ToI16x8
            | Self::NarrowI16x8ToU8x4Saturating
            | Self::LoadI16x4ZeroExtend
            | Self::AbsI16x8
            | Self::AbsI8x16
            | Self::AbsI32x4
            | Self::ShiftRightI32x4
            | Self::WidenI16x4ToI32x4
            | Self::NarrowI32x4ToI16x4Saturating
            | Self::Deinterleave3U8x16
            | Self::Interleave3U8x16
            | Self::Deinterleave4U8x16
            | Self::Interleave4U8x16
            | Self::Interleave4U8x8
            | Self::WidenDupU8x4ToI16x8
            | Self::RoundingShiftRightI32x4
            | Self::WidenLowI16x8ToI32x4
            | Self::WidenHighI16x8ToI32x4
            | Self::MovemaskU8x16
            | Self::ShiftLeftU32x4
            | Self::ShiftRightLogicalU32x4
            | Self::LoadLeU32x4
            | Self::SplatF32x8
            | Self::HsumF32x8
            | Self::SqrtF32x4
            | Self::SqrtF64x2
            | Self::ShiftLeftI16x8
            | Self::ShiftRightLogicalI16x8
            | Self::ShiftLeftU64x2
            | Self::ShiftRightLogicalU64x2
            | Self::ShiftLeftBytesU8x16
            | Self::ShiftRightBytesU8x16
            | Self::ConvertI32x4ToF32x4
            | Self::ConvertF32x4ToI32x4Saturating
            | Self::ShuffleU32x4
            | Self::NegF32x4 => 1,
        }
    }

    /// Constant operands after the arrays, such as the shift count.
    pub fn immediates(self) -> usize {
        match self {
            Self::ShiftRightI16x8
            | Self::ShiftRightI32x4
            | Self::RoundingShiftRightI32x4
            | Self::ShiftLeftU32x4
            | Self::ShiftRightLogicalU32x4
            | Self::ShiftLeftI16x8
            | Self::ShiftRightLogicalI16x8
            | Self::ShiftLeftU64x2
            | Self::ShiftRightLogicalU64x2
            | Self::ShiftLeftBytesU8x16
            | Self::ShiftRightBytesU8x16
            | Self::AlignRightBytesU8x16
            | Self::ShuffleU32x4 => 1,
            _ => 0,
        }
    }

    /// Fixed lane selection for an interleave (0..7 = left input, 8..15 = right).
    pub const fn interleaved_lanes(self) -> Option<[u8; 8]> {
        Some(match self {
            Self::UnpackLowWords => [0, 8, 1, 9, 2, 10, 3, 11],
            Self::UnpackHighWords => [4, 12, 5, 13, 6, 14, 7, 15],
            Self::UnpackLowDoublewords => [0, 1, 8, 9, 2, 3, 10, 11],
            Self::UnpackHighDoublewords => [4, 5, 12, 13, 6, 7, 14, 15],
            Self::UnpackLowQuadwords => [0, 1, 2, 3, 8, 9, 10, 11],
            Self::UnpackHighQuadwords => [4, 5, 6, 7, 12, 13, 14, 15],
            _ => return None,
        })
    }
}

/// Generic core collection operation supplied by the compiler.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CollectionPrimitive {
    Read,
    Borrow,
    BorrowMut,
    Write,
    Range,
    RangeMut,
    ArrayView,
    ArrayViewMut,
    ReadArray,
    BorrowArray,
    BorrowArrayMut,
    WriteArray,
}

/// Splits or merges cells already owned by a live `Run`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RunPartitionOperation {
    Split,
    Merge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RunSliceOperation {
    Shared,
    Mutable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ByteRunOperation {
    InitializeZeroedBytes,
    RetireByteRun,
    RetirePlainRun,
}

/// Free placed scalar primitives in `layout.omg`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlacedPrimitiveOperation {
    Read,
    Write,
    Take,
    Swap,
}

/// Lifecycle action on an `Access` or `Run` placement profile.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlacementOperation {
    Initialize,
    MoveOut,
    View,
    Relocate,
}

/// Whether the profile holds a single resident (`Access`) or a run (`Run`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PlacementContent {
    Resident,
    Run,
}

/// Hosted operations implemented by the compiler for every hosted target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum HostedOperation {
    /// system `Console::write_byte`.
    ConsoleWriteByte,
    /// system `Console::read_byte`.
    ConsoleReadByte,
    /// core `ProcessExit::exit_process`.
    ProcessExit,
}

/// Fixed-image operations implemented by the compiler for `uefi_x86_64`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FixedImageOperation {
    /// core `ProgramStorageEntry::enter`.
    ProgramStorageEntry,
    /// core `ProgramImage::retained_suffix_start`.
    ProgramImageRetainedSuffixStart,
}

impl FixedImageOperation {
    /// Target that provides the fixed-image entry and residency contract.
    pub const TARGET: &'static str = "uefi_x86_64";
}

/// WebAssembly linear-memory and threads operations implemented by the compiler for Wasm targets.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WasmOperation {
    /// core `WasmMemory::grow_pages`.
    MemoryGrow,
    /// core `WasmThreads::wait32`.
    AtomicWait32,
    /// core `WasmThreads::wait64`.
    AtomicWait64,
    /// core `WasmThreads::notify`.
    AtomicNotify,
    /// core `WasmThreads::atomic_wait64`.
    AtomicCellWait64,
    /// core `WasmThreads::atomic_notify`.
    AtomicCellNotify,
}

impl WasmOperation {
    /// Returns true if `target` is a WebAssembly target profile.
    pub fn is_wasm_target(target: &str) -> bool {
        matches!(
            target,
            "wasm32_wasi"
                | "wasm32_freestanding"
                | "wasm32_wasi_p2"
                | "wasm64_wasi"
                | "wasm64_freestanding"
        )
    }
}

/// Compiler-owned terminal edges of a UEFI x86-64 OS handoff.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UefiHandoffOperation {
    /// Nonreturning jump to the loaded OS entry after Boot Services exit.
    Transfer,
    /// Return to UEFI firmware with an `EFI_STATUS` code.
    FirmwareReturn,
}

impl UefiHandoffOperation {
    /// Target that provides the UEFI OS handoff termination contract.
    pub const TARGET: &'static str = "uefi_x86_64";
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SealedDeclaration {
    /// Exactly this package-relative declaration path.
    Exact(&'static str),
    /// Any single-segment member directly under this owner path.
    MemberOf(&'static str),
}

impl SealedDeclaration {
    pub(crate) fn matches(self, declaration: &str) -> bool {
        match self {
            Self::Exact(path) => declaration == path,
            Self::MemberOf(owner) => declaration
                .strip_prefix(owner)
                .and_then(|rest| rest.strip_prefix("::"))
                .is_some_and(|member| !member.is_empty() && !member.contains("::")),
        }
    }
}

struct SealedIntrinsicRow {
    file: &'static str,
    declaration: SealedDeclaration,
    source: BundledFile,
    intrinsic: SealedIntrinsic,
}

const fn row(
    file: &'static str,
    declaration: &'static str,
    source: BundledFile,
    intrinsic: SealedIntrinsic,
) -> SealedIntrinsicRow {
    SealedIntrinsicRow {
        file,
        declaration: SealedDeclaration::Exact(declaration),
        source,
        intrinsic,
    }
}

const fn member_row(
    file: &'static str,
    owner: &'static str,
    source: BundledFile,
    intrinsic: SealedIntrinsic,
) -> SealedIntrinsicRow {
    SealedIntrinsicRow {
        file,
        declaration: SealedDeclaration::MemberOf(owner),
        source,
        intrinsic,
    }
}

const fn lifecycle(operation: PlacementOperation, content: PlacementContent) -> SealedIntrinsic {
    SealedIntrinsic::PlacementLifecycle { operation, content }
}

const ROWS: &[SealedIntrinsicRow] = &[
    row(
        "proof/equality.omg",
        "Equatable",
        BundledFile::CoreEquality,
        SealedIntrinsic::EqualityProtocol,
    ),
    row(
        "proof/equality.omg",
        "EqualImpliesIdentity",
        BundledFile::CoreEquality,
        SealedIntrinsic::EqualityEvidence,
    ),
    row(
        "proof/equality.omg",
        "IdentityImpliesEqual",
        BundledFile::CoreEquality,
        SealedIntrinsic::EqualityEvidence,
    ),
    row(
        "memory/unsafe.omg",
        "borrow_at",
        BundledFile::CoreUnsafe,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NativeBorrow(NativeBorrow::SharedAt)),
    ),
    row(
        "memory/unsafe.omg",
        "borrow_mutable_at",
        BundledFile::CoreUnsafe,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NativeBorrow(
            NativeBorrow::MutableAt,
        )),
    ),
    row(
        "memory/unsafe.omg",
        "upgrade_mutability",
        BundledFile::CoreUnsafe,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NativeBorrow(NativeBorrow::Upgrade)),
    ),
    row(
        "collections/indexing.omg",
        "read",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::Read,
        )),
    ),
    row(
        "collections/indexing.omg",
        "borrow",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::Borrow,
        )),
    ),
    row(
        "collections/indexing.omg",
        "borrow_mut",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::BorrowMut,
        )),
    ),
    row(
        "collections/indexing.omg",
        "write",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::Write,
        )),
    ),
    row(
        "collections/indexing.omg",
        "range",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::Range,
        )),
    ),
    row(
        "collections/indexing.omg",
        "range_mut",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::RangeMut,
        )),
    ),
    row(
        "collections/indexing.omg",
        "view",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::ArrayView,
        )),
    ),
    row(
        "collections/indexing.omg",
        "view_mut",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::ArrayViewMut,
        )),
    ),
    row(
        "collections/indexing.omg",
        "read_array",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::ReadArray,
        )),
    ),
    row(
        "collections/indexing.omg",
        "borrow_array",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::BorrowArray,
        )),
    ),
    row(
        "collections/indexing.omg",
        "borrow_array_mut",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::BorrowArrayMut,
        )),
    ),
    row(
        "collections/indexing.omg",
        "write_array",
        BundledFile::CoreIndexing,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
            CollectionPrimitive::WriteArray,
        )),
    ),
    row(
        "concurrency/atomic.omg",
        "fence",
        BundledFile::CoreAtomic,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::AtomicFence),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpaddw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingAddI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsubw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingSubI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpunpcklwd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UnpackLowWords,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpunpckhwd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UnpackHighWords,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpunpckldq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UnpackLowDoublewords,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpunpckhdq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UnpackHighDoublewords,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpunpcklqdq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UnpackLowQuadwords,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpunpckhqdq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UnpackHighQuadwords,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsraw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShiftRightI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmovzxbw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WidenU8x8ToI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpackuswb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::NarrowI16x8ToU8x8Saturating,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmovzxbw_low4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WidenU8x4ToI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpackuswb_low4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::NarrowI16x8ToU8x4Saturating,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vmovq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::LoadI16x4ZeroExtend,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpaddb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingAddU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpminsw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MinI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpcmpgtw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpGtI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpand",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::BitAndI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpandn",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::BitAndNotI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpabsw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::AbsI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpabsdiffw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::AbsDiffI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmullw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingMulI16x8,
        )),
    ),
    row(
        "numeric/integer.omg",
        "trailing_zeros_u64",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::TrailingZerosU64,
        )),
    ),
    row(
        "numeric/integer.omg",
        "trailing_zeros_u32",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::TrailingZerosU32,
        )),
    ),
    row(
        "numeric/integer.omg",
        "leading_zeros_u64",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::LeadingZerosU64,
        )),
    ),
    row(
        "numeric/integer.omg",
        "leading_zeros_u32",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::LeadingZerosU32,
        )),
    ),
    row(
        "numeric/integer.omg",
        "swap_bytes_u64",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::SwapBytesU64,
        )),
    ),
    row(
        "numeric/integer.omg",
        "swap_bytes_u32",
        BundledFile::CoreInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ScalarBit(
            ScalarBitPrimitive::SwapBytesU32,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmulhw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MulHighI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmulhrsw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MulHighRoundScaleI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpshufb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShuffleBytesU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpor",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::BitOrU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpaddd_i32",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingAddI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmulld",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingMulI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsrad",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShiftRightI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmovsxwd_low4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WidenI16x4ToI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpackssdw_low4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::NarrowI32x4ToI16x4Saturating,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsubd_i32",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingSubI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpackssdw_i16x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::PackI32x4PairToI16x8Saturating,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vdeinterleave3_u8x16",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::Deinterleave3U8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vinterleave3_u8x16",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::Interleave3U8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vconcat_u8x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ConcatU8x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vdeinterleave4_u8x16",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::Deinterleave4U8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vinterleave4_u8x16",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::Interleave4U8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vinterleave4_u8x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::Interleave4U8x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpackuswb_u8x16",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::NarrowPairI16x8ToU8x16Saturating,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vwiden_dup_u8x4_i16x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WidenDupU8x4ToI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vsrshrd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::RoundingShiftRightI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vwiden_low_i16x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WidenLowI16x8ToI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vwiden_high_i16x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WidenHighI16x8ToI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpaddd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingAddU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vudot",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UdotU8x16ToU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpxor",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::BitXorU64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vclmul_step",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ClmulStepU64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vaddps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::AddF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vsubps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SubF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vmulps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MulF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vfmaddps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::FmaF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpcmpeqb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpEqU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpcmpgtb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpGtI8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpand_u8x16",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::BitAndU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmovmskb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MovemaskU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpslld",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShiftLeftU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsrld",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShiftRightLogicalU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpand_u32x4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::BitAndU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpandn_u32x4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::BitAndNotU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpxor_u32x4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::BitXorU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpor_u32x4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::BitOrU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vload_le_u32x4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::LoadLeU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpunpckldq_u32x4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UnpackLowDoublewordsU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpunpckhdq_u32x4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UnpackHighDoublewordsU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpunpcklqdq_u32x4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UnpackLowQuadwordsU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpunpckhqdq_u32x4",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::UnpackHighQuadwordsU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "add_f32x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::AddF32x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "sub_f32x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SubF32x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "mul_f32x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MulF32x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "fma_f32x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::FmaF32x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "splat_f32x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SplatF32x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "hsum_f32x8",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::HsumF32x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsubb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingSubU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpminub",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MinU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmaxub",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MaxU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpcmpeqd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpEqU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpcmpgtd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpGtI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vdivps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::DivF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vaddpd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::AddF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vsubpd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SubF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vmulpd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MulF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vdivpd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::DivF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vsqrtps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SqrtF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vsqrtpd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SqrtF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsllw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShiftLeftI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsrlw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShiftRightLogicalI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsllq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShiftLeftU64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsrlq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShiftRightLogicalU64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vcmpeqps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpEqF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vcmpltps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpLtF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vcmpleps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpLeF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vcmpeqpd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpEqF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vcmpltpd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpLtF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vcmplepd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpLeF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vfmaddpd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::FmaF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpabsb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::AbsI8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpabsd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::AbsI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpslldq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShiftLeftBytesU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsrldq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShiftRightBytesU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vcvtdq2ps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ConvertI32x4ToF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vcvttps2dq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ConvertF32x4ToI32x4Saturating,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpalignr",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::AlignRightBytesU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpshufd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::ShuffleU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vminps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MinF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vmaxps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MaxF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vminpd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MinF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vmaxpd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MaxF64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vtbl2_u8x16",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::TableLookup2U8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vnegps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::NegF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vbslps",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::BitSelectF32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpaddq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingAddU64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsubq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingSubU64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmaxsw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MaxI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpcmpeqw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpEqI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsubd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::WrappingSubU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpaddusb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SaturatingAddU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsubusb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SaturatingSubU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpaddsb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SaturatingAddI8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsubsb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SaturatingSubI8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpaddsw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SaturatingAddI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsubsw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SaturatingSubI16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpaddusw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SaturatingAddU16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpsubusw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::SaturatingSubU16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpminsb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MinI8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmaxsb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MaxI8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpminuw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MinU16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmaxuw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MaxU16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpminsd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MinI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmaxsd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MaxI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpminud",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MinU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmaxud",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MaxU32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpavgb",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::AvgU8x16,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpavgw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::AvgU16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmulhuw",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MulHighU16x8,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpmaddwd",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::MulAddWordsToI32x4,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpcmpeqq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpEqU64x2,
        )),
    ),
    row(
        "hardware/assembly_packed_integer.omg",
        "vpcmpgtq",
        BundledFile::CoreAssemblyPackedInteger,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::PackedInteger(
            PackedIntegerPrimitive::CmpGtI64x2,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "valid_utf8",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteObservation(
            ByteSequencePredicate::ValidUtf8,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "no_nul",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteObservation(
            ByteSequencePredicate::NoNul,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "ascii_only",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteObservation(
            ByteSequencePredicate::AsciiOnly,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "non_empty",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteObservation(
            ByteSequencePredicate::NonEmpty,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "load_u32_le",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteWordAccess(
            ByteWordAccessPrimitive::LoadU32Le,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "load_u64_le",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteWordAccess(
            ByteWordAccessPrimitive::LoadU64Le,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "store_u32_le",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteWordAccess(
            ByteWordAccessPrimitive::StoreU32Le,
        )),
    ),
    row(
        "collections/byte_observation.omg",
        "store_u64_le",
        BundledFile::CoreByteObservation,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteWordAccess(
            ByteWordAccessPrimitive::StoreU64Le,
        )),
    ),
    row(
        "float/float_operations.omg",
        "Float::meaning32",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::FloatProjection),
    ),
    row(
        "float/float_operations.omg",
        "Float::meaning64",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::FloatProjection),
    ),
    member_row(
        "float/float_operations.omg",
        "FloatSemantics",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::FloatSemantics),
    ),
    row(
        "math/nat.omg",
        "Nat::Descending",
        BundledFile::CoreNat,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NaturalRanking),
    ),
    row(
        "math/nat.omg",
        "Nat::BoundedDistance",
        BundledFile::CoreNat,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NaturalRanking),
    ),
    row(
        "math/nat.omg",
        "Nat::IncreasingTo",
        BundledFile::CoreNat,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::NaturalRanking),
    ),
    member_row(
        "float/float_operations.omg",
        "Float",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "F32",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "F64",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "I8",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "I16",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "I32",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "I64",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "U8",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "U16",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "U32",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    member_row(
        "float/float_operations.omg",
        "U64",
        BundledFile::CoreFloatOperations,
        SealedIntrinsic::FloatOperationRequirement,
    ),
    row(
        "memory/layout.omg",
        "LayoutTarget",
        BundledFile::CoreLayout,
        SealedIntrinsic::LayoutTargetData,
    ),
    row(
        "memory/layout.omg",
        "LayoutStorage",
        BundledFile::CoreLayout,
        SealedIntrinsic::LayoutStorageData,
    ),
    row(
        "memory/layout.omg",
        "layout_target_facts",
        BundledFile::CoreLayout,
        SealedIntrinsic::LayoutTargetFacts,
    ),
    row(
        "memory/layout.omg",
        "layout_plan_place_private",
        BundledFile::CoreLayout,
        SealedIntrinsic::PrivateLayoutPlacement,
    ),
    row(
        "memory/layout.omg",
        "layout_plan_place_private_field",
        BundledFile::CoreLayout,
        SealedIntrinsic::PrivateLayoutPlacement,
    ),
    row(
        "memory/layout.omg",
        "read",
        BundledFile::CoreLayout,
        SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Read),
    ),
    row(
        "memory/layout.omg",
        "write",
        BundledFile::CoreLayout,
        SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Write),
    ),
    row(
        "memory/layout.omg",
        "take",
        BundledFile::CoreLayout,
        SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Take),
    ),
    row(
        "memory/layout.omg",
        "swap",
        BundledFile::CoreLayout,
        SealedIntrinsic::PlacedPrimitive(PlacedPrimitiveOperation::Swap),
    ),
    row(
        "memory/access.omg",
        "view",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::View, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "view_mut",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::View, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "view_resident_mut",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::View, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "initialize_from_profile",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::Initialize, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "extract_resident",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::MoveOut, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "view_from_profile",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::View, PlacementContent::Resident),
    ),
    row(
        "memory/access.omg",
        "view_mut_from_profile",
        BundledFile::CoreAccess,
        lifecycle(PlacementOperation::View, PlacementContent::Resident),
    ),
    row(
        "memory/run.omg",
        "retire_empty",
        BundledFile::CoreRun,
        SealedIntrinsic::EmptyRunRelease,
    ),
    row(
        "memory/run.omg",
        "split",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::RunPartition(
            RunPartitionOperation::Split,
        )),
    ),
    row(
        "memory/run.omg",
        "merge",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::RunPartition(
            RunPartitionOperation::Merge,
        )),
    ),
    row(
        "memory/run.omg",
        "Run::as_slice",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::RunSlice(RunSliceOperation::Shared)),
    ),
    row(
        "memory/run.omg",
        "Run::as_mut_slice",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::RunSlice(RunSliceOperation::Mutable)),
    ),
    row(
        "memory/run.omg",
        "Run::initialize_zeroed_bytes",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteRun(
            ByteRunOperation::InitializeZeroedBytes,
        )),
    ),
    row(
        "memory/run.omg",
        "Run::initialize_zeroed",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ZeroedRun),
    ),
    row(
        "memory/run.omg",
        "Run::retire_byte_run",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteRun(
            ByteRunOperation::RetireByteRun,
        )),
    ),
    row(
        "memory/run.omg",
        "Run::retire_plain",
        BundledFile::CoreRun,
        SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::ByteRun(
            ByteRunOperation::RetirePlainRun,
        )),
    ),
    row(
        "memory/run.omg",
        "Run::initialize_from_profile",
        BundledFile::CoreRun,
        lifecycle(PlacementOperation::Initialize, PlacementContent::Run),
    ),
    row(
        "memory/run.omg",
        "Run::extract_from_profile",
        BundledFile::CoreRun,
        lifecycle(PlacementOperation::MoveOut, PlacementContent::Run),
    ),
    row(
        "memory/run.omg",
        "Run::relocate_from_profiles",
        BundledFile::CoreRun,
        lifecycle(PlacementOperation::Relocate, PlacementContent::Run),
    ),
    row(
        "memory/layout.omg",
        "Accessor",
        BundledFile::CoreLayout,
        SealedIntrinsic::PlacedAccessorTemplate,
    ),
    row(
        "process/process_exit_native.omg",
        "ProcessExitPrimitive",
        BundledFile::CoreProcessExitNative,
        SealedIntrinsic::HostedPrimitive(HostedOperation::ProcessExit),
    ),
    row(
        "process/process_exit.omg",
        "ProcessExit::exit_process",
        BundledFile::CoreProcessExit,
        SealedIntrinsic::HostedRequirement(HostedOperation::ProcessExit),
    ),
    row(
        "memory/extent.omg",
        "ProgramStorageEntry::enter",
        BundledFile::CoreExtent,
        SealedIntrinsic::FixedImageRequirement(FixedImageOperation::ProgramStorageEntry),
    ),
    row(
        "memory/extent.omg",
        "ProgramStorageEntryNativeProvider::ProgramStorageEntry::enter",
        BundledFile::CoreExtent,
        SealedIntrinsic::FixedImageRealization(FixedImageOperation::ProgramStorageEntry),
    ),
    row(
        "process/program_image.omg",
        "ProgramImage::retained_suffix_start",
        BundledFile::CoreProgramImage,
        SealedIntrinsic::FixedImageRequirement(
            FixedImageOperation::ProgramImageRetainedSuffixStart,
        ),
    ),
    row(
        "process/program_image.omg",
        "ProgramImageNativeProvider::ProgramImage::retained_suffix_start",
        BundledFile::CoreProgramImage,
        SealedIntrinsic::FixedImageRealization(
            FixedImageOperation::ProgramImageRetainedSuffixStart,
        ),
    ),
    row(
        "wasm_primitives.omg",
        "WasmMemory::grow_pages",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::MemoryGrow),
    ),
    row(
        "wasm_primitives.omg",
        "WasmMemoryNativeProvider::WasmMemory::grow_pages",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::MemoryGrow),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreads::wait32",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::AtomicWait32),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreadsNativeProvider::WasmThreads::wait32",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::AtomicWait32),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreads::wait64",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::AtomicWait64),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreadsNativeProvider::WasmThreads::wait64",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::AtomicWait64),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreads::notify",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::AtomicNotify),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreadsNativeProvider::WasmThreads::notify",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::AtomicNotify),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreads::atomic_wait64",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::AtomicCellWait64),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreadsNativeProvider::WasmThreads::atomic_wait64",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::AtomicCellWait64),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreads::atomic_notify",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRequirement(WasmOperation::AtomicCellNotify),
    ),
    row(
        "wasm_primitives.omg",
        "WasmThreadsNativeProvider::WasmThreads::atomic_notify",
        BundledFile::CoreWasmPrimitives,
        SealedIntrinsic::WasmRealization(WasmOperation::AtomicCellNotify),
    ),
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("X86StaticInterruptScope::run"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Install),
    },
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("X86StaticInterruptScope::run_with_state"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Install),
    },
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("view_static_interrupt_context"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::Context),
    },
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("begin_static_interrupt_completion"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::BeginCompletion),
    },
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("finish_static_interrupt_completion"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::FinishCompletion),
    },
    SealedIntrinsicRow {
        file: "hardware/static_interrupt.omg",
        declaration: SealedDeclaration::Exact("view_static_interrupt_arrival_frame"),
        source: BundledFile::CoreStaticInterrupt,
        intrinsic: SealedIntrinsic::StaticInterrupt(StaticInterruptOperation::ArrivalFrame),
    },
    row(
        "concurrency/activation.omg",
        "Activation::try_claim",
        BundledFile::CoreActivation,
        SealedIntrinsic::ActivationClaim(ActivationClaimOperation::TryClaim),
    ),
    row(
        "concurrency/activation.omg",
        "ActivationClaim::bytes",
        BundledFile::CoreActivation,
        SealedIntrinsic::ActivationClaim(ActivationClaimOperation::Bytes),
    ),
    row(
        "concurrency/activation.omg",
        "ActivationClaim::release",
        BundledFile::CoreActivation,
        SealedIntrinsic::ActivationClaim(ActivationClaimOperation::Release),
    ),
    row(
        "concurrency/activation.omg",
        "ActivationClaim",
        BundledFile::CoreActivation,
        SealedIntrinsic::ActivationClaimData,
    ),
    row(
        "concurrency/activation.omg",
        "park",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::Park),
    ),
    row(
        "concurrency/activation.omg",
        "prepare",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::Prepare),
    ),
    row(
        "concurrency/activation.omg",
        "step_fixed",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::StepFixed),
    ),
    row(
        "concurrency/activation.omg",
        "step_fixed_progress",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::StepFixedProgress),
    ),
    row(
        "concurrency/activation.omg",
        "step_split",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::StepSplit),
    ),
    row(
        "concurrency/activation.omg",
        "step_split_progress",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::StepSplitProgress),
    ),
    row(
        "concurrency/activation.omg",
        "resume",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::Resume),
    ),
    row(
        "concurrency/activation.omg",
        "park_shared",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::ParkShared),
    ),
    row(
        "concurrency/activation.omg",
        "park_mutable",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::ParkMutable),
    ),
    row(
        "concurrency/activation.omg",
        "open_lease",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::OpenLease),
    ),
    row(
        "concurrency/activation.omg",
        "lease_get",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::LeaseGet),
    ),
    row(
        "concurrency/activation.omg",
        "lease_get_mutable",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::LeaseGetMutable),
    ),
    row(
        "concurrency/activation.omg",
        "resume_lease",
        BundledFile::CoreActivation,
        SealedIntrinsic::OwnedActivation(ActivationOperation::ResumeLease),
    ),
    row(
        "types/provider.omg",
        "Provider",
        BundledFile::CoreProvider,
        SealedIntrinsic::OwnedProviderData,
    ),
    SealedIntrinsicRow {
        file: "concurrency/task.omg",
        declaration: SealedDeclaration::Exact("TaskRuntime::start"),
        source: BundledFile::CoreTask,
        intrinsic: SealedIntrinsic::TaskRuntimeStart,
    },
    SealedIntrinsicRow {
        file: "concurrency/task.omg",
        declaration: SealedDeclaration::Exact("TaskRuntime::try_start"),
        source: BundledFile::CoreTask,
        intrinsic: SealedIntrinsic::TaskRuntimeTryStart,
    },
    row(
        "process/uefi_handoff_termination.omg",
        "UefiOsHandoffTermination::transfer",
        BundledFile::CoreUefiHandoffTermination,
        SealedIntrinsic::UefiHandoffTermination(UefiHandoffOperation::Transfer),
    ),
    row(
        "process/uefi_handoff_termination.omg",
        "UefiOsHandoffTermination::firmware_return",
        BundledFile::CoreUefiHandoffTermination,
        SealedIntrinsic::UefiHandoffTermination(UefiHandoffOperation::FirmwareReturn),
    ),
];

/// Location of a declaration known to the catalog.
pub struct BundledDeclaration {
    pub file: &'static Path,
    pub declaration: &'static str,
    pub source: BundledFile,
}

pub struct SealedIntrinsicCatalog;

impl SealedIntrinsicCatalog {
    /// Returns the single exact declaration for `intrinsic`, or `None` for
    /// member-family entries.
    pub fn exact_declaration(intrinsic: SealedIntrinsic) -> Option<BundledDeclaration> {
        let mut matches = ROWS.iter().filter(|row| row.intrinsic == intrinsic);
        let (Some(row), None) = (matches.next(), matches.next()) else {
            return None;
        };
        let SealedDeclaration::Exact(declaration) = row.declaration else {
            return None;
        };
        Some(BundledDeclaration {
            file: Path::new(row.file),
            declaration,
            source: row.source,
        })
    }

    /// Returns the sealed intrinsic matching `file`, `declaration`, and `matches_source`.
    pub fn match_declaration(
        file: &Path,
        declaration: &str,
        matches_source: impl Fn(BundledFile) -> bool,
    ) -> Option<SealedIntrinsic> {
        ROWS.iter()
            .find(|row| {
                file == Path::new(row.file)
                    && row.declaration.matches(declaration)
                    && matches_source(row.source)
            })
            .map(|row| row.intrinsic)
    }

    /// Returns the intrinsic for an already verified bundled core file and declaration.
    pub fn classify_bundled(file: BundledFile, declaration: &str) -> Option<SealedIntrinsic> {
        ROWS.iter()
            .find(|row| row.source == file && row.declaration.matches(declaration))
            .map(|row| row.intrinsic)
    }
}

#[cfg(test)]
mod tests;
