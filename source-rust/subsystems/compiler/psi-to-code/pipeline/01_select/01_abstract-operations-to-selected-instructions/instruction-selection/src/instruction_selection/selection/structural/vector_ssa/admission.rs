// Vector SSA place-admission predicates for instructions, successors, terminators, and packed ops.

use super::super::aggregates::place_aliasing::PlaceAliasingFacts;
use super::super::scalars::packed_f32x8::is_f32x8_op;
use super::super::scalars::packed_int256::is_int256_op;
use super::super::{LegalizedScalarInstructionKind, PlaceId};
use super::emission::avx2_packed_input_chunk_bytes;
use super::{CandidateKind, MAX_VECTOR_CHUNKS, VectorMemoryReason, VectorSsaSpec};
use crate::instruction_selection::native_geometry::NativeFunction;
use legalized_operations::LegalizedScalarTerminator;
use selected_instructions::{MachineSemanticKind, SelectedConstraintKeys};
use semantic_vocabulary::OperationId;
use target::{Architecture, NativeTarget, X86FeatureSet, X86TargetFeature};
use terminal_psi::{RecordFieldValue, StructuralAccess};

pub(super) fn is_defining_mention(
    kind: CandidateKind,
    operation: OperationId,
    place: PlaceId,
    place_aliasing: &PlaceAliasingFacts,
) -> bool {
    match kind {
        CandidateKind::PackedOp { def_op, .. }
        | CandidateKind::WrapperRecord { def_op, .. }
        | CandidateKind::MultiFieldVectorRecord { def_op, .. }
        | CandidateKind::LeafCopy { def_op, .. }
        | CandidateKind::MemoryLeafLoad { def_op, .. }
        | CandidateKind::HomogeneousSplat { def_op, .. }
        | CandidateKind::Gpr64Pair { def_op, .. }
        | CandidateKind::ZeroedVector { def_op, .. }
        | CandidateKind::SharedRefAlias { def_op, .. } => operation == def_op,
        CandidateKind::DeferredLocal { source_place, .. } => {
            place_aliasing.is_deferred_establish(operation, place)
                || place_aliasing.is_deferred_store(operation, place, source_place)
        }
        CandidateKind::BlockParameter { .. } | CandidateKind::EntryVector128 => false,
    }
}

pub(super) fn packed_op_uses_zmm(
    kind: &LegalizedScalarInstructionKind,
    features: X86FeatureSet,
) -> bool {
    use semantic_vocabulary::{
        PackedFloatBinaryOperation as FBin, PackedFloatTernaryOperation as FTern,
        PackedIntegerBinaryOperation as IBin, PackedIntegerTernaryOperation as ITern,
    };
    match kind {
        LegalizedScalarInstructionKind::PackedFloatBinary { operation, .. } => match operation {
            FBin::AddF32x16 | FBin::MulF32x16 => features.contains(X86TargetFeature::Avx512f),
            FBin::AddF32x4
            | FBin::SubF32x4
            | FBin::MulF32x4
            | FBin::AddF32x8
            | FBin::SubF32x8
            | FBin::MulF32x8
            | FBin::DivF32x4
            | FBin::AddF64x2
            | FBin::SubF64x2
            | FBin::MulF64x2
            | FBin::DivF64x2
            | FBin::CmpEqF32x4
            | FBin::CmpLtF32x4
            | FBin::CmpLeF32x4
            | FBin::CmpEqF64x2
            | FBin::CmpLtF64x2
            | FBin::CmpLeF64x2
            | FBin::MinF32x4
            | FBin::MaxF32x4
            | FBin::MinF64x2
            | FBin::MaxF64x2
            | FBin::MinF32x8
            | FBin::MaxF32x8
            | FBin::ConcatPairF32x4ToF32x8
            | FBin::CmpEqF32x8
            | FBin::CmpLtF32x8
            | FBin::CmpLeF32x8 => false,
        },
        LegalizedScalarInstructionKind::PackedFloatTernary { operation, .. } => match operation {
            FTern::FmaF32x16 => features.contains(X86TargetFeature::Avx512f),
            FTern::FmaF32x4
            | FTern::FmaF32x8
            | FTern::FmaF64x2
            | FTern::BitSelectF32x4
            | FTern::BitSelectF32x8 => false,
        },
        LegalizedScalarInstructionKind::PackedIntegerTernary { operation, .. } => match operation {
            ITern::UsdotAddU8I8x64ToI32x16 => features.contains(X86TargetFeature::Avx512Vnni),
            ITern::TableLookup2U8x16
            | ITern::MulAddI16x8
            | ITern::MulSubI16x8
            | ITern::WidenMulAddU8x8ToU16x8
            | ITern::UdotAddU8x16ToU32x4
            | ITern::SdotAddI8x16ToI32x4
            | ITern::SdotAddI8x32ToI32x8
            | ITern::UsdotAddU8I8x16ToI32x4
            | ITern::Sha256Rounds2
            | ITern::Sha256HashUpper
            | ITern::Sha256HashLower
            | ITern::Sha256Schedule1
            | ITern::ExclusiveOr3
            | ITern::BitClearExclusiveOr
            | ITern::UsdotAddU8I8x32ToI32x8 => false,
        },
        LegalizedScalarInstructionKind::PackedIntegerBinary { operation, .. } => {
            let required_feature = match operation {
                IBin::WrappingAddU16x32
                | IBin::WrappingSubU16x32
                | IBin::WrappingMulU16x32
                | IBin::SaturatingAddU16x32
                | IBin::SaturatingSubU16x32
                | IBin::MinU16x32
                | IBin::MaxU16x32
                | IBin::WrappingAddI8x64
                | IBin::WrappingSubI8x64
                | IBin::SaturatingAddI8x64
                | IBin::SaturatingSubI8x64
                | IBin::MinI8x64
                | IBin::MaxI8x64 => Some(X86TargetFeature::Avx512bw),
                IBin::BitAndU16x32
                | IBin::BitOrU16x32
                | IBin::BitXorU16x32
                | IBin::BitAndI64x8
                | IBin::BitOrI64x8
                | IBin::BitXorI64x8
                | IBin::WrappingAddI64x8
                | IBin::WrappingSubI64x8
                | IBin::BitAndI8x64
                | IBin::BitOrI8x64
                | IBin::BitXorI8x64 => Some(X86TargetFeature::Avx512f),
                IBin::WrappingAddI16x8
                | IBin::WrappingSubI16x8
                | IBin::ShuffleI16x8 { .. }
                | IBin::WrappingAddU8x16
                | IBin::MinI16x8
                | IBin::CmpGtI16x8
                | IBin::BitAndI16x8
                | IBin::BitAndNotI16x8
                | IBin::WrappingAddU32x4
                | IBin::UdotU8x16ToU32x4
                | IBin::BitXorU64x2
                | IBin::ClmulStepU64x2
                | IBin::ClmulProductU64x2 { .. }
                | IBin::AesEncryptRound
                | IBin::AesEncryptLastRound
                | IBin::AesDecryptRound
                | IBin::AesDecryptLastRound
                | IBin::AesEncryptAfterKey
                | IBin::AesDecryptAfterKey
                | IBin::Sha256Message1
                | IBin::Sha256Message2
                | IBin::RotateAndExclusiveOr1
                | IBin::AbsDiffI16x8
                | IBin::WrappingMulI16x8
                | IBin::ShuffleBytesU8x16
                | IBin::BitOrU8x16
                | IBin::WrappingAddI32x4
                | IBin::WrappingMulI32x4
                | IBin::WrappingSubI32x4
                | IBin::PackI32x4PairToI16x8Saturating
                | IBin::ConcatU8x8
                | IBin::NarrowPairI16x8ToU8x16Saturating
                | IBin::CmpEqU8x16
                | IBin::CmpGtI8x16
                | IBin::BitAndU8x16
                | IBin::BitAndU32x4
                | IBin::BitAndNotU32x4
                | IBin::BitXorU32x4
                | IBin::BitOrU32x4
                | IBin::UnpackLowDoublewordsU32x4
                | IBin::UnpackHighDoublewordsU32x4
                | IBin::UnpackLowQuadwordsU32x4
                | IBin::UnpackHighQuadwordsU32x4
                | IBin::WrappingSubU8x16
                | IBin::MinU8x16
                | IBin::MaxU8x16
                | IBin::CmpEqU32x4
                | IBin::CmpGtI32x4
                | IBin::MulHighI16x8
                | IBin::MulHighRoundScaleI16x8
                | IBin::WrappingAddU64x2
                | IBin::WrappingSubU64x2
                | IBin::MaxI16x8
                | IBin::CmpEqI16x8
                | IBin::WrappingSubU32x4
                | IBin::SaturatingAddU8x16
                | IBin::SaturatingSubU8x16
                | IBin::SaturatingAddI8x16
                | IBin::SaturatingSubI8x16
                | IBin::SaturatingAddI16x8
                | IBin::SaturatingSubI16x8
                | IBin::SaturatingAddU16x8
                | IBin::SaturatingSubU16x8
                | IBin::MinI8x16
                | IBin::MaxI8x16
                | IBin::MinU16x8
                | IBin::MaxU16x8
                | IBin::MinI32x4
                | IBin::MaxI32x4
                | IBin::MinU32x4
                | IBin::MaxU32x4
                | IBin::AvgU8x16
                | IBin::AvgU8x8
                | IBin::AvgU16x8
                | IBin::MulHighU16x8
                | IBin::MulAddWordsToI32x4
                | IBin::CmpEqU64x2
                | IBin::CmpGtI64x2
                | IBin::AlignRightBytesU8x16 { .. }
                | IBin::UnpackLowDoublewordsI32x4
                | IBin::UnpackHighDoublewordsI32x4
                | IBin::UnpackLowQuadwordsI32x4
                | IBin::UnpackHighQuadwordsI32x4
                | IBin::BitAndI32x4
                | IBin::BitAndNotI32x4
                | IBin::BitOrI32x4
                | IBin::BitXorI32x4
                | IBin::BitOrI16x8
                | IBin::BitXorI16x8
                | IBin::BitAndU16x8
                | IBin::BitAndNotU16x8
                | IBin::BitOrU16x8
                | IBin::BitXorU16x8
                | IBin::BitAndI8x16
                | IBin::BitAndNotI8x16
                | IBin::BitOrI8x16
                | IBin::BitXorI8x16
                | IBin::BitAndNotU8x16
                | IBin::WidenAddU8x8ToI16x8
                | IBin::WidenAddLowU8x16ToI16x8
                | IBin::WidenAddHighU8x16ToI16x8
                | IBin::WidenMulU8x8ToU16x8
                | IBin::WrappingAddI16x16
                | IBin::WrappingSubI16x16
                | IBin::MulAddWordsI16x16ToI32x8
                | IBin::WrappingAddI32x8
                | IBin::WrappingSubI32x8
                | IBin::WrappingMulI32x8
                | IBin::PackI32x8PairToI16x16Saturating
                | IBin::NarrowPairI16x16ToU8x32Saturating
                | IBin::WrappingAddU8x32
                | IBin::WrappingSubU8x32
                | IBin::SaturatingAddU8x32
                | IBin::SaturatingAddI8x32
                | IBin::WrappingAddU16x16
                | IBin::WrappingSubU16x16
                | IBin::WrappingMulU16x16
                | IBin::SaturatingAddU16x16
                | IBin::SaturatingSubU16x16
                | IBin::MinU16x16
                | IBin::MaxU16x16
                | IBin::CmpEqU16x16
                | IBin::BitAndU16x16
                | IBin::BitOrU16x16
                | IBin::BitXorU16x16
                | IBin::WrappingAddI64x4
                | IBin::WrappingSubI64x4
                | IBin::CmpEqI64x4
                | IBin::CmpGtI64x4
                | IBin::BitAndI64x4
                | IBin::BitOrI64x4
                | IBin::BitXorI64x4
                | IBin::SaturatingSubI8x32
                | IBin::MinI8x32
                | IBin::MaxI8x32
                | IBin::CmpGtI8x32
                | IBin::BitAndNotU8x32
                | IBin::SaturatingSubU8x32
                | IBin::BitXorU8x32
                | IBin::BitAndU8x32
                | IBin::BitOrU8x32
                | IBin::MinU8x32
                | IBin::ShuffleBytesU8x32
                | IBin::MaxU8x32
                | IBin::EqualU8x32
                | IBin::UnpackLowWordsInLanesI16x16
                | IBin::UnpackHighWordsInLanesI16x16
                | IBin::PackI32x8PairInLanesToI16x16Saturating
                | IBin::UnpackLowDoublewordsInLanesI16x16
                | IBin::UnpackHighDoublewordsInLanesI16x16
                | IBin::UnpackLowQuadwordsInLanesI16x16
                | IBin::UnpackHighQuadwordsInLanesI16x16
                | IBin::NarrowPairInLanesI16x16ToU8x32Saturating
                | IBin::BroadcastPairI16x4ToI16x16
                | IBin::ConcatPairU8x16ToU8x32
                | IBin::CmpGeU16x8
                | IBin::CmpGtU16x8
                | IBin::SubHalvingU16x8
                | IBin::ShiftLanesI16x8
                | IBin::ShiftLanesU16x8
                | IBin::WrappingMulI16x16
                | IBin::MulHighRoundScaleI16x16
                | IBin::UnpackLowDwordsInLanesI32x8
                | IBin::UnpackHighDwordsInLanesI32x8
                | IBin::UnpackLowBytesInLanesU8x32
                | IBin::UnpackHighBytesInLanesU8x32
                | IBin::UnpackLowWordsInLanesU8x32
                | IBin::UnpackHighWordsInLanesU8x32
                | IBin::MinI32x8
                | IBin::MaxI32x8
                | IBin::BitAndI32x8
                | IBin::BitOrI32x8
                | IBin::PermuteVarI32x8
                | IBin::MinI16x16
                | IBin::MaxI16x16
                | IBin::BitOrI16x16
                | IBin::CmpGtI16x16
                | IBin::BitAndI16x16
                | IBin::BitAndNotI16x16
                | IBin::AbsDiffI16x16
                | IBin::ConcatPairI16x8ToI16x16
                | IBin::ConcatPairI32x4ToI32x8
                | IBin::MulHighI16x16
                | IBin::MulAddBytesU8x16I8x16SaturatingToI16x8
                | IBin::MulAddBytesU8x32I8x32SaturatingToI16x16
                | IBin::AlignRightBytesU8x32 { .. }
                | IBin::Permute2x128I16x16 { .. }
                | IBin::UnpackLowBytesU8x16
                | IBin::UnpackHighBytesU8x16
                | IBin::UnpackLowWordsU8x16
                | IBin::UnpackHighWordsU8x16
                | IBin::UnpackLowDoublewordsU8x16
                | IBin::UnpackHighDoublewordsU8x16
                | IBin::UnpackLowQuadwordsU8x16
                | IBin::UnpackHighQuadwordsU8x16 => None,
            };
            required_feature.is_some_and(|feature| features.contains(feature))
        }
        LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
        | LegalizedScalarInstructionKind::StaticInterrupt { .. }
        | LegalizedScalarInstructionKind::AccessLifecycle { .. }
        | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
        | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
        | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
        | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
        | LegalizedScalarInstructionKind::CoreResidentStore { .. }
        | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
        | LegalizedScalarInstructionKind::CoreResidentProject { .. }
        | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
        | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
        | LegalizedScalarInstructionKind::MachineAddress { .. }
        | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
        | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
        | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
        | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
        | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
        | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
        | LegalizedScalarInstructionKind::FxState { .. }
        | LegalizedScalarInstructionKind::RegisterAccess { .. }
        | LegalizedScalarInstructionKind::PortWrite { .. }
        | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
        | LegalizedScalarInstructionKind::AtomicFence { .. }
        | LegalizedScalarInstructionKind::SelectMachine { .. }
        | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
        | LegalizedScalarInstructionKind::AtomicAccess { .. }
        | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
        | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
        | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
        | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
        | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
        | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
        | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
        | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
        | LegalizedScalarInstructionKind::EstablishRecord { .. }
        | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
        | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
        | LegalizedScalarInstructionKind::EstablishCase { .. }
        | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
        | LegalizedScalarInstructionKind::EstablishReference { .. }
        | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
        | LegalizedScalarInstructionKind::StoreStructuralField { .. }
        | LegalizedScalarInstructionKind::Constant(_)
        | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
        | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
        | LegalizedScalarInstructionKind::BorrowAt { .. }
        | LegalizedScalarInstructionKind::UpgradeMutability { .. }
        | LegalizedScalarInstructionKind::ReleaseReference { .. }
        | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
        | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
        | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
        | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
        | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
        | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
        | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
        | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
        | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
        | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
        | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
        | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
        | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
        | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
        | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
        | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
        | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
        | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
        | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
        | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
        | LegalizedScalarInstructionKind::EstablishElementView { .. }
        | LegalizedScalarInstructionKind::ElementViewWrite { .. }
        | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
        | LegalizedScalarInstructionKind::ElementViewRead { .. }
        | LegalizedScalarInstructionKind::ElementViewLength { .. }
        | LegalizedScalarInstructionKind::BooleanNot { .. }
        | LegalizedScalarInstructionKind::IntegerWiden { .. }
        | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
        | LegalizedScalarInstructionKind::ScalarSelect { .. }
        | LegalizedScalarInstructionKind::ScalarClassify { .. }
        | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
        | LegalizedScalarInstructionKind::IntegerExactCast { .. }
        | LegalizedScalarInstructionKind::Call(_)
        | LegalizedScalarInstructionKind::BoundarySettlement(_)
        | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
        | LegalizedScalarInstructionKind::SaturatingBinary { .. }
        | LegalizedScalarInstructionKind::TrappingBinary { .. }
        | LegalizedScalarInstructionKind::TrappingConvert { .. }
        | LegalizedScalarInstructionKind::WrappingRemainder { .. }
        | LegalizedScalarInstructionKind::WrappingDivide { .. }
        | LegalizedScalarInstructionKind::WrappingAdd { .. }
        | LegalizedScalarInstructionKind::WrappingSubtract { .. }
        | LegalizedScalarInstructionKind::WrappingMultiply { .. }
        | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
        | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
        | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
        | LegalizedScalarInstructionKind::ExactShiftRight { .. }
        | LegalizedScalarInstructionKind::ExactBinary { .. }
        | LegalizedScalarInstructionKind::BitwiseAnd { .. }
        | LegalizedScalarInstructionKind::BitwiseOr { .. }
        | LegalizedScalarInstructionKind::BitwiseXor { .. }
        | LegalizedScalarInstructionKind::BitwiseNot { .. }
        | LegalizedScalarInstructionKind::BitOp { .. }
        | LegalizedScalarInstructionKind::Compare { .. } => false,
    }
}

pub(super) fn supports_materialize_zero(
    chunk_bytes: u32,
    constraints: &SelectedConstraintKeys,
) -> bool {
    let semantic = match chunk_bytes {
        16 => MachineSemanticKind::PackedMaterializeZero,
        32 => MachineSemanticKind::PackedMaterializeZero256,
        64 => MachineSemanticKind::PackedMaterializeZero512,
        _ => return false,
    };
    constraints.for_semantic(semantic).is_some()
}

pub(super) fn supports_broadcast_gpr(
    chunk_bytes: u32,
    lane_bytes: u8,
    features: X86FeatureSet,
    constraints: &SelectedConstraintKeys,
) -> bool {
    match chunk_bytes {
        16 => constraints
            .for_semantic(MachineSemanticKind::PackedBroadcastGpr)
            .is_some(),
        32 => {
            features.contains(X86TargetFeature::Avx2)
                && constraints
                    .for_semantic(MachineSemanticKind::PackedBroadcastGpr256)
                    .is_some()
        }
        64 => {
            features.contains(X86TargetFeature::Avx512f)
                && (lane_bytes >= 4 || features.contains(X86TargetFeature::Avx512bw))
                && constraints
                    .for_semantic(MachineSemanticKind::PackedBroadcastGpr512)
                    .is_some()
        }
        _ => false,
    }
}

pub(super) fn vector_slice_compatible(
    source_spec: VectorSsaSpec,
    slice_spec: VectorSsaSpec,
    byte_offset: u32,
) -> bool {
    source_spec.chunk_bytes == slice_spec.chunk_bytes
        && byte_offset.is_multiple_of(source_spec.chunk_bytes)
        && byte_offset
            .checked_add(slice_spec.total_bytes)
            .is_some_and(|slice_end| slice_end <= source_spec.total_bytes)
}

pub(super) fn ordinary_vector_leaf_copy_path(
    path: &operation_operands::structural_stores::StructuralCopyPath,
) -> bool {
    match path {
        operation_operands::structural_stores::StructuralCopyPath::Ordinary(segments) => {
            segments.is_empty()
                || segments
                    .iter()
                    .all(|segment| matches!(segment, terminal_psi::StructuralPathSegment::Field(_)))
                || (matches!(
                    segments.first(),
                    Some(terminal_psi::StructuralPathSegment::Referent)
                ) && segments[1..].iter().all(|segment| {
                    matches!(segment, terminal_psi::StructuralPathSegment::Field(_))
                }))
        }
        operation_operands::structural_stores::StructuralCopyPath::Case(_) => false,
    }
}

fn memory_backed_leaf_copy_admits_vector_source(
    source: &NativeFunction<'_>,
    source_place: PlaceId,
    spec: VectorSsaSpec,
    constraints: &SelectedConstraintKeys,
    result: &terminal_psi::StructuralOperationResult,
    byte_offset: u32,
    byte_size: u32,
    path: &operation_operands::structural_stores::StructuralCopyPath,
) -> bool {
    if byte_offset != 0 || byte_size != spec.total_bytes {
        return false;
    }
    let has_packed_store = match spec.chunk_bytes {
        16 => constraints.packed_store_128.is_some(),
        32 => constraints.packed_store_256.is_some(),
        64 => constraints.packed_store_512.is_some(),
        _ => false,
    };
    if !has_packed_store {
        return false;
    }
    let Ok(result_declaration) = source.geometry().declaration(result.structural_type) else {
        return false;
    };
    if result_declaration.shape.is_view_descriptor()
        || matches!(
            result_declaration.shape,
            terminal_psi::StructuralTypeShape::Reference { .. }
        )
    {
        return false;
    }
    let Some(root_type) =
        crate::instruction_selection::selection::reference_input::root_type(source, source_place)
    else {
        return false;
    };
    let Ok(root_declaration) = source.geometry().declaration(root_type) else {
        return false;
    };
    if root_declaration.shape.is_view_descriptor()
        || matches!(
            root_declaration.shape,
            terminal_psi::StructuralTypeShape::Reference { .. }
        )
    {
        return false;
    }
    let operation_operands::structural_stores::StructuralCopyPath::Ordinary(segments) = path else {
        return false;
    };
    if segments.is_empty() {
        return true;
    }
    if !segments
        .iter()
        .all(|segment| matches!(segment, terminal_psi::StructuralPathSegment::Field(_)))
    {
        return false;
    }
    crate::instruction_selection::structural_inputs::structural_reference_input::leaf_copy_geometry(
        root_type,
        crate::instruction_selection::selection::arrival_parameter_input::parameter(
            source,
            source_place,
        ),
        segments,
        result.structural_type,
        source.geometry(),
    )
    .is_some_and(|geometry| {
        geometry.readable && geometry.pointer_slots.is_empty() && geometry.byte_offset == 0
    })
}

pub(super) fn element_view_stride(
    source: &NativeFunction<'_>,
    view_type: semantic_vocabulary::StructuralTypeId,
) -> Option<u64> {
    let declaration = source.geometry().declaration(view_type).ok()?;
    let terminal_psi::StructuralTypeShape::ElementView { element, .. } = declaration.shape else {
        return None;
    };
    let element_shape = source.geometry().shape(element).ok()?;
    let stride =
        crate::instruction_selection::structural_inputs::structural_reference_input::align(
            element_shape.byte_size,
            element_shape.alignment,
        )?;
    (stride > 0).then_some(u64::from(stride))
}

pub(super) fn projected_element_view_window(
    source: &NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
) -> Option<(u32, u32)> {
    let root_type = crate::instruction_selection::selection::reference_input::root_type(
        source,
        argument.place,
    )?;
    let geometry =
        crate::instruction_selection::structural_inputs::structural_reference_input::reference_formation_geometry_at(
            root_type,
            crate::instruction_selection::selection::arrival_parameter_input::parameter(
                source,
                argument.place,
            ),
            &argument.path,
            source.geometry(),
        )?;
    if !geometry.readable || !geometry.elements.is_empty() {
        return None;
    }
    let referent_field_path = matches!(
        argument.path.first(),
        Some(terminal_psi::StructuralPathSegment::Referent)
    ) && argument.path[1..]
        .iter()
        .all(|segment| matches!(segment, terminal_psi::StructuralPathSegment::Field(_)));
    if !(geometry.pointer_slots.is_empty()
        || (referent_field_path && geometry.pointer_slots.len() == 1))
    {
        return None;
    }
    let selected_id = terminal_semantics::runtime_structural_copy_type(
        source.geometry().iter(),
        root_type,
        &argument.path,
        None,
    )?;
    let selected_shape = source.geometry().shape(selected_id).ok()?;
    Some((geometry.byte_offset, selected_shape.byte_size))
}

pub(super) fn multi_field_vector_record_sources<'op>(
    source: &NativeFunction<'_>,
    row: impl Into<legalized_operations::native_geometry::NativeRow<'op>>,
    spec: VectorSsaSpec,
) -> Option<([PlaceId; MAX_VECTOR_CHUNKS], usize)> {
    let row = row.into();
    let LegalizedScalarInstructionKind::EstablishRecord { fields, shape, .. } = row.structural()?
    else {
        return None;
    };
    let chunk_count = spec.chunk_count();
    if shape.byte_size != spec.total_bytes
        || chunk_count <= 1
        || chunk_count > MAX_VECTOR_CHUNKS
        || fields.len() != chunk_count
    {
        return None;
    }
    let record_fields = crate::instruction_selection::selection::record_input::fields(
        source,
        row.structural(),
        row.result,
    )?;
    if record_fields.len() != chunk_count {
        return None;
    }
    let placeholder = PlaceId::new(1)?;
    let mut ordered_sources = [placeholder; MAX_VECTOR_CHUNKS];
    let mut covered_mask = 0u8;
    for (field_init, &(field_offset, field_shape, _)) in fields.iter().zip(record_fields.iter()) {
        if field_shape.byte_size != spec.chunk_bytes
            || !field_offset.is_multiple_of(spec.chunk_bytes)
        {
            return None;
        }
        let chunk_index = usize::try_from(field_offset / spec.chunk_bytes).ok()?;
        if chunk_index >= chunk_count || (covered_mask & (1u8 << chunk_index)) != 0 {
            return None;
        }
        let RecordFieldValue::Structural(field_argument) = &field_init.value else {
            return None;
        };
        if field_argument.access != StructuralAccess::Owned || !field_argument.path.is_empty() {
            return None;
        }
        ordered_sources[chunk_index] = field_argument.place;
        covered_mask |= 1u8 << chunk_index;
    }
    let expected_mask = (1u8 << chunk_count) - 1;
    (covered_mask == expected_mask).then_some((ordered_sources, chunk_count))
}

pub(crate) fn argument_projects_vector_chunk_bytes(
    source: &NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
    expected_chunk_bytes: u32,
) -> bool {
    if argument_projects_vector_whole_zero(source, argument, expected_chunk_bytes) {
        return true;
    }
    let Some((byte_offset, selected_bytes)) = projected_element_view_window(source, argument)
    else {
        return false;
    };
    selected_bytes == expected_chunk_bytes && byte_offset.is_multiple_of(expected_chunk_bytes)
}

fn argument_projects_vector_chunk(
    source: &NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
    spec: VectorSsaSpec,
    expected_chunk_bytes: u32,
) -> bool {
    if spec.total_bytes == expected_chunk_bytes
        && argument_projects_vector_whole_zero(source, argument, expected_chunk_bytes)
    {
        return true;
    }
    let Some((byte_offset, selected_bytes)) = projected_element_view_window(source, argument)
    else {
        return false;
    };
    selected_bytes == expected_chunk_bytes
        && byte_offset.is_multiple_of(spec.chunk_bytes)
        && byte_offset
            .checked_add(selected_bytes)
            .is_some_and(|chunk_end| chunk_end <= spec.total_bytes)
}

pub(crate) fn argument_projects_vector_whole_zero(
    source: &NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
    expected_bytes: u32,
) -> bool {
    if argument_projects_whole_zero(source, argument, expected_bytes) {
        return true;
    }
    if matches!(
        argument.path.as_slice(),
        [terminal_psi::StructuralPathSegment::Referent]
    ) && let Some(root) =
        crate::instruction_selection::selection::reference_input::root_type(source, argument.place)
        && let Ok(decl) = source.geometry().declaration(root)
        && let terminal_psi::StructuralTypeShape::Reference {
            referent,
            access: StructuralAccess::SharedBorrow,
            ..
        } = decl.shape
        && source
            .geometry()
            .shape(referent)
            .is_ok_and(|s| s.byte_size == expected_bytes)
    {
        return true;
    }
    false
}

pub(crate) fn argument_projects_whole_zero(
    source: &NativeFunction<'_>,
    argument: &terminal_psi::StructuralArgument,
    expected_bytes: u32,
) -> bool {
    let Some(root) =
        crate::instruction_selection::selection::reference_input::root_type(source, argument.place)
    else {
        return false;
    };
    let Some(geom) = crate::instruction_selection::structural_inputs::structural_reference_input::reference_formation_geometry_at(
        root,
        crate::instruction_selection::selection::arrival_parameter_input::parameter(source, argument.place),
        &argument.path,
        source.geometry(),
    ) else {
        return false;
    };
    if !geom.readable
        || geom.byte_offset != 0
        || !geom.pointer_slots.is_empty()
        || !geom.elements.is_empty()
    {
        return false;
    }
    let Some((_, selected)) = terminal_semantics::canonical_static_projection(
        source.geometry().iter(),
        root,
        &argument.path,
    ) else {
        return false;
    };
    source
        .geometry()
        .shape(selected.id)
        .is_ok_and(|s| s.byte_size == expected_bytes)
}

pub(super) fn terminator_structural_successors(
    terminator: &LegalizedScalarTerminator,
) -> Vec<&legalized_operations::LegalizedScalarSuccessor> {
    match terminator {
        LegalizedScalarTerminator::Jump { successor, .. } => vec![successor],
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => vec![when_true, when_false],
        LegalizedScalarTerminator::StructuralCase { .. }
        | LegalizedScalarTerminator::Return(_)
        | LegalizedScalarTerminator::ReturnCleanup { .. }
        | LegalizedScalarTerminator::InvokeNoNormal { .. }
        | LegalizedScalarTerminator::ExternalCompletion { .. }
        | LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit { .. } => Vec::new(),
    }
}

#[derive(Clone, Copy)]
pub(super) struct VectorPlaceTarget<'a> {
    pub(super) source: &'a NativeFunction<'a>,
    pub(super) target_env: NativeTarget,
    pub(super) place: PlaceId,
    pub(super) spec: VectorSsaSpec,
    pub(super) constraints: &'a SelectedConstraintKeys,
}

pub(super) fn terminator_admits_vector_place(
    target: VectorPlaceTarget<'_>,
    terminator: &LegalizedScalarTerminator,
    block_features: X86FeatureSet,
    lookup: impl Fn(PlaceId) -> Option<(VectorSsaSpec, CandidateKind)>,
) -> Result<(), VectorMemoryReason> {
    let VectorPlaceTarget {
        source,
        target_env,
        place,
        spec,
        constraints,
    } = target;
    let admitted = match terminator {
        LegalizedScalarTerminator::Jump { successor, .. } => {
            if !successor.cleanup_calls.is_empty() {
                return Err(VectorMemoryReason::UnsupportedTerminatorConsumer);
            }
            successor_admits_vector_place(source, successor, place, spec, &lookup)
        }
        LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            if !when_true.cleanup_calls.is_empty() || !when_false.cleanup_calls.is_empty() {
                return Err(VectorMemoryReason::UnsupportedTerminatorConsumer);
            }
            successor_admits_vector_place(source, when_true, place, spec, &lookup)
                && successor_admits_vector_place(source, when_false, place, spec, &lookup)
        }
        LegalizedScalarTerminator::Return(ret) => {
            let legalized_operations::LegalizedScalarReturnValue::Structural {
                source: ref return_source,
                ..
            } = ret.value
            else {
                return Err(VectorMemoryReason::UnsupportedTerminatorConsumer);
            };
            if return_source.place() != place {
                return Err(VectorMemoryReason::UnsupportedTerminatorConsumer);
            }
            let Some(placement) = source.call_plan.result.as_ref() else {
                return Err(VectorMemoryReason::UnsupportedTerminatorConsumer);
            };
            if placement.shape.byte_size != spec.total_bytes {
                return Err(VectorMemoryReason::UnsupportedTerminatorConsumer);
            }
            if crate::instruction_selection::selection::aggregate_result_input::indirect_result(
                placement,
            )
            .is_some()
            {
                return Ok(());
            }
            if placement.shape.class == calling_conventions::ValueClass::Vector128 {
                let ok = spec.chunk_bytes == 16
                    && !placement.locations.is_empty()
                    && placement.locations.iter().all(|location| {
                        matches!(
                            location,
                            calling_conventions::ValueLocation::Register {
                                value_byte_offset,
                                byte_size: 16,
                                ..
                            } if value_byte_offset % 16 == 0
                                && value_byte_offset.checked_add(16).is_some_and(|end| end <= spec.total_bytes)
                        )
                    });
                return if ok {
                    Ok(())
                } else {
                    Err(VectorMemoryReason::UnsupportedTerminatorConsumer)
                };
            }
            let supports_gpr_extract = constraints.packed_to_gpr64.is_some()
                && constraints.packed_high_to_gpr64.is_some()
                && (target_env.architecture != Architecture::X86_64
                    || block_features.contains(X86TargetFeature::Avx));
            supports_gpr_extract
                && spec.chunk_bytes == 16
                && !placement.locations.is_empty()
                && placement.locations.iter().all(|location| {
                    matches!(
                        location,
                        calling_conventions::ValueLocation::Register {
                            value_byte_offset,
                            byte_size: 8,
                            ..
                        } if value_byte_offset % 8 == 0
                            && value_byte_offset.checked_add(8).is_some_and(|end| end <= spec.total_bytes)
                    )
                })
        }
        LegalizedScalarTerminator::ReturnCleanup { .. }
        | LegalizedScalarTerminator::StructuralCase { .. }
        | LegalizedScalarTerminator::InvokeNoNormal { .. }
        | LegalizedScalarTerminator::ExternalCompletion { .. }
        | LegalizedScalarTerminator::EliminateEmpty { .. }
        | LegalizedScalarTerminator::Crash { .. }
        | LegalizedScalarTerminator::PrivilegeExit { .. } => false,
    };
    if admitted {
        Ok(())
    } else {
        Err(VectorMemoryReason::UnsupportedTerminatorConsumer)
    }
}

pub(super) fn successor_admits_vector_place(
    source: &NativeFunction<'_>,
    successor: &legalized_operations::LegalizedScalarSuccessor,
    place: PlaceId,
    spec: VectorSsaSpec,
    lookup: &impl Fn(PlaceId) -> Option<(VectorSsaSpec, CandidateKind)>,
) -> bool {
    for binding in &successor.structural_bindings {
        if binding.semantic.argument.place != place {
            continue;
        }
        if !binding.indices.is_empty()
            || !argument_projects_whole_zero(source, &binding.semantic.argument, spec.total_bytes)
        {
            return false;
        }
        let Some((param_spec, CandidateKind::BlockParameter { .. })) =
            lookup(binding.semantic.parameter)
        else {
            return false;
        };
        if param_spec != spec {
            return false;
        }
    }
    true
}

#[derive(Clone, Copy)]
pub(super) struct BlockVectorFeatures {
    pub(super) chunk: X86FeatureSet,
    pub(super) proved: X86FeatureSet,
}

pub(super) fn instruction_admits_vector_place<'op>(
    target: VectorPlaceTarget<'_>,
    instruction: impl Into<legalized_operations::native_geometry::NativeRow<'op>>,
    block_features: BlockVectorFeatures,
    place_aliasing: &PlaceAliasingFacts,
    has_view_length: &impl Fn(PlaceId) -> bool,
    lookup: impl Fn(PlaceId) -> Option<(VectorSsaSpec, CandidateKind)>,
) -> Result<(), VectorMemoryReason> {
    let instruction = instruction.into();
    let VectorPlaceTarget {
        source,
        target_env,
        place,
        spec,
        constraints,
    } = target;
    let check = |condition: bool, reason: VectorMemoryReason| {
        if condition { Ok(()) } else { Err(reason) }
    };
    if let Some(call) = instruction.call_ref() {
        if spec.total_bytes != 16 || spec.chunk_bytes != 16 {
            return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
        }
        if call
            .structural_result
            .as_ref()
            .is_some_and(|result| result.place == place)
        {
            return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
        }
        if call.descriptor_origins.iter().any(|origin| match origin {
            target_vocabulary::LegalizedDescriptorOrigin::Argument {
                source: origin_argument,
                ..
            } => origin_argument.place == place,
            target_vocabulary::LegalizedDescriptorOrigin::Literal {
                place: origin_place,
                ..
            } => *origin_place == place,
            target_vocabulary::LegalizedDescriptorOrigin::Empty
            | target_vocabulary::LegalizedDescriptorOrigin::Opaque => false,
        }) {
            return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
        }
        let mut matched_argument = false;
        for (argument_index, argument) in call.arguments.iter().enumerate() {
            let target_vocabulary::LegalizedScalarArgument::Structural {
                semantic,
                target,
                indices,
            } = argument
            else {
                continue;
            };
            if semantic.place != place && target.place != place {
                continue;
            }
            matched_argument = true;
            if semantic.place != place
                || target.place != place
                || semantic.access != StructuralAccess::Owned
                || target.access != StructuralAccess::Owned
                || !semantic.path.is_empty()
                || !target.path.is_empty()
                || !indices.is_empty()
                || target.source_byte_offset != 0
                || target.shape.byte_size != 16
                || target.destination.shape.byte_size != 16
                || target.destination.shape.class != calling_conventions::ValueClass::Vector128
                || target.shape.alignment != target.destination.shape.alignment
                || !matches!(
                    target.source,
                    target_vocabulary::TargetStructuralArgumentSource::StructuralHome { .. }
                        | target_vocabulary::TargetStructuralArgumentSource::BlockParameter { .. }
                        | target_vocabulary::TargetStructuralArgumentSource::Placement(_)
                )
                || !matches!(
                    target.destination.locations.as_slice(),
                    [calling_conventions::ValueLocation::Register {
                        value_byte_offset: 0,
                        byte_size: 16,
                        ..
                    }]
                )
                || call
                    .access_bindings
                    .iter()
                    .any(|binding| usize::try_from(binding.argument_index) == Ok(argument_index))
            {
                return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
            }
        }
        return check(
            matched_argument,
            VectorMemoryReason::UnsupportedConsumerInstruction,
        );
    }
    let kind = instruction
        .structural()
        .ok_or(VectorMemoryReason::UnsupportedConsumerInstruction)?;
    match kind {
        LegalizedScalarInstructionKind::ReleaseReference { .. }
        | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. } => Ok(()),

        LegalizedScalarInstructionKind::ElementViewLength {
            source: src,
            length_byte_offset,
            ..
        }
        | LegalizedScalarInstructionKind::ByteSequenceLength {
            source: src,
            length_byte_offset,
            ..
        } => check(
            *length_byte_offset == 8
                && src.path.is_empty()
                && src.place == place
                && has_view_length(place),
            VectorMemoryReason::UnsupportedConsumerInstruction,
        ),

        LegalizedScalarInstructionKind::EstablishReference { result, .. }
        | LegalizedScalarInstructionKind::EstablishElementView { result, .. }
        | LegalizedScalarInstructionKind::ElementViewSubslice { result, .. }
        | LegalizedScalarInstructionKind::ByteSequenceSubslice { result, .. }
        | LegalizedScalarInstructionKind::ElementViewFixedArray { result, .. } => {
            if let Some((
                res_spec,
                CandidateKind::SharedRefAlias {
                    source_place,
                    byte_offset,
                    ..
                },
            )) = lookup(result.place)
            {
                check(
                    source_place == place && vector_slice_compatible(spec, res_spec, byte_offset),
                    VectorMemoryReason::IncompatibleSourceSpec,
                )
            } else {
                Err(VectorMemoryReason::UnsupportedConsumerInstruction)
            }
        }

        LegalizedScalarInstructionKind::EstablishRecord {
            result,
            fields,
            shape,
            ..
        } => {
            if result.place == place {
                return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
            }
            if let Some((res_spec, res_kind)) = lookup(result.place) {
                if fields.len() == 1 && shape.byte_size == spec.total_bytes {
                    let Some(record_fields) =
                        crate::instruction_selection::selection::record_input::fields(
                            source,
                            instruction.structural(),
                            instruction.result,
                        )
                    else {
                        return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
                    };
                    let [(offset, field_shape, _)] = record_fields.as_slice() else {
                        return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
                    };
                    if *offset != 0 || field_shape.byte_size != spec.total_bytes {
                        return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
                    }
                    return check(
                        res_spec == spec
                            && matches!(
                                &fields[0].value,
                                RecordFieldValue::Structural(arg)
                                    if arg.place == place
                                        && arg.access == StructuralAccess::Owned
                                        && arg.path.is_empty()
                            ),
                        VectorMemoryReason::UnsupportedConsumerInstruction,
                    );
                }
                if let CandidateKind::MultiFieldVectorRecord {
                    field_count,
                    field_sources,
                    ..
                } = res_kind
                {
                    let count = usize::from(field_count);
                    return check(
                        spec.total_bytes == res_spec.chunk_bytes
                            && spec.chunk_bytes == res_spec.chunk_bytes
                            && shape.byte_size == res_spec.total_bytes
                            && fields.len() == count
                            && field_sources[..count].contains(&place)
                            && fields.iter().all(|field_init| {
                                matches!(
                                    &field_init.value,
                                    RecordFieldValue::Structural(field_argument)
                                        if field_argument.access == StructuralAccess::Owned
                                            && field_argument.path.is_empty()
                                )
                            }),
                        VectorMemoryReason::IncompatibleSourceSpec,
                    );
                }
                return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
            }
            // Memory-backed record (`result.place` is not promoted to vector SSA):
            // `record::establish` stores each owned, unprojected vector field directly
            // via `leaf_copy::copy_operand` -> `emit_store_from_packed_vectors`.
            let Some(record_fields) = crate::instruction_selection::selection::record_input::fields(
                source,
                instruction.structural(),
                instruction.result,
            ) else {
                return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
            };
            if record_fields.len() != fields.len() {
                return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
            }
            let mut saw_place = false;
            for (field_init, &(_, field_shape, _)) in fields.iter().zip(record_fields.iter()) {
                if let RecordFieldValue::Structural(arg) = &field_init.value
                    && arg.place == place
                {
                    if arg.access != StructuralAccess::Owned
                        || !arg.path.is_empty()
                        || field_shape.byte_size != spec.total_bytes
                    {
                        return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
                    }
                    saw_place = true;
                }
            }
            check(
                saw_place,
                VectorMemoryReason::UnsupportedConsumerInstruction,
            )
        }

        LegalizedScalarInstructionKind::StructuralLeafCopy {
            result,
            source: source_place,
            byte_offset,
            shape,
            indices,
            path,
            ..
        } => {
            if result.place == place || *source_place != place || !indices.is_empty() {
                return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
            }
            if let Some((result_spec, result_kind)) = lookup(result.place) {
                return check(
                    vector_slice_compatible(spec, result_spec, *byte_offset)
                        && (shape.byte_size == result_spec.total_bytes
                            || (*byte_offset == 0
                                && matches!(
                                    result_kind,
                                    CandidateKind::SharedRefAlias {
                                        source_place: alias_source,
                                        byte_offset: 0,
                                        ..
                                    } if alias_source == place && result_spec == spec
                                )))
                        && ordinary_vector_leaf_copy_path(path),
                    VectorMemoryReason::UnsupportedConsumerInstruction,
                );
            }
            // Memory-backed copy result (`result.place` is not promoted to vector SSA):
            // `leaf_copy::copy` allocates a local slot and stores the source vector chunks
            // directly via `emit_store_from_packed_vectors`.
            check(
                memory_backed_leaf_copy_admits_vector_source(
                    source,
                    place,
                    spec,
                    constraints,
                    result,
                    *byte_offset,
                    shape.byte_size,
                    path,
                ),
                VectorMemoryReason::UnsupportedConsumerInstruction,
            )
        }

        LegalizedScalarInstructionKind::StoreStructuralField {
            streaming,
            destination,
            value,
            shape,
            indices,
            ..
        } => {
            if *streaming || *value != place || destination.place() == place {
                return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
            }
            if shape.byte_size != spec.total_bytes {
                return Err(VectorMemoryReason::UnsupportedConsumerInstruction);
            }
            if place_aliasing.is_deferred_store(instruction.operation, destination.place(), place) {
                return check(
                    indices.is_empty()
                        && lookup(destination.place())
                            .is_some_and(|(dst_spec, _)| dst_spec == spec),
                    VectorMemoryReason::IncompatibleSourceSpec,
                );
            }
            // Non-deferred store into a memory-backed place / slice (`store_slice` / `store`):
            // allowed as long as `destination` is NOT itself a promoted vector SSA place.
            check(
                lookup(destination.place()).is_none(),
                VectorMemoryReason::UnsupportedConsumerInstruction,
            )
        }

        LegalizedScalarInstructionKind::PackedIntegerUnary {
            result,
            source: input,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatUnary {
            result,
            source: input,
            ..
        } => check(
            result.place != place
                && packed_op_admits_vector_input(
                    source,
                    target_env,
                    instruction,
                    input,
                    place,
                    spec,
                    block_features,
                    constraints,
                ),
            VectorMemoryReason::UnsupportedPackedOperation,
        ),

        LegalizedScalarInstructionKind::PackedIntegerBinary {
            result,
            left,
            right,
            ..
        }
        | LegalizedScalarInstructionKind::PackedFloatBinary {
            result,
            left,
            right,
            ..
        } => check(
            result.place != place
                && (left.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        instruction,
                        left,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
                && (right.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        instruction,
                        right,
                        place,
                        spec,
                        block_features,
                        constraints,
                    )),
            VectorMemoryReason::UnsupportedPackedOperation,
        ),

        LegalizedScalarInstructionKind::PackedIntegerTernary {
            result, a, b, c, ..
        }
        | LegalizedScalarInstructionKind::PackedFloatTernary {
            result, a, b, c, ..
        } => check(
            result.place != place
                && (a.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        instruction,
                        a,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
                && (b.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        instruction,
                        b,
                        place,
                        spec,
                        block_features,
                        constraints,
                    ))
                && (c.place != place
                    || packed_op_admits_vector_input(
                        source,
                        target_env,
                        instruction,
                        c,
                        place,
                        spec,
                        block_features,
                        constraints,
                    )),
            VectorMemoryReason::UnsupportedPackedOperation,
        ),

        LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
        | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. } => {
            let Some((read_place, byte_offset, pointer_slots)) =
                crate::instruction_selection::selection::primitive_local_input::read_geometry(
                    source,
                    instruction,
                )
            else {
                return Err(VectorMemoryReason::UnsupportedScalarLaneRead);
            };
            let indices_empty =
                if let LegalizedScalarInstructionKind::PrimitiveScalarRead { indices, .. } = kind {
                    indices.is_empty()
                } else {
                    true
                };
            let Some(def) = instruction.result else {
                return Err(VectorMemoryReason::UnsupportedScalarLaneRead);
            };
            let Some(shape) =
                calling_conventions::terminal_layout::register_storage_shape(def.scalar_type)
            else {
                return Err(VectorMemoryReason::UnsupportedScalarLaneRead);
            };
            let Some(codec) =
                crate::instruction_selection::selection::primitive_local_input::read_storage_codec(
                    source,
                    instruction,
                )
            else {
                return Err(VectorMemoryReason::UnsupportedScalarLaneRead);
            };
            let Some(canonical) =
                runtime_abi::ScalarStorageCodec::from_scalar(def.scalar_type.as_checking())
            else {
                return Err(VectorMemoryReason::UnsupportedScalarLaneRead);
            };
            if codec != canonical || matches!(codec.byte_size(), 3 | 5 | 6 | 7) {
                return Err(VectorMemoryReason::UnsupportedScalarLaneRead);
            }
            let chunk_index = byte_offset / spec.chunk_bytes;
            let offset_in_chunk = byte_offset % spec.chunk_bytes;
            let has_store = match spec.chunk_bytes {
                16 => constraints.packed_store_128.is_some(),
                32 => constraints.packed_store_256.is_some(),
                64 => constraints.packed_store_512.is_some(),
                _ => false,
            };
            check(
                read_place == place
                    && pointer_slots.is_empty()
                    && indices_empty
                    && has_store
                    && usize::try_from(chunk_index).is_ok_and(|idx| idx < spec.chunk_count())
                    && offset_in_chunk
                        .checked_add(shape.byte_size)
                        .is_some_and(|end| end <= spec.chunk_bytes)
                    && crate::instruction_selection::selection::scalar_call_abi::load_transfer(
                        constraints,
                        shape.byte_size,
                        offset_in_chunk,
                    )
                    .and_then(|(_, key)| key)
                    .is_some(),
                VectorMemoryReason::UnsupportedScalarLaneRead,
            )
        }

        // Exhaustive fail-closed classification for every remaining instruction kind.
        LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
        | LegalizedScalarInstructionKind::StaticInterrupt { .. }
        | LegalizedScalarInstructionKind::AccessLifecycle { .. }
        | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
        | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
        | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
        | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
        | LegalizedScalarInstructionKind::CoreResidentStore { .. }
        | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
        | LegalizedScalarInstructionKind::CoreResidentProject { .. }
        | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
        | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
        | LegalizedScalarInstructionKind::MachineAddress { .. }
        | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
        | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
        | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
        | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
        | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
        | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
        | LegalizedScalarInstructionKind::FxState { .. }
        | LegalizedScalarInstructionKind::RegisterAccess { .. }
        | LegalizedScalarInstructionKind::PortWrite { .. }
        | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
        | LegalizedScalarInstructionKind::AtomicFence { .. }
        | LegalizedScalarInstructionKind::SelectMachine { .. }
        | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
        | LegalizedScalarInstructionKind::AtomicAccess { .. }
        | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
        | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
        | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
        | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
        | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
        | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
        | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
        | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
        | LegalizedScalarInstructionKind::EstablishCase { .. }
        | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
        | LegalizedScalarInstructionKind::BorrowAt { .. }
        | LegalizedScalarInstructionKind::UpgradeMutability { .. }
        | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
        | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
        | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
        | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
        | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
        | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
        | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
        | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
        | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
        | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
        | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
        | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
        | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
        | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
        | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
        | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
        | LegalizedScalarInstructionKind::ElementViewWrite { .. }
        | LegalizedScalarInstructionKind::ElementViewRead { .. }
        | LegalizedScalarInstructionKind::Constant(_)
        | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
        | LegalizedScalarInstructionKind::BooleanNot { .. }
        | LegalizedScalarInstructionKind::IntegerWiden { .. }
        | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
        | LegalizedScalarInstructionKind::ScalarSelect { .. }
        | LegalizedScalarInstructionKind::ScalarClassify { .. }
        | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
        | LegalizedScalarInstructionKind::IntegerExactCast { .. }
        | LegalizedScalarInstructionKind::BoundarySettlement(_)
        | LegalizedScalarInstructionKind::Call(_)
        | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
        | LegalizedScalarInstructionKind::SaturatingBinary { .. }
        | LegalizedScalarInstructionKind::TrappingBinary { .. }
        | LegalizedScalarInstructionKind::TrappingConvert { .. }
        | LegalizedScalarInstructionKind::WrappingRemainder { .. }
        | LegalizedScalarInstructionKind::WrappingDivide { .. }
        | LegalizedScalarInstructionKind::WrappingAdd { .. }
        | LegalizedScalarInstructionKind::WrappingSubtract { .. }
        | LegalizedScalarInstructionKind::WrappingMultiply { .. }
        | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
        | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
        | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
        | LegalizedScalarInstructionKind::ExactShiftRight { .. }
        | LegalizedScalarInstructionKind::ExactBinary { .. }
        | LegalizedScalarInstructionKind::BitwiseAnd { .. }
        | LegalizedScalarInstructionKind::BitwiseOr { .. }
        | LegalizedScalarInstructionKind::BitwiseXor { .. }
        | LegalizedScalarInstructionKind::BitwiseNot { .. }
        | LegalizedScalarInstructionKind::BitOp { .. }
        | LegalizedScalarInstructionKind::Compare { .. } => {
            Err(VectorMemoryReason::UnsupportedConsumerInstruction)
        }
    }
}

pub(super) fn packed_op_admits_vector_input<'op>(
    source: &NativeFunction<'_>,
    target_env: NativeTarget,
    instruction: impl Into<legalized_operations::native_geometry::NativeRow<'op>>,
    argument: &terminal_psi::StructuralArgument,
    place: PlaceId,
    spec: VectorSsaSpec,
    block_features: BlockVectorFeatures,
    constraints: &SelectedConstraintKeys,
) -> bool {
    let instruction = instruction.into();
    let Some(kind) = instruction.structural() else {
        return false;
    };
    if argument.place != place || argument.access != StructuralAccess::SharedBorrow {
        return false;
    }
    if is_int256_op(kind) {
        if !argument_projects_vector_whole_zero(source, argument, spec.total_bytes) {
            return false;
        }
        // 64B ZMM ops expect 64B chunks; AVX2 ops expect 32B chunks except
        // 16B-input widen/concat/f16 ops (16B chunks), MovemaskU8x32 (32B when
        // `packed_movemask_u8x32_reg` is present, else 16B), and memory-only ops.
        let uses_zmm = packed_op_uses_zmm(kind, block_features.chunk);
        if uses_zmm {
            return spec.chunk_bytes == 64;
        }
        if constraints.packed_load_256.is_some() {
            return avx2_packed_input_chunk_bytes(
                kind,
                constraints.packed_movemask_u8x32_reg.is_some(),
            ) == Some(spec.chunk_bytes);
        }
        let has_widen_high_u8x16 = constraints
            .for_semantic(MachineSemanticKind::PackedWidenHighU8x16ToI16x8Reg)
            .is_some();
        if matches!(
            *kind,
            LegalizedScalarInstructionKind::PackedIntegerUnary {
                operation: semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x8ToI32x8,
                ..
            } | LegalizedScalarInstructionKind::PackedIntegerBinary {
                operation: semantic_vocabulary::PackedIntegerBinaryOperation::PermuteVarI32x8
                    | semantic_vocabulary::PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16,
                ..
            }
        ) || (!has_widen_high_u8x16
            && matches!(
                *kind,
                LegalizedScalarInstructionKind::PackedIntegerUnary {
                    operation: semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x16ToI16x16
                        | semantic_vocabulary::PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16
                        | semantic_vocabulary::PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16,
                    ..
                }
            ))
            || (matches!(
                *kind,
                LegalizedScalarInstructionKind::PackedFloatUnary {
                    operation: semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x8ToF32x8,
                    ..
                }
            ) && constraints
                .for_semantic(MachineSemanticKind::PackedConvertF16x8ToF32x8Reg)
                .is_none())
        {
            return false;
        }
        return spec.chunk_bytes == 16;
    }
    if is_f32x8_op(kind) {
        if !argument_projects_vector_whole_zero(source, argument, spec.total_bytes) {
            return false;
        }
        let uses_zmm = packed_op_uses_zmm(kind, block_features.chunk);
        if uses_zmm {
            return spec.chunk_bytes == 64;
        }
        if constraints.packed_load_256.is_some() {
            return avx2_packed_input_chunk_bytes(
                kind,
                constraints.packed_movemask_u8x32_reg.is_some(),
            ) == Some(spec.chunk_bytes);
        }
        return spec.chunk_bytes == 16
            && !matches!(
                *kind,
                LegalizedScalarInstructionKind::PackedFloatUnary {
                    operation: semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8
                        | semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x8,
                    ..
                }
            );
    }
    // 128-bit packed op in `packed_integer.rs`: admit either a whole 16-byte
    // vector or a chunk-aligned 16-byte field projection inside a multi-chunk
    // (32/48/64-byte) 16-byte-chunked vector record.
    spec.chunk_bytes == 16
        && argument_projects_vector_chunk(source, argument, spec, 16)
        && super::super::scalars::packed_primitive_map::packed_consumer_admits_vector(
            source,
            instruction,
            place,
            16,
            constraints,
            target_env,
            block_features.proved,
        )
}

/// Returns the chunk index when `inst` is a scalar lane read of `place` that
/// lowers through per-read `BoundaryStaging` stack spilling in
/// `primitive_locals::read` rather than a direct register-to-GPR extract.
pub(super) fn staged_scalar_lane_read_chunk<'op>(
    source: &NativeFunction<'_>,
    target_env: NativeTarget,
    instruction: impl Into<legalized_operations::native_geometry::NativeRow<'op>>,
    place: PlaceId,
    spec: VectorSsaSpec,
    constraints: &SelectedConstraintKeys,
) -> Option<usize> {
    let instruction = instruction.into();
    let kind = instruction.structural()?;
    if !matches!(
        kind,
        LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
            | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
    ) {
        return None;
    }
    let (read_place, byte_offset, pointer_slots) =
        crate::instruction_selection::selection::primitive_local_input::read_geometry(
            source,
            instruction,
        )?;
    if read_place != place || !pointer_slots.is_empty() {
        return None;
    }
    let def = instruction.result?;
    let shape = calling_conventions::terminal_layout::register_storage_shape(def.scalar_type)?;
    let chunk_index = usize::try_from(byte_offset / spec.chunk_bytes).ok()?;
    let offset_in_chunk = byte_offset % spec.chunk_bytes;
    let direct_gpr64 = spec.chunk_bytes == 16
        && shape.byte_size == 8
        && matches!(
            def.scalar_type.as_checking(),
            semantic_vocabulary::ScalarType::Integer(_)
        )
        && match offset_in_chunk {
            0 => constraints.packed_to_gpr64.is_some(),
            8 => constraints.packed_high_to_gpr64.is_some(),
            _ => false,
        };
    let direct_aarch64_lane = spec.chunk_bytes == 16
        && target_env.architecture == Architecture::Aarch64
        && constraints.packed_to_gpr64.is_some()
        && matches!(shape.byte_size, 1 | 2 | 4 | 8)
        && offset_in_chunk.is_multiple_of(shape.byte_size)
        && offset_in_chunk
            .checked_add(shape.byte_size)
            .is_some_and(|end| end <= 16)
        && !matches!(
            def.scalar_type,
            semantic_vocabulary::ClosedScalarType::Callable(_)
        );
    (!direct_gpr64 && !direct_aarch64_lane).then_some(chunk_index)
}
