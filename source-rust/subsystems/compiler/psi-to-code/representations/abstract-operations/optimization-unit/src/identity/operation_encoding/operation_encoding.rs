// We encode every `AbstractOperation` variant and all of its operands into
// `CanonicalBytes` in declaration order. `encode_operation` expands
// `abstract_operations::visit_abstract_operation_fields!`, emitting the
// variant's `u8` tag followed by `OperationField::encode` for each field.
// Atomic events and residency edges are delegated to `atomic`.

// We drive encoding through the generated field-visitor macro and a closed
// `OperationField` trait instead of hashing derived graph metadata: bare
// abstract plans can supply every operand independently, so forcing every
// operand type through `OperationField` guarantees at compile time that adding
// a field to `AbstractOperation` cannot silently drop it from unit identity.

use super::CanonicalBytes;
use super::carrier_encoding::*;
use super::proposition_encoding::{encode_canonical_path, encode_float_format};
use super::structural_encoding::*;
use abstract_operations::{
    AbstractOperation, IntegerArithmetic, IntegerArithmeticOperator, IntegerOverflowPolicy,
    IntegerShiftDirection, IntegerShiftPolicy,
};
use semantic_vocabulary::{IntegerType, ScalarType};

// Bare plans can supply every operand independently. Match every field so that adding
// an operand to a variant requires choosing its canonical encoding.
trait OperationField {
    fn encode(&self, bytes: &mut CanonicalBytes);
}

impl<T: OperationField> OperationField for Vec<T> {
    fn encode(&self, bytes: &mut CanonicalBytes) {
        bytes.slice(self, |bytes, field| field.encode(bytes));
    }
}
impl<T: OperationField> OperationField for terminal_psi::ThinList<T> {
    fn encode(&self, bytes: &mut CanonicalBytes) {
        bytes.slice(self, |bytes, field| field.encode(bytes));
    }
}
impl<T: OperationField> OperationField for std::sync::Arc<[T]> {
    fn encode(&self, bytes: &mut CanonicalBytes) {
        bytes.slice(self, |bytes, field| field.encode(bytes));
    }
}
impl<T: OperationField> OperationField for Option<T> {
    fn encode(&self, bytes: &mut CanonicalBytes) {
        encode_optional(bytes, self.as_ref(), |bytes, field| field.encode(bytes));
    }
}

macro_rules! field {
    ($ty:ty, |$bytes:ident, $value:ident| $body:expr) => {
        impl OperationField for $ty {
            fn encode(&self, $bytes: &mut CanonicalBytes) {
                let $value = self;
                $body
            }
        }
    };
}

macro_rules! ids {
    ($($ty:ident),+) => { $(field!(semantic_vocabulary::$ty, |bytes, value| bytes.id(*value));)+ };
}
field!(abstract_operations::OpenedPackageCall, |bytes, value| {
    let abstract_operations::OpenedPackageCall {
        admitted_contracts,
        stored_arguments,
    } = value;
    admitted_contracts.encode(bytes);
    stored_arguments.encode(bytes);
});
ids!(
    CallableContractId,
    OperationId,
    SuspensionCrossingId,
    ValueId,
    MachineId,
    StructuralTypeId,
    StructuralDomainId,
    StructuralCaseId,
    StructuralFieldId,
    ClaimId,
    PlaceId,
    ServiceId,
    ObligationId,
    BoundaryMachineId,
    MachineDescriptorId,
    EdgeId,
    BlockId
);
field!(u8, |bytes, value| bytes.u8(*value));
field!(u16, |bytes, value| bytes.u16(*value));
field!(u32, |bytes, value| bytes.u32(*value));
field!(u64, |bytes, value| bytes.u64(*value));
field!(
    abstract_operations::InstantiatedFieldTypes,
    |bytes, fields| {
        bytes.len(fields.fields().len());
        for (id, field_type) in fields.fields() {
            bytes.id(*id);
            encode_scalar_restriction(bytes, field_type);
        }
    }
);
field!(
    (usize, semantic_vocabulary::StructuralTypeId),
    |bytes, referent| {
        bytes.len(referent.0);
        bytes.id(referent.1);
    }
);
field!(bool, |bytes, value| bytes.boolean(*value));
field!(abstract_operations::AbstractResult, |bytes, value| {
    encode_abstract_result(bytes, *value)
});
field!(IntegerType, |bytes, value| encode_integer_type(
    bytes, *value
));
field!(ScalarType, |bytes, value| encode_scalar_type(bytes, *value));
field!(semantic_vocabulary::IntegerValue, |bytes, value| {
    encode_integer_value(bytes, *value)
});
field!(terminal_psi::CrashCause, |bytes, value| encode_crash_cause(
    bytes, *value
));
field!(terminal_psi::StructuralPlaceDeclaration, |bytes, value| {
    encode_place_declaration(bytes, *value)
});
field!(semantic_vocabulary::IeeeFloatFormat, |bytes, value| {
    encode_float_format(bytes, *value)
});
field!(abstract_operations::ValueBinding, |bytes, value| {
    encode_binding(bytes, value)
});
field!(terminal_psi::StructuralOperationResult, |bytes, value| {
    encode_structural_operation_result(bytes, value)
});
field!(terminal_psi::StructuralTypeDeclaration, |bytes, value| {
    encode_structural_type(bytes, value)
});
field!(terminal_psi::StructuralArgument, |bytes, value| {
    encode_structural_argument(bytes, value)
});
field!(
    abstract_operations::AbstractStructuralBinding,
    |bytes, value| encode_structural_binding(bytes, value)
);
field!(terminal_psi::StructuralPathSegment, |bytes, value| {
    encode_structural_path_segment(bytes, value)
});
field!(terminal_psi::TerminalAffineCleanupAction, |bytes, value| {
    encode_cleanup(bytes, value)
});
field!(
    abstract_operations::CompletionClaimSource,
    |bytes, value| encode_completion_claim_source(bytes, value)
);
field!(terminal_psi::CrashPredicateTerm, |bytes, value| {
    encode_crash_predicate(bytes, value)
});
field!(terminal_psi::CrashRouteBucket, |bytes, value| {
    encode_crash_route_bucket(bytes, value)
});
field!(terminal_psi::ClaimTransfer, |bytes, value| {
    encode_claim_transfer(bytes, value)
});
field!(
    terminal_psi::ContentTransformationDerivation,
    |bytes, value| encode_content_transformation(bytes, value)
);
field!(
    terminal_psi::control_flow::ByteSequenceOperand,
    |bytes, value| encode_byte_sequence_operand(bytes, value)
);
field!(
    abstract_operations::StructuralScalarStoreDestination,
    |bytes, value| encode_window_root(bytes, value)
);
field!(terminal_psi::RecordFieldInitializer, |bytes, value| {
    encode_record_initializer(bytes, value)
});
field!(abstract_operations::AbstractSuccessor, |bytes, value| {
    encode_successor(bytes, value)
});
field!(
    Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
    |bytes, value| encode_canonical_path(bytes, value)
);
field!(terminal_psi::SegmentRegister, |bytes, value| bytes
    .u8(value.code()));
field!(terminal_psi::SegmentReload, |bytes, value| bytes
    .u8(value.code()));
field!(terminal_psi::ByteSequencePredicate, |bytes, value| bytes
    .u8(value.mask_bit()));
field!(abstract_operations::AbstractCallTarget, |bytes, value| {
    value.visit_canonical_bytes(|part| bytes.bytes(part))
});
field!(
    semantic_vocabulary::PackedIntegerUnaryOperation,
    |bytes, value| {
        match value {
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { count } => {
            bytes.u8(0);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x8ToI16x8 => bytes.u8(1),
        semantic_vocabulary::PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating =>
            bytes.u8(2),
        semantic_vocabulary::PackedIntegerUnaryOperation::LoadI16x4ZeroExtend => bytes.u8(3),
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x4ToI16x8 => bytes.u8(4),
        semantic_vocabulary::PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating =>
            bytes.u8(5),
        semantic_vocabulary::PackedIntegerUnaryOperation::AbsI16x8 => bytes.u8(6),
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count } => {
            bytes.u8(7);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenI16x4ToI32x4 => bytes.u8(8),
        semantic_vocabulary::PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating => {
            bytes.u8(9)
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::Deinterleave3U8x16 => bytes.u8(10),
        semantic_vocabulary::PackedIntegerUnaryOperation::Interleave3U8x16 => bytes.u8(11),
        semantic_vocabulary::PackedIntegerUnaryOperation::Deinterleave4U8x16 => bytes.u8(12),
        semantic_vocabulary::PackedIntegerUnaryOperation::Interleave4U8x16 => bytes.u8(13),
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8 => bytes.u8(14),
        semantic_vocabulary::PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 {
            count,
        } => {
            bytes.u8(15);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4 => bytes.u8(16),
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4 => bytes.u8(17),
        semantic_vocabulary::PackedIntegerUnaryOperation::Interleave4U8x8 => bytes.u8(18),
        semantic_vocabulary::PackedIntegerUnaryOperation::MovemaskU8x16 => bytes.u8(19),
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftLeftU32x4 { count } => {
            bytes.u8(20);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count } => {
            bytes.u8(21);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::LoadLeU32x4 => bytes.u8(22),
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftLeftI16x8 { count } => {
            bytes.u8(23);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 { count } => {
            bytes.u8(24);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftLeftU64x2 { count } => {
            bytes.u8(25);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 { count } => {
            bytes.u8(26);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::AbsI8x16 => bytes.u8(27),
        semantic_vocabulary::PackedIntegerUnaryOperation::AbsI32x4 => bytes.u8(28),
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 { count } => {
            bytes.u8(29);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightBytesU8x16 { count } => {
            bytes.u8(30);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ShuffleU32x4 { control } => {
            bytes.u8(31);
            bytes.u8(*control);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftLeftI32x4 { count } => {
            bytes.u8(32);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 { count } => {
            bytes.u8(33);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::MovemaskU32x4 => bytes.u8(34),
        semantic_vocabulary::PackedIntegerUnaryOperation::MovemaskU64x2 => bytes.u8(35),
        semantic_vocabulary::PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count } => {
            bytes.u8(36);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 { count } => {
            bytes.u8(37);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 { count } => {
            bytes.u8(38);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x16ToI16x16 => bytes.u8(39),
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenI16x8ToI32x8 => bytes.u8(40),
        semantic_vocabulary::PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count } => {
            bytes.u8(41);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceAddU8x16 => bytes.u8(42),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceMinU8x16 => bytes.u8(43),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceMaxU8x16 => bytes.u8(44),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceAddI16x8 => bytes.u8(45),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceMinI16x8 => bytes.u8(46),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceMaxI16x8 => bytes.u8(47),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceMinU16x8 => bytes.u8(48),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceMaxU16x8 => bytes.u8(49),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceAddI32x4 => bytes.u8(50),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceMinI32x4 => bytes.u8(51),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceMaxI32x4 => bytes.u8(52),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceMinU32x4 => bytes.u8(53),
        semantic_vocabulary::PackedIntegerUnaryOperation::ReduceMaxU32x4 => bytes.u8(54),
        semantic_vocabulary::PackedIntegerUnaryOperation::LoadLeI16x8 => bytes.u8(55),
        semantic_vocabulary::PackedIntegerUnaryOperation::StoreLeI16x8 => bytes.u8(56),
        semantic_vocabulary::PackedIntegerUnaryOperation::LoadLeU16x8 => bytes.u8(57),
        semantic_vocabulary::PackedIntegerUnaryOperation::StoreLeU16x8 => bytes.u8(58),
        semantic_vocabulary::PackedIntegerUnaryOperation::LoadLeI32x4 => bytes.u8(59),
        semantic_vocabulary::PackedIntegerUnaryOperation::StoreLeI32x4 => bytes.u8(60),
        semantic_vocabulary::PackedIntegerUnaryOperation::StoreLeU32x4 => bytes.u8(61),
        semantic_vocabulary::PackedIntegerUnaryOperation::CastU16x8ToI16x8 => bytes.u8(62),
        semantic_vocabulary::PackedIntegerUnaryOperation::CastI16x8ToU16x8 => bytes.u8(63),
        semantic_vocabulary::PackedIntegerUnaryOperation::CastU32x4ToI32x4 => bytes.u8(64),
        semantic_vocabulary::PackedIntegerUnaryOperation::CastI32x4ToU32x4 => bytes.u8(65),
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16 => bytes.u8(66),
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16 => bytes.u8(67),
        semantic_vocabulary::PackedIntegerUnaryOperation::LowHalfU8x32 => bytes.u8(68),
        semantic_vocabulary::PackedIntegerUnaryOperation::HighHalfU8x32 => bytes.u8(69),
        semantic_vocabulary::PackedIntegerUnaryOperation::WidenU8x8ToI32x8 => bytes.u8(70),
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 { count } => {
            bytes.u8(71);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::LoadLeI32x8 => bytes.u8(75),
        semantic_vocabulary::PackedIntegerUnaryOperation::BitcastI32x8ToU8x32 => bytes.u8(72),
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftLeftI16x16 { count } => {
            bytes.u8(73);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::BitcastI16x16ToU8x32 => bytes.u8(74),
        semantic_vocabulary::PackedIntegerUnaryOperation::CastU64x2ToU8x16 => bytes.u8(76),
        semantic_vocabulary::PackedIntegerUnaryOperation::CastU8x16ToU64x2 => bytes.u8(77),
        semantic_vocabulary::PackedIntegerUnaryOperation::LowHalfI16x16 => bytes.u8(78),
        semantic_vocabulary::PackedIntegerUnaryOperation::HighHalfI16x16 => bytes.u8(79),
        semantic_vocabulary::PackedIntegerUnaryOperation::LowHalfI32x8 => bytes.u8(80),
        semantic_vocabulary::PackedIntegerUnaryOperation::HighHalfI32x8 => bytes.u8(81),
        semantic_vocabulary::PackedIntegerUnaryOperation::AbsI8x32 => bytes.u8(82),
        semantic_vocabulary::PackedIntegerUnaryOperation::BitcastI8x32ToU8x32 => bytes.u8(83),
        semantic_vocabulary::PackedIntegerUnaryOperation::BitcastU8x32ToI8x32 => bytes.u8(84),
        semantic_vocabulary::PackedIntegerUnaryOperation::MovemaskU8x32 => bytes.u8(85),
        semantic_vocabulary::PackedIntegerUnaryOperation::ShiftRightLogicalI16x16 { count } => {
            bytes.u8(86);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerUnaryOperation::BitcastU8x32ToI16x16 => bytes.u8(87),
        semantic_vocabulary::PackedIntegerUnaryOperation::AesMixColumns => bytes.u8(88),
        semantic_vocabulary::PackedIntegerUnaryOperation::AesInverseMixColumns => bytes.u8(89),
    }
    }
);
field!(
    semantic_vocabulary::PackedIntegerBinaryOperation,
    |bytes, value| {
        match value {
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddI16x8 => {
            bytes.u8(0)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubI16x8 => {
            bytes.u8(1)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::ShuffleI16x8 { lanes } => {
            bytes.u8(2);
            for lane in lanes {
                bytes.u8(*lane);
            }
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU8x16 => {
            bytes.u8(3)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::MinI16x8 => bytes.u8(4),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpGtI16x8 => {
            bytes.u8(5)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndI16x8 => {
            bytes.u8(6)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndNotI16x8 => {
            bytes.u8(7)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU32x4 => bytes.u8(8),
        semantic_vocabulary::PackedIntegerBinaryOperation::UdotU8x16ToU32x4 => bytes.u8(9),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorU64x2 => bytes.u8(10),
        semantic_vocabulary::PackedIntegerBinaryOperation::ClmulStepU64x2 => bytes.u8(11),
        semantic_vocabulary::PackedIntegerBinaryOperation::AbsDiffI16x8 => bytes.u8(12),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingMulI16x8 => bytes.u8(13),
        semantic_vocabulary::PackedIntegerBinaryOperation::ShuffleBytesU8x16 => bytes.u8(14),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrU8x16 => bytes.u8(15),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddI32x4 => bytes.u8(16),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingMulI32x4 => bytes.u8(17),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubI32x4 => bytes.u8(18),
        semantic_vocabulary::PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating => {
            bytes.u8(19)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::ConcatU8x8 => bytes.u8(20),
        semantic_vocabulary::PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating => {
            bytes.u8(21)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpEqU8x16 => bytes.u8(22),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpGtI8x16 => bytes.u8(23),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndU8x16 => bytes.u8(24),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndU32x4 => bytes.u8(25),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndNotU32x4 => bytes.u8(26),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorU32x4 => bytes.u8(27),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrU32x4 => bytes.u8(28),
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 => {
            bytes.u8(29)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 => {
            bytes.u8(30)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 => bytes.u8(31),
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 => bytes.u8(32),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubU8x16 => bytes.u8(33),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinU8x16 => bytes.u8(34),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxU8x16 => bytes.u8(35),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpEqU32x4 => bytes.u8(36),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpGtI32x4 => bytes.u8(37),
        semantic_vocabulary::PackedIntegerBinaryOperation::MulHighI16x8 => bytes.u8(38),
        semantic_vocabulary::PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 => bytes.u8(39),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU64x2 => bytes.u8(40),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubU64x2 => bytes.u8(41),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxI16x8 => bytes.u8(42),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpEqI16x8 => bytes.u8(43),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubU32x4 => bytes.u8(44),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingAddU8x16 => bytes.u8(45),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingSubU8x16 => bytes.u8(46),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingAddI8x16 => bytes.u8(47),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingSubI8x16 => bytes.u8(48),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingAddI16x8 => bytes.u8(49),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingSubI16x8 => bytes.u8(50),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingAddU16x8 => bytes.u8(51),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingSubU16x8 => bytes.u8(52),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinI8x16 => bytes.u8(53),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxI8x16 => bytes.u8(54),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinU16x8 => bytes.u8(55),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxU16x8 => bytes.u8(56),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinI32x4 => bytes.u8(57),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxI32x4 => bytes.u8(58),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinU32x4 => bytes.u8(59),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxU32x4 => bytes.u8(60),
        semantic_vocabulary::PackedIntegerBinaryOperation::AvgU8x16 => bytes.u8(61),
        semantic_vocabulary::PackedIntegerBinaryOperation::AvgU16x8 => bytes.u8(62),
        semantic_vocabulary::PackedIntegerBinaryOperation::MulHighU16x8 => bytes.u8(63),
        semantic_vocabulary::PackedIntegerBinaryOperation::MulAddWordsToI32x4 => bytes.u8(64),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpEqU64x2 => bytes.u8(65),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpGtI64x2 => bytes.u8(66),
        semantic_vocabulary::PackedIntegerBinaryOperation::AlignRightBytesU8x16 { count } => {
            bytes.u8(67);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 => {
            bytes.u8(68)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 => {
            bytes.u8(69)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 => bytes.u8(70),
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 => bytes.u8(71),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndI32x4 => bytes.u8(72),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndNotI32x4 => bytes.u8(73),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrI32x4 => bytes.u8(74),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorI32x4 => bytes.u8(75),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrI16x8 => bytes.u8(76),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorI16x8 => bytes.u8(77),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndU16x8 => bytes.u8(78),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndNotU16x8 => bytes.u8(79),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrU16x8 => bytes.u8(80),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorU16x8 => bytes.u8(81),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndI8x16 => bytes.u8(82),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndNotI8x16 => bytes.u8(83),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrI8x16 => bytes.u8(84),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorI8x16 => bytes.u8(85),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndNotU8x16 => bytes.u8(86),
        semantic_vocabulary::PackedIntegerBinaryOperation::AvgU8x8 => bytes.u8(87),
        semantic_vocabulary::PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 => bytes.u8(88),
        semantic_vocabulary::PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 => bytes.u8(89),
        semantic_vocabulary::PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 => bytes.u8(90),
        semantic_vocabulary::PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 => bytes.u8(91),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddI16x16 => bytes.u8(92),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubI16x16 => bytes.u8(93),
        semantic_vocabulary::PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 => bytes.u8(94),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddI32x8 => bytes.u8(95),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubI32x8 => bytes.u8(96),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingMulI32x8 => bytes.u8(97),
        semantic_vocabulary::PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating => {
            bytes.u8(98)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating => {
            bytes.u8(99)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU8x32 => bytes.u8(100),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubU8x32 => bytes.u8(101),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorU8x32 => bytes.u8(102),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndU8x32 => bytes.u8(103),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrU8x32 => bytes.u8(104),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinU8x32 => bytes.u8(105),
        semantic_vocabulary::PackedIntegerBinaryOperation::ShuffleBytesU8x32 => bytes.u8(131),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxU8x32 => bytes.u8(106),
        semantic_vocabulary::PackedIntegerBinaryOperation::EqualU8x32 => bytes.u8(107),
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16 => {
            bytes.u8(108)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16 => {
            bytes.u8(109)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating => {
            bytes.u8(110)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16 => {
            bytes.u8(111)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16 => {
            bytes.u8(112)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16 => {
            bytes.u8(113)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 => {
            bytes.u8(114)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating => {
            bytes.u8(115)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpGeU16x8 => bytes.u8(116),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpGtU16x8 => bytes.u8(117),
        semantic_vocabulary::PackedIntegerBinaryOperation::SubHalvingU16x8 => bytes.u8(118),
        semantic_vocabulary::PackedIntegerBinaryOperation::ShiftLanesI16x8 => bytes.u8(119),
        semantic_vocabulary::PackedIntegerBinaryOperation::ShiftLanesU16x8 => bytes.u8(120),
        semantic_vocabulary::PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 => bytes.u8(121),
        semantic_vocabulary::PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32 => bytes.u8(122),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingMulI16x16 => bytes.u8(123),
        semantic_vocabulary::PackedIntegerBinaryOperation::MulHighRoundScaleI16x16 => bytes.u8(124),
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8 => {
            bytes.u8(125)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 => {
            bytes.u8(126)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32 => {
            bytes.u8(127)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 => {
            bytes.u8(128)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32 => {
            bytes.u8(129)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 => {
            bytes.u8(130)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::MinI32x8 => bytes.u8(139),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxI32x8 => bytes.u8(132),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndI32x8 => bytes.u8(133),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrI32x8 => bytes.u8(134),
        semantic_vocabulary::PackedIntegerBinaryOperation::PermuteVarI32x8 => bytes.u8(135),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinI16x16 => bytes.u8(136),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxI16x16 => bytes.u8(137),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrI16x16 => bytes.u8(138),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpGtI16x16 => bytes.u8(140),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndI16x16 => bytes.u8(141),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndNotI16x16 => bytes.u8(142),
        semantic_vocabulary::PackedIntegerBinaryOperation::AbsDiffI16x16 => bytes.u8(143),
        semantic_vocabulary::PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16 => bytes.u8(144),
        semantic_vocabulary::PackedIntegerBinaryOperation::MulHighI16x16 => bytes.u8(145),
        semantic_vocabulary::PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 => {
            bytes.u8(146)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
            bytes.u8(147)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::AlignRightBytesU8x32 { count } => {
            bytes.u8(148);
            bytes.u8(*count);
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::Permute2x128I16x16 { imm } => {
            bytes.u8(149);
            bytes.u8(*imm);
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowBytesU8x16 => bytes.u8(150),
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighBytesU8x16 => bytes.u8(151),
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowWordsU8x16 => bytes.u8(152),
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighWordsU8x16 => bytes.u8(153),
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 => {
            bytes.u8(154)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 => {
            bytes.u8(155)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 => {
            bytes.u8(156)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => {
            bytes.u8(157)
        }
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingAddU8x32 => bytes.u8(158),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingSubU8x32 => bytes.u8(159),
        semantic_vocabulary::PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8 => bytes.u8(160),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingAddI8x32 => bytes.u8(161),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingSubI8x32 => bytes.u8(162),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinI8x32 => bytes.u8(163),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxI8x32 => bytes.u8(164),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpGtI8x32 => bytes.u8(165),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndNotU8x32 => bytes.u8(166),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU16x16 => bytes.u8(167),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubU16x16 => bytes.u8(168),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingMulU16x16 => bytes.u8(169),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingAddU16x16 => bytes.u8(170),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingSubU16x16 => bytes.u8(171),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinU16x16 => bytes.u8(172),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxU16x16 => bytes.u8(173),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpEqU16x16 => bytes.u8(174),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndU16x16 => bytes.u8(175),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrU16x16 => bytes.u8(176),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorU16x16 => bytes.u8(177),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddI64x4 => bytes.u8(178),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubI64x4 => bytes.u8(179),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpEqI64x4 => bytes.u8(180),
        semantic_vocabulary::PackedIntegerBinaryOperation::CmpGtI64x4 => bytes.u8(181),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndI64x4 => bytes.u8(182),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrI64x4 => bytes.u8(183),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorI64x4 => bytes.u8(184),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddU16x32 => bytes.u8(185),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubU16x32 => bytes.u8(186),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingMulU16x32 => bytes.u8(187),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingAddU16x32 => bytes.u8(188),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingSubU16x32 => bytes.u8(189),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinU16x32 => bytes.u8(190),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxU16x32 => bytes.u8(191),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndU16x32 => bytes.u8(192),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrU16x32 => bytes.u8(193),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorU16x32 => bytes.u8(194),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddI64x8 => bytes.u8(195),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubI64x8 => bytes.u8(196),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndI64x8 => bytes.u8(197),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrI64x8 => bytes.u8(198),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorI64x8 => bytes.u8(199),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddI8x64 => bytes.u8(200),
        semantic_vocabulary::PackedIntegerBinaryOperation::WrappingSubI8x64 => bytes.u8(201),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingAddI8x64 => bytes.u8(202),
        semantic_vocabulary::PackedIntegerBinaryOperation::SaturatingSubI8x64 => bytes.u8(203),
        semantic_vocabulary::PackedIntegerBinaryOperation::MinI8x64 => bytes.u8(204),
        semantic_vocabulary::PackedIntegerBinaryOperation::MaxI8x64 => bytes.u8(205),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitAndI8x64 => bytes.u8(206),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitOrI8x64 => bytes.u8(207),
        semantic_vocabulary::PackedIntegerBinaryOperation::BitXorI8x64 => bytes.u8(208),
        semantic_vocabulary::PackedIntegerBinaryOperation::AesEncryptRound => bytes.u8(210),
        semantic_vocabulary::PackedIntegerBinaryOperation::AesEncryptLastRound => bytes.u8(211),
        semantic_vocabulary::PackedIntegerBinaryOperation::AesDecryptRound => bytes.u8(212),
        semantic_vocabulary::PackedIntegerBinaryOperation::AesDecryptLastRound => bytes.u8(213),
        semantic_vocabulary::PackedIntegerBinaryOperation::AesEncryptAfterKey => bytes.u8(214),
        semantic_vocabulary::PackedIntegerBinaryOperation::AesDecryptAfterKey => bytes.u8(215),
        semantic_vocabulary::PackedIntegerBinaryOperation::Sha256Message1 => bytes.u8(216),
        semantic_vocabulary::PackedIntegerBinaryOperation::Sha256Message2 => bytes.u8(217),
        semantic_vocabulary::PackedIntegerBinaryOperation::RotateAndExclusiveOr1 => bytes.u8(218),
        semantic_vocabulary::PackedIntegerBinaryOperation::ClmulProductU64x2 { lanes } => {
            bytes.u8(209);
            bytes.u8(*lanes);
        }
    }
    }
);
field!(
    semantic_vocabulary::ScalarBitOperation,
    |bytes, value| match value {
        semantic_vocabulary::ScalarBitOperation::TrailingZeros => bytes.u8(0),
        semantic_vocabulary::ScalarBitOperation::LeadingZeros => bytes.u8(1),
        semantic_vocabulary::ScalarBitOperation::SwapBytes => bytes.u8(2),
        semantic_vocabulary::ScalarBitOperation::CountOnes => bytes.u8(3),
    }
);
field!(
    semantic_vocabulary::PackedFloatUnaryOperation,
    |bytes, value| match value {
        semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8 => bytes.u8(0),
        semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x8 => bytes.u8(1),
        semantic_vocabulary::PackedFloatUnaryOperation::SqrtF32x4 => bytes.u8(2),
        semantic_vocabulary::PackedFloatUnaryOperation::SqrtF64x2 => bytes.u8(3),
        semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x4ToF32x4 => bytes.u8(4),
        semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating => {
            bytes.u8(5)
        }
        semantic_vocabulary::PackedFloatUnaryOperation::NegF32x4 => bytes.u8(6),
        semantic_vocabulary::PackedFloatUnaryOperation::ShuffleF32x4 { control } => {
            bytes.u8(7);
            bytes.u8(*control);
        }
        semantic_vocabulary::PackedFloatUnaryOperation::AbsF32x4 => bytes.u8(8),
        semantic_vocabulary::PackedFloatUnaryOperation::AbsF64x2 => bytes.u8(9),
        semantic_vocabulary::PackedFloatUnaryOperation::NegF64x2 => bytes.u8(10),
        semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x4 => bytes.u8(11),
        semantic_vocabulary::PackedFloatUnaryOperation::HminF32x4 => bytes.u8(12),
        semantic_vocabulary::PackedFloatUnaryOperation::HmaxF32x4 => bytes.u8(13),
        semantic_vocabulary::PackedFloatUnaryOperation::HsumF64x2 => bytes.u8(14),
        semantic_vocabulary::PackedFloatUnaryOperation::HminF64x2 => bytes.u8(15),
        semantic_vocabulary::PackedFloatUnaryOperation::HmaxF64x2 => bytes.u8(16),
        semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF32x4 => bytes.u8(17),
        semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF32x4 => bytes.u8(18),
        semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF64x2 => bytes.u8(19),
        semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF64x2 => bytes.u8(20),
        semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x4ToF32x4 => bytes.u8(21),
        semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x8ToF32x8 => bytes.u8(23),
        semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToF16x4 => bytes.u8(22),
        semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToF16x8 => bytes.u8(24),
        semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating => {
            bytes.u8(25)
        }
        semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x8ToF32x8 => bytes.u8(26),
        semantic_vocabulary::PackedFloatUnaryOperation::LowHalfF32x8 => bytes.u8(27),
        semantic_vocabulary::PackedFloatUnaryOperation::HighHalfF32x8 => bytes.u8(28),
        semantic_vocabulary::PackedFloatUnaryOperation::NegF32x8 => bytes.u8(29),
    }
);
field!(
    semantic_vocabulary::PackedFloatBinaryOperation,
    |bytes, value| match value {
        semantic_vocabulary::PackedFloatBinaryOperation::AddF32x4 => bytes.u8(0),
        semantic_vocabulary::PackedFloatBinaryOperation::SubF32x4 => bytes.u8(1),
        semantic_vocabulary::PackedFloatBinaryOperation::MulF32x4 => bytes.u8(2),
        semantic_vocabulary::PackedFloatBinaryOperation::AddF32x8 => bytes.u8(4),
        semantic_vocabulary::PackedFloatBinaryOperation::AddF32x16 => bytes.u8(25),
        semantic_vocabulary::PackedFloatBinaryOperation::SubF32x8 => bytes.u8(5),
        semantic_vocabulary::PackedFloatBinaryOperation::MulF32x8 => bytes.u8(6),
        semantic_vocabulary::PackedFloatBinaryOperation::MulF32x16 => bytes.u8(26),
        semantic_vocabulary::PackedFloatBinaryOperation::DivF32x4 => bytes.u8(8),
        semantic_vocabulary::PackedFloatBinaryOperation::AddF64x2 => bytes.u8(9),
        semantic_vocabulary::PackedFloatBinaryOperation::SubF64x2 => bytes.u8(10),
        semantic_vocabulary::PackedFloatBinaryOperation::MulF64x2 => bytes.u8(11),
        semantic_vocabulary::PackedFloatBinaryOperation::DivF64x2 => bytes.u8(12),
        semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF32x4 => bytes.u8(13),
        semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF32x4 => bytes.u8(14),
        semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF32x4 => bytes.u8(15),
        semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF64x2 => bytes.u8(16),
        semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF64x2 => bytes.u8(17),
        semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF64x2 => bytes.u8(18),
        semantic_vocabulary::PackedFloatBinaryOperation::MinF32x4 => bytes.u8(19),
        semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x4 => bytes.u8(20),
        semantic_vocabulary::PackedFloatBinaryOperation::MinF64x2 => bytes.u8(21),
        semantic_vocabulary::PackedFloatBinaryOperation::MaxF64x2 => bytes.u8(22),
        semantic_vocabulary::PackedFloatBinaryOperation::MinF32x8 => bytes.u8(23),
        semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x8 => bytes.u8(24),
        semantic_vocabulary::PackedFloatBinaryOperation::ConcatPairF32x4ToF32x8 => bytes.u8(27),
        semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF32x8 => bytes.u8(28),
        semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF32x8 => bytes.u8(29),
        semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF32x8 => bytes.u8(30),
    }
);
field!(
    semantic_vocabulary::PackedIntegerTernaryOperation,
    |bytes, value| match value {
        semantic_vocabulary::PackedIntegerTernaryOperation::TableLookup2U8x16 => bytes.u8(0),
        semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8 => bytes.u8(1),
        semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8 => bytes.u8(2),
        semantic_vocabulary::PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8 => bytes.u8(3),
        semantic_vocabulary::PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4 => bytes.u8(4),
        semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4 => bytes.u8(5),
        semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8 => bytes.u8(7),
        semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4 => bytes.u8(6),
        semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8 => bytes.u8(8),
        semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16 => bytes.u8(9),
        semantic_vocabulary::PackedIntegerTernaryOperation::Sha256Rounds2 => bytes.u8(10),
        semantic_vocabulary::PackedIntegerTernaryOperation::Sha256HashUpper => bytes.u8(11),
        semantic_vocabulary::PackedIntegerTernaryOperation::Sha256HashLower => bytes.u8(12),
        semantic_vocabulary::PackedIntegerTernaryOperation::Sha256Schedule1 => bytes.u8(13),
        semantic_vocabulary::PackedIntegerTernaryOperation::ExclusiveOr3 => bytes.u8(14),
        semantic_vocabulary::PackedIntegerTernaryOperation::BitClearExclusiveOr => bytes.u8(15),
    }
);
field!(
    semantic_vocabulary::PackedFloatTernaryOperation,
    |bytes, value| match value {
        semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x4 => bytes.u8(0),
        semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x8 => bytes.u8(3),
        semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x16 => bytes.u8(7),
        semantic_vocabulary::PackedFloatTernaryOperation::FmaF64x2 => bytes.u8(5),
        semantic_vocabulary::PackedFloatTernaryOperation::BitSelectF32x4 => bytes.u8(6),
        semantic_vocabulary::PackedFloatTernaryOperation::BitSelectF32x8 => bytes.u8(8),
    }
);
field!(
    terminal_psi::ElementViewRegion,
    |bytes, value| match value {
        terminal_psi::ElementViewRegion::WholeCollection => bytes.u8(0),
        terminal_psi::ElementViewRegion::WholeRepresentation {
            source_length,
            obligation,
        } => {
            bytes.u8(2);
            bytes.id(*source_length);
            bytes.id(*obligation);
        }
        terminal_psi::ElementViewRegion::RepresentationBytes {
            start,
            end,
            obligation,
        } => {
            bytes.u8(1);
            bytes.id(*start);
            bytes.id(*end);
            bytes.id(*obligation);
        }
    }
);
field!(
    semantic_vocabulary::IeeeFloatValue,
    |bytes, value| match value {
        semantic_vocabulary::IeeeFloatValue::Binary32(bits) => {
            bytes.u8(0);
            bytes.u32(*bits);
        }
        semantic_vocabulary::IeeeFloatValue::Binary64(bits) => {
            bytes.u8(1);
            bytes.u64(*bits);
        }
    }
);
field!(
    abstract_operations::AccessReferenceBacking,
    |bytes, value| match value {
        abstract_operations::AccessReferenceBacking::OrdinaryRam(correspondence) => {
            bytes.u8(0);
            bytes.id(correspondence.schema);
            bytes.id(correspondence.carrier);
            bytes.u64(correspondence.source_byte_length);
            bytes.u64(correspondence.required_base.modulus());
            bytes.u64(correspondence.required_base.residue());
            bytes.slice(&correspondence.fields, |bytes, field| {
                bytes.u32(field.access_slot);
                bytes.id(field.source_field);
                bytes.u64(field.byte_offset);
                bytes.u16(field.transfer_width_bits);
                match field.codec {
                    terminal_psi::AccessRamFieldCodec::Scalar { logical, stored } => {
                        encode_scalar_type(bytes, logical);
                        encode_scalar_type(bytes, stored);
                    }
                    terminal_psi::AccessRamFieldCodec::Structural(structural_type) => {
                        bytes.u8(0xff);
                        bytes.id(structural_type);
                    }
                }
            });
        }
        abstract_operations::AccessReferenceBacking::Resident(resident) => {
            bytes.u8(1);
            bytes.id(resident.owner);
            bytes.id(resident.schema);
            bytes.id(resident.carrier);
            bytes.id(resident.roles.base);
            bytes.id(resident.roles.length);
            bytes.id(resident.roles.granted);
            bytes.id(resident.roles.resident);
            bytes.bytes(&resident.placement_commitment);
        }
        abstract_operations::AccessReferenceBacking::BorrowedExtent(backing) => {
            bytes.u8(2);
            bytes.id(backing.owner);
            bytes.id(backing.schema);
            bytes.id(backing.carrier);
            bytes.id(backing.base);
            bytes.id(backing.length);
            bytes.id(backing.granted);
            bytes.bytes(&backing.placement_commitment);
        }
    }
);
field!(
    abstract_operations::AbstractBoundaryResult,
    |bytes, value| match value {
        abstract_operations::AbstractBoundaryResult::Unit => bytes.u8(0),
        abstract_operations::AbstractBoundaryResult::Scalar(result) => {
            bytes.u8(1);
            encode_abstract_result(bytes, *result);
        }
        abstract_operations::AbstractBoundaryResult::Structural(result) => {
            bytes.u8(2);
            encode_structural_operation_result(bytes, result);
        }
    }
);
field!(
    semantic_vocabulary::ExternalCompletionKind,
    |bytes, value| match value {
        semantic_vocabulary::ExternalCompletionKind::ProcessExit => bytes.u8(1),
    }
);
field!(terminal_psi::StorageLocationQuery, |bytes, value| bytes.u8(
    match value {
        terminal_psi::StorageLocationQuery::Address => 0,
        terminal_psi::StorageLocationQuery::Alignment => 1,
    }
));
field!(
    terminal_psi::GlobalDescriptorTableOperation,
    |bytes, value| bytes.u8(match value {
        terminal_psi::GlobalDescriptorTableOperation::Store => 0,
        terminal_psi::GlobalDescriptorTableOperation::Load => 1,
    })
);
field!(terminal_psi::FxStateOperation, |bytes, value| bytes.u8(
    match value {
        terminal_psi::FxStateOperation::Save => 0,
        terminal_psi::FxStateOperation::Restore => 1,
    }
));
field!(terminal_psi::PrivilegeExitKind, |bytes, value| bytes.u8(
    match value {
        terminal_psi::PrivilegeExitKind::InterruptReturn => 0,
        terminal_psi::PrivilegeExitKind::SystemReturn => 1,
        terminal_psi::PrivilegeExitKind::InterruptReturnFullContext => 2,
        terminal_psi::PrivilegeExitKind::SystemReturnFullContext => 3,
    }
));
field!(
    semantic_vocabulary::IeeeFloatComparisonOperation,
    |bytes, value| bytes.u8(match value {
        semantic_vocabulary::IeeeFloatComparisonOperation::Equal => 0,
        semantic_vocabulary::IeeeFloatComparisonOperation::NotEqual => 1,
        semantic_vocabulary::IeeeFloatComparisonOperation::Less => 2,
        semantic_vocabulary::IeeeFloatComparisonOperation::LessOrEqual => 3,
        semantic_vocabulary::IeeeFloatComparisonOperation::Greater => 4,
        semantic_vocabulary::IeeeFloatComparisonOperation::GreaterOrEqual => 5,
    })
);
field!(terminal_psi::StructuralStoreDisposition, |bytes, value| {
    bytes.u8(match value {
        terminal_psi::StructuralStoreDisposition::Vacant => 0,
        terminal_psi::StructuralStoreDisposition::ReplaceDiscardable => 1,
    })
});
field!(terminal_psi::FloatResultPolicy, |bytes, value| {
    bytes.u8(match value {
        terminal_psi::FloatResultPolicy::Trapping { .. } => 0,
        terminal_psi::FloatResultPolicy::Saturating { .. } => 1,
    });
    for operand in value.operands() {
        bytes.id(operand);
    }
});
field!(IntegerShiftPolicy, |bytes, value| match value {
    IntegerShiftPolicy::Wrapping => bytes.u8(0),
    IntegerShiftPolicy::Exact { obligation } => {
        bytes.u8(1);
        bytes.id(*obligation);
    }
});
field!(IntegerShiftDirection, |bytes, value| bytes.u8(
    match value {
        IntegerShiftDirection::Left => 0,
        IntegerShiftDirection::Right => 1,
    }
));
field!(IntegerArithmetic, |bytes, value| {
    bytes.u8(match value.operator() {
        IntegerArithmeticOperator::Add => 0,
        IntegerArithmeticOperator::Subtract => 1,
        IntegerArithmeticOperator::Multiply => 2,
        IntegerArithmeticOperator::Divide => 3,
        IntegerArithmeticOperator::Remainder => 4,
    });
    bytes.u8(match value.policy() {
        IntegerOverflowPolicy::Wrapping => 0,
        IntegerOverflowPolicy::Exact => 1,
        IntegerOverflowPolicy::Saturating => 2,
    });
    value.obligation().encode(bytes);
});
field!(terminal_psi::TrappingIntegerOperation, |bytes, value| {
    use terminal_psi::TrappingIntegerPrimitive as P;
    bytes.u8(match value.primitive() {
        P::Add => 0,
        P::Subtract => 1,
        P::Multiply => 2,
        P::Divide => 3,
        P::Remainder => 4,
        P::ShiftLeft => 5,
        P::ShiftRight => 6,
        P::Convert => 7,
    });
    for operand in value.operands() {
        bytes.id(operand);
    }
});
field!(terminal_psi::RegisterAccessEvent, |bytes, value| {
    bytes.u16(value.operation().catalog_tag());
    bytes.len(value.inputs().count());
    if let terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. } = value {
        bytes.id(*source);
    }
    for input in value.inputs() {
        bytes.id(*input);
    }
});
field!(terminal_psi::ReferenceStorageView, |bytes, value| {
    bytes.id(value.byte_offset);
    if let Some((end, obligation)) = value.window_end {
        bytes.u8(2);
        bytes.id(end);
        bytes.id(obligation);
        value.stored_scalar.encode(bytes);
    } else {
        value.stored_scalar.encode(bytes);
    }
});
field!(
    abstract_operations::StructuralCopyPath,
    |bytes, value| match value {
        abstract_operations::StructuralCopyPath::Ordinary(path) => {
            bytes.u8(0);
            path.encode(bytes);
        }
        abstract_operations::StructuralCopyPath::Case(path) => {
            bytes.u8(1);
            path.encode(bytes);
        }
    }
);
field!(
    (
        semantic_vocabulary::OperationId,
        terminal_psi::StructuralPlaceDeclaration,
        terminal_psi::StructuralTypeDeclaration
    ),
    |bytes, value| {
        value.0.encode(bytes);
        value.1.encode(bytes);
        value.2.encode(bytes);
    }
);
field!(terminal_psi::CompletionReceipt, |bytes, value| {
    bytes.id(value.claim);
    bytes.u32(value.argument_index);
    value.path.encode(bytes);
});
field!(
    terminal_psi::StructuralResultClaimBinding,
    |bytes, value| {
        bytes.id(value.claim);
        value.path.encode(bytes);
    }
);
field!(
    abstract_operations::AbstractStructuralCaseSuccessor,
    |bytes, value| {
        value.psi_edge.encode(bytes);
        value.target.encode(bytes);
        value.case.encode(bytes);
        bytes.slice(&value.payloads, |bytes, payload| {
            bytes.id(payload.parameter);
            bytes.id(payload.field);
            encode_scalar_type(bytes, payload.scalar_type);
        });
        value.structural_bindings.encode(bytes);
        value.cleanup_actions.encode(bytes);
    }
);
field!(
    abstract_operations::AbstractStructuralCallResult,
    |bytes, value| match value {
        abstract_operations::AbstractStructuralCallResult::Unit => bytes.u8(0),
        abstract_operations::AbstractStructuralCallResult::Scalar(result) => {
            bytes.u8(1);
            result.encode(bytes);
        }
        abstract_operations::AbstractStructuralCallResult::Structural {
            result,
            selected_evidence,
        } => {
            bytes.u8(2);
            result.encode(bytes);
            bytes.slice(selected_evidence, encode_outcome_specific_call_evidence);
        }
    }
);
pub(super) fn encode_claim_transfer(
    bytes: &mut CanonicalBytes,
    transfer: &terminal_psi::ClaimTransfer,
) {
    bytes.id(transfer.claim);
    bytes.u32(transfer.argument_index);
    bytes.slice(&transfer.path, encode_structural_path_segment);
}
fn encode_record_initializer(
    bytes: &mut CanonicalBytes,
    initializer: &terminal_psi::RecordFieldInitializer,
) {
    bytes.id(initializer.field);
    match &initializer.value {
        terminal_psi::RecordFieldValue::Uninitialized => bytes.u8(2),
        terminal_psi::RecordFieldValue::PendingScalar { value } => {
            bytes.u8(3);
            bytes.id(*value);
        }
        terminal_psi::RecordFieldValue::Scalar {
            value,
            range_obligation,
        } => {
            bytes.u8(0);
            bytes.id(*value);
            encode_optional_id(bytes, range_obligation.as_ref());
        }
        terminal_psi::RecordFieldValue::Structural(argument) => {
            bytes.u8(1);
            encode_structural_argument(bytes, argument);
        }
    }
}
fn encode_successor(
    bytes: &mut CanonicalBytes,
    successor: &abstract_operations::AbstractSuccessor,
) {
    bytes.id(successor.psi_edge);
    bytes.id(successor.target);
    bytes.slice(&successor.bindings, encode_binding);
    bytes.slice(&successor.structural_bindings, encode_structural_binding);
    bytes.slice(&successor.cleanup_actions, encode_cleanup);
}
fn encode_byte_sequence_operand(
    bytes: &mut CanonicalBytes,
    operand: &terminal_psi::control_flow::ByteSequenceOperand,
) {
    match operand {
        terminal_psi::control_flow::ByteSequenceOperand::Whole { source, length } => {
            bytes.u8(0);
            encode_structural_argument(bytes, source);
            bytes.id(*length);
        }
        terminal_psi::control_flow::ByteSequenceOperand::Field {
            source,
            field,
            length,
        } => {
            bytes.u8(1);
            encode_structural_argument(bytes, source);
            bytes.id(*field);
            bytes.id(*length);
        }
    }
}
mod atomic;
field!(abstract_operations::AbstractAtomicEvent, |bytes, value| {
    atomic::encode(bytes, value)
});
field!(
    Option<abstract_operations::AtomicResidencyEdge>,
    |bytes, value| atomic::encode_residency_edge(bytes, value)
);

#[cfg(test)]
#[test]
fn package_operands_encode_the_field_types_and_parameter_positions() {
    use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};
    use terminal_psi::StructuralFieldType;

    let first = StructuralFieldId::new(1).unwrap();
    let second = StructuralFieldId::new(2).unwrap();
    let witness = StructuralTypeId::new(9).unwrap();
    let scalar = StructuralFieldType::Scalar(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));
    let reference = StructuralFieldType::Structural(witness);
    let fields = abstract_operations::InstantiatedFieldTypes::from_fields(vec![
        (second, reference.clone()),
        (first, scalar.clone()),
    ])
    .unwrap();
    assert!(
        abstract_operations::InstantiatedFieldTypes::from_fields(vec![
            (first, scalar.clone()),
            (first, reference.clone()),
        ])
        .is_none()
    );

    let mut output = CanonicalBytes::collect();
    fields.encode(&mut output);
    let mut expected = CanonicalBytes::collect();
    expected.len(2);
    expected.id(first);
    encode_scalar_restriction(&mut expected, &scalar);
    expected.id(second);
    encode_scalar_restriction(&mut expected, &reference);
    assert_eq!(output.finish(), expected.finish());

    let mut output = CanonicalBytes::collect();
    vec![(3usize, witness)].encode(&mut output);
    let mut expected = CanonicalBytes::collect();
    expected.len(1);
    expected.len(3);
    expected.id(witness);
    assert_eq!(output.finish(), expected.finish());
}

pub(super) fn encode_operation(bytes: &mut CanonicalBytes, operation: &AbstractOperation) {
    macro_rules! encode_fields {
        ($tag:expr $(, $operand:ident)*) => {{
            bytes.u8($tag);
            $($operand.encode(bytes);)*
        }};
    }
    abstract_operations::visit_abstract_operation_fields!(operation, encode_fields);
}
