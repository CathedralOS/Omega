// 256-bit packed integer binary and unary execution kernels.

// Executes packed ternary, widening, 256-bit integer, and extended float/integer
// SIMD operations plus deterministic IEEE 754 `minNum`/`maxNum` and binary16 codecs.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::{IntegerValue, PackedIntegerBinaryOperation};
use terminal_psi::{StructuralArgument, StructuralOperationResult};
use terminal_semantics::PackedArrayRole;

impl TerminalExecution<'_> {
    pub(super) fn try_execute_packed_int256(
        &mut self,
        result: &StructuralOperationResult,
        kind: &terminal_psi::OperationKind,
    ) -> Option<Result<(), TerminalInterpretError>> {
        use semantic_vocabulary::{
            PackedIntegerBinaryOperation as Bin, PackedIntegerUnaryOperation as Un,
        };
        match kind {
            terminal_psi::OperationKind::PackedIntegerBinary {
                operation:
                    op @ (Bin::WidenAddU8x8ToI16x8
                    | Bin::WidenAddLowU8x16ToI16x8
                    | Bin::WidenAddHighU8x16ToI16x8),
                left,
                right,
            } => Some(self.execute_packed_widen_add_u8_to_i16x8(result, *op, left, right)),
            terminal_psi::OperationKind::PackedIntegerBinary {
                operation: Bin::WidenMulU8x8ToU16x8,
                left,
                right,
            } => Some(self.execute_packed_widen_mul_u8x8_to_u16x8(result, left, right)),
            terminal_psi::OperationKind::PackedIntegerBinary {
                operation:
                    op @ (Bin::WrappingAddI16x16
                    | Bin::WrappingSubI16x16
                    | Bin::MulAddWordsI16x16ToI32x8
                    | Bin::WrappingAddI32x8
                    | Bin::WrappingSubI32x8
                    | Bin::WrappingMulI32x8
                    | Bin::PackI32x8PairToI16x16Saturating
                    | Bin::NarrowPairI16x16ToU8x32Saturating
                    | Bin::WrappingAddU8x32
                    | Bin::WrappingSubU8x32
                    | Bin::SaturatingAddU8x32
                    | Bin::SaturatingAddI8x32
                    | Bin::WrappingAddU16x16
                    | Bin::WrappingSubU16x16
                    | Bin::WrappingMulU16x16
                    | Bin::SaturatingAddU16x16
                    | Bin::SaturatingSubU16x16
                    | Bin::MinU16x16
                    | Bin::MaxU16x16
                    | Bin::CmpEqU16x16
                    | Bin::BitAndU16x16
                    | Bin::BitOrU16x16
                    | Bin::BitXorU16x16
                    | Bin::WrappingAddI64x4
                    | Bin::WrappingSubI64x4
                    | Bin::CmpEqI64x4
                    | Bin::CmpGtI64x4
                    | Bin::BitAndI64x4
                    | Bin::BitOrI64x4
                    | Bin::BitXorI64x4
                    | Bin::WrappingAddU16x32
                    | Bin::WrappingSubU16x32
                    | Bin::WrappingMulU16x32
                    | Bin::SaturatingAddU16x32
                    | Bin::SaturatingSubU16x32
                    | Bin::MinU16x32
                    | Bin::MaxU16x32
                    | Bin::BitAndU16x32
                    | Bin::BitOrU16x32
                    | Bin::BitXorU16x32
                    | Bin::WrappingAddI64x8
                    | Bin::WrappingSubI64x8
                    | Bin::BitAndI64x8
                    | Bin::BitOrI64x8
                    | Bin::BitXorI64x8
                    | Bin::WrappingAddI8x64
                    | Bin::WrappingSubI8x64
                    | Bin::SaturatingAddI8x64
                    | Bin::SaturatingSubI8x64
                    | Bin::MinI8x64
                    | Bin::MaxI8x64
                    | Bin::BitAndI8x64
                    | Bin::BitOrI8x64
                    | Bin::BitXorI8x64
                    | Bin::SaturatingSubI8x32
                    | Bin::MinI8x32
                    | Bin::MaxI8x32
                    | Bin::CmpGtI8x32
                    | Bin::BitAndNotU8x32
                    | Bin::SaturatingSubU8x32
                    | Bin::BitXorU8x32
                    | Bin::BitAndU8x32
                    | Bin::BitOrU8x32
                    | Bin::MinU8x32
                    | Bin::ShuffleBytesU8x32
                    | Bin::MaxU8x32
                    | Bin::EqualU8x32
                    | Bin::UnpackLowWordsInLanesI16x16
                    | Bin::UnpackHighWordsInLanesI16x16
                    | Bin::PackI32x8PairInLanesToI16x16Saturating
                    | Bin::UnpackLowDoublewordsInLanesI16x16
                    | Bin::UnpackHighDoublewordsInLanesI16x16
                    | Bin::UnpackLowQuadwordsInLanesI16x16
                    | Bin::UnpackHighQuadwordsInLanesI16x16
                    | Bin::NarrowPairInLanesI16x16ToU8x32Saturating
                    | Bin::BroadcastPairI16x4ToI16x16
                    | Bin::ConcatPairU8x16ToU8x32
                    | Bin::ConcatPairI16x8ToI16x16
                    | Bin::ConcatPairI32x4ToI32x8
                    | Bin::WrappingMulI16x16
                    | Bin::MulHighRoundScaleI16x16
                    | Bin::UnpackLowDwordsInLanesI32x8
                    | Bin::UnpackHighDwordsInLanesI32x8
                    | Bin::UnpackLowBytesInLanesU8x32
                    | Bin::UnpackHighBytesInLanesU8x32
                    | Bin::UnpackLowWordsInLanesU8x32
                    | Bin::UnpackHighWordsInLanesU8x32
                    | Bin::MinI32x8
                    | Bin::MaxI32x8
                    | Bin::BitAndI32x8
                    | Bin::BitOrI32x8
                    | Bin::PermuteVarI32x8
                    | Bin::MinI16x16
                    | Bin::MaxI16x16
                    | Bin::BitOrI16x16
                    | Bin::CmpGtI16x16
                    | Bin::BitAndI16x16
                    | Bin::BitAndNotI16x16
                    | Bin::AbsDiffI16x16
                    | Bin::MulHighI16x16
                    | Bin::MulAddBytesU8x16I8x16SaturatingToI16x8
                    | Bin::MulAddBytesU8x32I8x32SaturatingToI16x16
                    | Bin::AlignRightBytesU8x32 { .. }
                    | Bin::Permute2x128I16x16 { .. }),
                left,
                right,
            } => Some(self.execute_packed_int256_binary(result, *op, left, right)),
            terminal_psi::OperationKind::PackedIntegerUnary {
                operation:
                    op @ (Un::ShiftRightArithmeticI16x16 { .. }
                    | Un::ShiftLeftI16x16 { .. }
                    | Un::ShiftRightLogicalI16x16 { .. }
                    | Un::BitcastI16x16ToU8x32
                    | Un::BitcastU8x32ToI16x16
                    | Un::AbsI8x32
                    | Un::BitcastI8x32ToU8x32
                    | Un::BitcastU8x32ToI8x32
                    | Un::ShiftRightArithmeticI32x8 { .. }
                    | Un::ShiftRightLogicalI32x8 { .. }
                    | Un::LoadLeI32x8
                    | Un::BitcastI32x8ToU8x32
                    | Un::WidenU8x16ToI16x16
                    | Un::WidenI16x8ToI32x8
                    | Un::WidenU8x8ToI32x8
                    | Un::WidenLowInLanesU8x32ToI16x16
                    | Un::WidenHighInLanesU8x32ToI16x16
                    | Un::LowHalfU8x32
                    | Un::HighHalfU8x32
                    | Un::LowHalfI16x16
                    | Un::HighHalfI16x16
                    | Un::LowHalfI32x8
                    | Un::HighHalfI32x8),
                source,
            } => Some(self.execute_packed_int256_unary(result, *op, source)),
            terminal_psi::OperationKind::CpuSupports { .. }
            | terminal_psi::OperationKind::ActivateTaskRegister { .. }
            | terminal_psi::OperationKind::PackedIntegerUnary { .. }
            | terminal_psi::OperationKind::PackedIntegerBinary { .. }
            | terminal_psi::OperationKind::PackedIntegerTernary { .. }
            | terminal_psi::OperationKind::PackedFloatUnary { .. }
            | terminal_psi::OperationKind::PackedFloatBinary { .. }
            | terminal_psi::OperationKind::PackedFloatTernary { .. }
            | terminal_psi::OperationKind::ReadTaskRegister { .. }
            | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
            | terminal_psi::OperationKind::ReadSegmentSelector { .. }
            | terminal_psi::OperationKind::ReadScalarApplication { .. }
            | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
            | terminal_psi::OperationKind::MachineAddress { .. }
            | terminal_psi::OperationKind::BorrowAt { .. }
            | terminal_psi::OperationKind::UpgradeMutability { .. }
            | terminal_psi::OperationKind::StorageAddress { .. }
            | terminal_psi::OperationKind::StorageAlignment { .. }
            | terminal_psi::OperationKind::FixedArrayLength { .. }
            | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
            | terminal_psi::OperationKind::FxState { .. }
            | terminal_psi::OperationKind::EstablishAccessReference { .. }
            | terminal_psi::OperationKind::EstablishReference { .. }
            | terminal_psi::OperationKind::ReleaseReference { .. }
            | terminal_psi::OperationKind::EstablishScalarArray { .. }
            | terminal_psi::OperationKind::EstablishActivationClaim { .. }
            | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
            | terminal_psi::OperationKind::SplitActivationClaim { .. }
            | terminal_psi::OperationKind::MergeActivationClaim { .. }
            | terminal_psi::OperationKind::EstablishStructuralArray { .. }
            | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
            | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
            | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
            | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
            | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
            | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
            | terminal_psi::OperationKind::ByteSequenceStore { .. }
            | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
            | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
            | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
            | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
            | terminal_psi::OperationKind::MoveStructuralField { .. }
            | terminal_psi::OperationKind::StoreStructuralField { .. }
            | terminal_psi::OperationKind::EstablishScalarCase { .. }
            | terminal_psi::OperationKind::EstablishStructuralCase { .. }
            | terminal_psi::OperationKind::StructuralCaseMembership { .. }
            | terminal_psi::OperationKind::MoveStructuralValue { .. }
            | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
            | terminal_psi::OperationKind::TransformContent { .. }
            | terminal_psi::OperationKind::StructuralLeafCopy { .. }
            | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
            | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
            | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
            | terminal_psi::OperationKind::ByteSequenceLength { .. }
            | terminal_psi::OperationKind::ByteSequenceRead { .. }
            | terminal_psi::OperationKind::ByteSequenceWrite { .. }
            | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
            | terminal_psi::OperationKind::ByteSequencePredicate { .. }
            | terminal_psi::OperationKind::ByteSequenceEqual { .. }
            | terminal_psi::OperationKind::EstablishElementView { .. }
            | terminal_psi::OperationKind::EstablishMutableElementView { .. }
            | terminal_psi::OperationKind::ElementViewLength { .. }
            | terminal_psi::OperationKind::ElementViewRead { .. }
            | terminal_psi::OperationKind::ElementViewSubslice { .. }
            | terminal_psi::OperationKind::ElementViewFixedArray { .. }
            | terminal_psi::OperationKind::ElementViewWrite { .. }
            | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
            | terminal_psi::OperationKind::EstablishRecord { .. }
            | terminal_psi::OperationKind::SelectMachine { .. }
            | terminal_psi::OperationKind::CallMachine { .. }
            | terminal_psi::OperationKind::Call { .. }
            | terminal_psi::OperationKind::CallUnit { .. }
            | terminal_psi::OperationKind::CallStructuralScalar { .. }
            | terminal_psi::OperationKind::CallStructural { .. }
            | terminal_psi::OperationKind::CallStructuralWithScalarArguments { .. }
            | terminal_psi::OperationKind::BoundaryCall { .. }
            | terminal_psi::OperationKind::PortWrite { .. }
            | terminal_psi::OperationKind::RegisterAccess { .. }
            | terminal_psi::OperationKind::IntegerConstant { .. }
            | terminal_psi::OperationKind::BooleanConstant { .. }
            | terminal_psi::OperationKind::IeeeFloatConstant { .. }
            | terminal_psi::OperationKind::FloatResultPolicy { .. }
            | terminal_psi::OperationKind::IeeeFloatCompare { .. }
            | terminal_psi::OperationKind::ScalarRepresentationView { .. }
            | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | terminal_psi::OperationKind::BooleanStructuralField { .. }
            | terminal_psi::OperationKind::ScalarStructuralField { .. }
            | terminal_psi::OperationKind::BooleanNot { .. }
            | terminal_psi::OperationKind::BooleanEqual { .. }
            | terminal_psi::OperationKind::IntegerEqual { .. }
            | terminal_psi::OperationKind::IntegerLessThan { .. }
            | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
            | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
            | terminal_psi::OperationKind::IntegerBitOp { .. }
            | terminal_psi::OperationKind::IntegerWiden { .. }
            | terminal_psi::OperationKind::IntegerExactCast { .. }
            | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
            | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
            | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
            | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
            | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
            | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
            | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
            | terminal_psi::OperationKind::ExactIntegerAdd { .. }
            | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
            | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
            | terminal_psi::OperationKind::ExactIntegerDivide { .. }
            | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
            | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
            | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
            | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
            | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
            | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
            | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
            | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
            | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
            | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
            | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
            | terminal_psi::OperationKind::TrappingInteger { .. }
            | terminal_psi::OperationKind::AtomicAccess { .. }
            | terminal_psi::OperationKind::AtomicFence { .. } => None,
        }
    }

    pub(super) fn execute_packed_int256_binary(
        &mut self,
        result: &StructuralOperationResult,
        op: PackedIntegerBinaryOperation,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_array_type(types, ty, op, PackedArrayRole::Input)
        };
        let map_u16x32 =
            |operation: fn(u16, u16) -> u16| -> Result<Vec<_>, TerminalInterpretError> {
                let first: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let second: [u64; 32] = self.packed_input_u64_lanes(right, input_check)?;
                Ok(first
                    .into_iter()
                    .zip(second)
                    .map(|(left, right)| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(operation(
                            left as u16,
                            right as u16,
                        ))),
                    })
                    .collect())
            };
        let map_i64x8 = |operation: fn(i64, i64) -> i64| -> Result<Vec<_>, TerminalInterpretError> {
            let first: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
            let second: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
            Ok(first
                .into_iter()
                .zip(second)
                .map(|(left, right)| TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: IntegerValue::Signed(i128::from(operation(left, right))),
                })
                .collect())
        };
        let map_i8x64 = |operation: fn(i8, i8) -> i8| -> Result<Vec<_>, TerminalInterpretError> {
            let first: [i64; 64] = self.packed_input_i64_lanes(left, input_check)?;
            let second: [i64; 64] = self.packed_input_i64_lanes(right, input_check)?;
            Ok(first
                .into_iter()
                .zip(second)
                .map(|(left, right)| TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: IntegerValue::Signed(i128::from(operation(left as i8, right as i8))),
                })
                .collect())
        };
        let map_words = |operation: fn(u16, u16) -> u16| -> Result<Vec<_>, TerminalInterpretError> {
            let first: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
            let second: [u64; 16] = self.packed_input_u64_lanes(right, input_check)?;
            Ok(first
                .into_iter()
                .zip(second)
                .map(|(left, right)| TerminalScalarValue::Integer {
                    scalar_type: result_int,
                    value: IntegerValue::Unsigned(u128::from(operation(left as u16, right as u16))),
                })
                .collect())
        };
        let map_qwords =
            |operation: fn(i64, i64) -> IntegerValue| -> Result<Vec<_>, TerminalInterpretError> {
                let first: [i64; 4] = self.packed_input_i64_lanes(left, input_check)?;
                let second: [i64; 4] = self.packed_input_i64_lanes(right, input_check)?;
                Ok(first
                    .into_iter()
                    .zip(second)
                    .map(|(left, right)| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: operation(left, right),
                    })
                    .collect())
            };
        let values: Vec<TerminalScalarValue> = match op {
            PackedIntegerBinaryOperation::WrappingAddI16x16
            | PackedIntegerBinaryOperation::WrappingSubI16x16
            | PackedIntegerBinaryOperation::WrappingMulI16x16
            | PackedIntegerBinaryOperation::MulHighI16x16
            | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16
            | PackedIntegerBinaryOperation::MinI16x16
            | PackedIntegerBinaryOperation::MaxI16x16
            | PackedIntegerBinaryOperation::BitOrI16x16
            | PackedIntegerBinaryOperation::CmpGtI16x16
            | PackedIntegerBinaryOperation::BitAndI16x16
            | PackedIntegerBinaryOperation::BitAndNotI16x16
            | PackedIntegerBinaryOperation::AbsDiffI16x16 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                (0..16)
                    .map(|i| {
                        let a = l[i] as i16;
                        let b = r[i] as i16;
                        let v = match op {
                            PackedIntegerBinaryOperation::WrappingAddI16x16 => a.wrapping_add(b),
                            PackedIntegerBinaryOperation::WrappingSubI16x16 => a.wrapping_sub(b),
                            PackedIntegerBinaryOperation::WrappingMulI16x16 => a.wrapping_mul(b),
                            PackedIntegerBinaryOperation::MulHighI16x16 => {
                                ((i32::from(a) * i32::from(b)) >> 16) as i16
                            }
                            PackedIntegerBinaryOperation::MulHighRoundScaleI16x16 => {
                                let scaled = (((i32::from(a) * i32::from(b)) >> 14) + 1) >> 1;
                                scaled.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16
                            }
                            PackedIntegerBinaryOperation::MinI16x16 => a.min(b),
                            PackedIntegerBinaryOperation::MaxI16x16 => a.max(b),
                            PackedIntegerBinaryOperation::BitOrI16x16 => a | b,
                            PackedIntegerBinaryOperation::CmpGtI16x16 => {
                                if a > b {
                                    -1
                                } else {
                                    0
                                }
                            }
                            PackedIntegerBinaryOperation::BitAndI16x16 => a & b,
                            PackedIntegerBinaryOperation::BitAndNotI16x16 => (!a) & b,
                            PackedIntegerBinaryOperation::AbsDiffI16x16 => {
                                (i32::from(a) - i32::from(b)).unsigned_abs() as u16 as i16
                            }
                            PackedIntegerBinaryOperation::WrappingAddI16x8 | PackedIntegerBinaryOperation::WrappingSubI16x8 | PackedIntegerBinaryOperation::ShuffleI16x8 { .. } | PackedIntegerBinaryOperation::WrappingAddU8x16 | PackedIntegerBinaryOperation::MinI16x8 | PackedIntegerBinaryOperation::CmpGtI16x8 | PackedIntegerBinaryOperation::BitAndI16x8 | PackedIntegerBinaryOperation::BitAndNotI16x8 | PackedIntegerBinaryOperation::WrappingAddU32x4 | PackedIntegerBinaryOperation::UdotU8x16ToU32x4 | PackedIntegerBinaryOperation::BitXorU64x2 | PackedIntegerBinaryOperation::ClmulStepU64x2 | PackedIntegerBinaryOperation::AbsDiffI16x8 | PackedIntegerBinaryOperation::WrappingMulI16x8 | PackedIntegerBinaryOperation::ShuffleBytesU8x16 | PackedIntegerBinaryOperation::BitOrU8x16 | PackedIntegerBinaryOperation::WrappingAddI32x4 | PackedIntegerBinaryOperation::WrappingMulI32x4 | PackedIntegerBinaryOperation::WrappingSubI32x4 | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating | PackedIntegerBinaryOperation::ConcatU8x8 | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating | PackedIntegerBinaryOperation::CmpEqU8x16 | PackedIntegerBinaryOperation::CmpGtI8x16 | PackedIntegerBinaryOperation::BitAndU8x16 | PackedIntegerBinaryOperation::BitAndU32x4 | PackedIntegerBinaryOperation::BitAndNotU32x4 | PackedIntegerBinaryOperation::BitXorU32x4 | PackedIntegerBinaryOperation::BitOrU32x4 | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 | PackedIntegerBinaryOperation::WrappingSubU8x16 | PackedIntegerBinaryOperation::MinU8x16 | PackedIntegerBinaryOperation::MaxU8x16 | PackedIntegerBinaryOperation::CmpEqU32x4 | PackedIntegerBinaryOperation::CmpGtI32x4 | PackedIntegerBinaryOperation::MulHighI16x8 | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 | PackedIntegerBinaryOperation::WrappingAddU64x2 | PackedIntegerBinaryOperation::WrappingSubU64x2 | PackedIntegerBinaryOperation::MaxI16x8 | PackedIntegerBinaryOperation::CmpEqI16x8 | PackedIntegerBinaryOperation::WrappingSubU32x4 | PackedIntegerBinaryOperation::SaturatingAddU8x16 | PackedIntegerBinaryOperation::SaturatingSubU8x16 | PackedIntegerBinaryOperation::SaturatingAddI8x16 | PackedIntegerBinaryOperation::SaturatingSubI8x16 | PackedIntegerBinaryOperation::SaturatingAddI16x8 | PackedIntegerBinaryOperation::SaturatingSubI16x8 | PackedIntegerBinaryOperation::SaturatingAddU16x8 | PackedIntegerBinaryOperation::SaturatingSubU16x8 | PackedIntegerBinaryOperation::MinI8x16 | PackedIntegerBinaryOperation::MaxI8x16 | PackedIntegerBinaryOperation::MinU16x8 | PackedIntegerBinaryOperation::MaxU16x8 | PackedIntegerBinaryOperation::MinI32x4 | PackedIntegerBinaryOperation::MaxI32x4 | PackedIntegerBinaryOperation::MinU32x4 | PackedIntegerBinaryOperation::MaxU32x4 | PackedIntegerBinaryOperation::AvgU8x16 | PackedIntegerBinaryOperation::AvgU8x8 | PackedIntegerBinaryOperation::AvgU16x8 | PackedIntegerBinaryOperation::MulHighU16x8 | PackedIntegerBinaryOperation::MulAddWordsToI32x4 | PackedIntegerBinaryOperation::CmpEqU64x2 | PackedIntegerBinaryOperation::CmpGtI64x2 | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. } | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 | PackedIntegerBinaryOperation::BitAndI32x4 | PackedIntegerBinaryOperation::BitAndNotI32x4 | PackedIntegerBinaryOperation::BitOrI32x4 | PackedIntegerBinaryOperation::BitXorI32x4 | PackedIntegerBinaryOperation::BitOrI16x8 | PackedIntegerBinaryOperation::BitXorI16x8 | PackedIntegerBinaryOperation::BitAndU16x8 | PackedIntegerBinaryOperation::BitAndNotU16x8 | PackedIntegerBinaryOperation::BitOrU16x8 | PackedIntegerBinaryOperation::BitXorU16x8 | PackedIntegerBinaryOperation::BitAndI8x16 | PackedIntegerBinaryOperation::BitAndNotI8x16 | PackedIntegerBinaryOperation::BitOrI8x16 | PackedIntegerBinaryOperation::BitXorI8x16 | PackedIntegerBinaryOperation::BitAndNotU8x16 | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 | PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 | PackedIntegerBinaryOperation::WrappingAddI32x8 | PackedIntegerBinaryOperation::WrappingSubI32x8 | PackedIntegerBinaryOperation::WrappingMulI32x8 | PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating | PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating | PackedIntegerBinaryOperation::WrappingAddU8x32 | PackedIntegerBinaryOperation::WrappingSubU8x32 | PackedIntegerBinaryOperation::SaturatingAddU8x32 | PackedIntegerBinaryOperation::WrappingAddU16x16 | PackedIntegerBinaryOperation::WrappingSubU16x16 | PackedIntegerBinaryOperation::WrappingMulU16x16 | PackedIntegerBinaryOperation::SaturatingAddU16x16 | PackedIntegerBinaryOperation::SaturatingSubU16x16 | PackedIntegerBinaryOperation::MinU16x16 | PackedIntegerBinaryOperation::MaxU16x16 | PackedIntegerBinaryOperation::CmpEqU16x16 | PackedIntegerBinaryOperation::BitAndU16x16 | PackedIntegerBinaryOperation::BitOrU16x16 | PackedIntegerBinaryOperation::BitXorU16x16 | PackedIntegerBinaryOperation::WrappingAddI64x4 | PackedIntegerBinaryOperation::WrappingSubI64x4 | PackedIntegerBinaryOperation::CmpEqI64x4 | PackedIntegerBinaryOperation::CmpGtI64x4 | PackedIntegerBinaryOperation::BitAndI64x4 | PackedIntegerBinaryOperation::BitOrI64x4 | PackedIntegerBinaryOperation::BitXorI64x4 | PackedIntegerBinaryOperation::WrappingAddU16x32 | PackedIntegerBinaryOperation::WrappingSubU16x32 | PackedIntegerBinaryOperation::WrappingMulU16x32 | PackedIntegerBinaryOperation::SaturatingAddU16x32 | PackedIntegerBinaryOperation::SaturatingSubU16x32 | PackedIntegerBinaryOperation::MinU16x32 | PackedIntegerBinaryOperation::MaxU16x32 | PackedIntegerBinaryOperation::BitAndU16x32 | PackedIntegerBinaryOperation::BitOrU16x32 | PackedIntegerBinaryOperation::BitXorU16x32 | PackedIntegerBinaryOperation::WrappingAddI64x8 | PackedIntegerBinaryOperation::WrappingSubI64x8 | PackedIntegerBinaryOperation::BitAndI64x8 | PackedIntegerBinaryOperation::BitOrI64x8 | PackedIntegerBinaryOperation::BitXorI64x8 | PackedIntegerBinaryOperation::WrappingAddI8x64 | PackedIntegerBinaryOperation::WrappingSubI8x64 | PackedIntegerBinaryOperation::SaturatingAddI8x64 | PackedIntegerBinaryOperation::SaturatingSubI8x64 | PackedIntegerBinaryOperation::MinI8x64 | PackedIntegerBinaryOperation::MaxI8x64 | PackedIntegerBinaryOperation::BitAndI8x64 | PackedIntegerBinaryOperation::BitOrI8x64 | PackedIntegerBinaryOperation::BitXorI8x64 | PackedIntegerBinaryOperation::SaturatingAddI8x32 | PackedIntegerBinaryOperation::SaturatingSubI8x32 | PackedIntegerBinaryOperation::MinI8x32 | PackedIntegerBinaryOperation::MaxI8x32 | PackedIntegerBinaryOperation::CmpGtI8x32 | PackedIntegerBinaryOperation::BitAndNotU8x32 | PackedIntegerBinaryOperation::SaturatingSubU8x32 | PackedIntegerBinaryOperation::BitXorU8x32 | PackedIntegerBinaryOperation::BitAndU8x32 | PackedIntegerBinaryOperation::BitOrU8x32 | PackedIntegerBinaryOperation::MinU8x32 | PackedIntegerBinaryOperation::ShuffleBytesU8x32 | PackedIntegerBinaryOperation::MaxU8x32 | PackedIntegerBinaryOperation::EqualU8x32 | PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16 | PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating | PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 | PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating | PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 | PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32 | PackedIntegerBinaryOperation::CmpGeU16x8 | PackedIntegerBinaryOperation::CmpGtU16x8 | PackedIntegerBinaryOperation::SubHalvingU16x8 | PackedIntegerBinaryOperation::ShiftLanesI16x8 | PackedIntegerBinaryOperation::ShiftLanesU16x8 | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8 | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 | PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32 | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32 | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 | PackedIntegerBinaryOperation::MinI32x8 | PackedIntegerBinaryOperation::MaxI32x8 | PackedIntegerBinaryOperation::BitAndI32x8 | PackedIntegerBinaryOperation::BitOrI32x8 | PackedIntegerBinaryOperation::PermuteVarI32x8 | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16 | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8 | PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. } | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. } | PackedIntegerBinaryOperation::UnpackLowBytesU8x16 | PackedIntegerBinaryOperation::UnpackHighBytesU8x16 | PackedIntegerBinaryOperation::UnpackLowWordsU8x16 | PackedIntegerBinaryOperation::UnpackHighWordsU8x16 | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => unreachable!(),
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                (0..8)
                    .map(|k| {
                        let p0 =
                            i32::from(l[2 * k] as i16).wrapping_mul(i32::from(r[2 * k] as i16));
                        let p1 = i32::from(l[2 * k + 1] as i16)
                            .wrapping_mul(i32::from(r[2 * k + 1] as i16));
                        let v = p0.wrapping_add(p1);
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, right_check)?;
                (0..8)
                    .map(|k| {
                        let sum = i32::from(l[2 * k] as u8) * i32::from(r[2 * k] as i8)
                            + i32::from(l[2 * k + 1] as u8) * i32::from(r[2 * k + 1] as i8);
                        let v = sum.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [i64; 32] = self.packed_input_i64_lanes(right, right_check)?;
                (0..16)
                    .map(|k| {
                        let sum = i32::from(l[2 * k] as u8) * i32::from(r[2 * k] as i8)
                            + i32::from(l[2 * k + 1] as u8) * i32::from(r[2 * k + 1] as i8);
                        let v = sum.clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::AlignRightBytesU8x32 { count: c @ 0..=15 } => {
                let high: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let low: [u64; 32] = self.packed_input_u64_lanes(right, input_check)?;
                let count = usize::from(c);
                (0..32)
                    .map(|lane| {
                        let base = lane & !15;
                        let idx = (lane & 15) + count;
                        let byte = if idx < 16 {
                            low[base + idx] as u8
                        } else {
                            high[base + idx - 16] as u8
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(byte)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. } => {
                return Err(malformed());
            }
            PackedIntegerBinaryOperation::Permute2x128I16x16 { imm } => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                let s0 = imm & 0x0f;
                let s1 = (imm >> 4) & 0x0f;
                let pick = |sel: u8, i: usize| -> i16 {
                    if (sel & 8) != 0 {
                        0
                    } else {
                        match sel & 3 {
                            0 => l[i] as i16,
                            1 => l[8 + i] as i16,
                            2 => r[i] as i16,
                            _ => r[8 + i] as i16,
                        }
                    }
                };
                (0..16)
                    .map(|lane| {
                        let v = if lane < 8 {
                            pick(s0, lane)
                        } else {
                            pick(s1, lane - 8)
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::WrappingAddI32x8
            | PackedIntegerBinaryOperation::WrappingSubI32x8
            | PackedIntegerBinaryOperation::WrappingMulI32x8
            | PackedIntegerBinaryOperation::MinI32x8
            | PackedIntegerBinaryOperation::MaxI32x8
            | PackedIntegerBinaryOperation::BitAndI32x8
            | PackedIntegerBinaryOperation::BitOrI32x8 => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                (0..8)
                    .map(|i| {
                        let a = l[i] as i32;
                        let b = r[i] as i32;
                        let v = match op {
                            PackedIntegerBinaryOperation::WrappingAddI32x8 => a.wrapping_add(b),
                            PackedIntegerBinaryOperation::WrappingSubI32x8 => a.wrapping_sub(b),
                            PackedIntegerBinaryOperation::WrappingMulI32x8 => a.wrapping_mul(b),
                            PackedIntegerBinaryOperation::MinI32x8 => a.min(b),
                            PackedIntegerBinaryOperation::MaxI32x8 => a.max(b),
                            PackedIntegerBinaryOperation::BitAndI32x8 => a & b,
                            PackedIntegerBinaryOperation::BitOrI32x8 => a | b,
                            PackedIntegerBinaryOperation::WrappingAddI16x8 | PackedIntegerBinaryOperation::WrappingSubI16x8 | PackedIntegerBinaryOperation::ShuffleI16x8 { .. } | PackedIntegerBinaryOperation::WrappingAddU8x16 | PackedIntegerBinaryOperation::MinI16x8 | PackedIntegerBinaryOperation::CmpGtI16x8 | PackedIntegerBinaryOperation::BitAndI16x8 | PackedIntegerBinaryOperation::BitAndNotI16x8 | PackedIntegerBinaryOperation::WrappingAddU32x4 | PackedIntegerBinaryOperation::UdotU8x16ToU32x4 | PackedIntegerBinaryOperation::BitXorU64x2 | PackedIntegerBinaryOperation::ClmulStepU64x2 | PackedIntegerBinaryOperation::AbsDiffI16x8 | PackedIntegerBinaryOperation::WrappingMulI16x8 | PackedIntegerBinaryOperation::ShuffleBytesU8x16 | PackedIntegerBinaryOperation::BitOrU8x16 | PackedIntegerBinaryOperation::WrappingAddI32x4 | PackedIntegerBinaryOperation::WrappingMulI32x4 | PackedIntegerBinaryOperation::WrappingSubI32x4 | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating | PackedIntegerBinaryOperation::ConcatU8x8 | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating | PackedIntegerBinaryOperation::CmpEqU8x16 | PackedIntegerBinaryOperation::CmpGtI8x16 | PackedIntegerBinaryOperation::BitAndU8x16 | PackedIntegerBinaryOperation::BitAndU32x4 | PackedIntegerBinaryOperation::BitAndNotU32x4 | PackedIntegerBinaryOperation::BitXorU32x4 | PackedIntegerBinaryOperation::BitOrU32x4 | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 | PackedIntegerBinaryOperation::WrappingSubU8x16 | PackedIntegerBinaryOperation::MinU8x16 | PackedIntegerBinaryOperation::MaxU8x16 | PackedIntegerBinaryOperation::CmpEqU32x4 | PackedIntegerBinaryOperation::CmpGtI32x4 | PackedIntegerBinaryOperation::MulHighI16x8 | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 | PackedIntegerBinaryOperation::WrappingAddU64x2 | PackedIntegerBinaryOperation::WrappingSubU64x2 | PackedIntegerBinaryOperation::MaxI16x8 | PackedIntegerBinaryOperation::CmpEqI16x8 | PackedIntegerBinaryOperation::WrappingSubU32x4 | PackedIntegerBinaryOperation::SaturatingAddU8x16 | PackedIntegerBinaryOperation::SaturatingSubU8x16 | PackedIntegerBinaryOperation::SaturatingAddI8x16 | PackedIntegerBinaryOperation::SaturatingSubI8x16 | PackedIntegerBinaryOperation::SaturatingAddI16x8 | PackedIntegerBinaryOperation::SaturatingSubI16x8 | PackedIntegerBinaryOperation::SaturatingAddU16x8 | PackedIntegerBinaryOperation::SaturatingSubU16x8 | PackedIntegerBinaryOperation::MinI8x16 | PackedIntegerBinaryOperation::MaxI8x16 | PackedIntegerBinaryOperation::MinU16x8 | PackedIntegerBinaryOperation::MaxU16x8 | PackedIntegerBinaryOperation::MinI32x4 | PackedIntegerBinaryOperation::MaxI32x4 | PackedIntegerBinaryOperation::MinU32x4 | PackedIntegerBinaryOperation::MaxU32x4 | PackedIntegerBinaryOperation::AvgU8x16 | PackedIntegerBinaryOperation::AvgU8x8 | PackedIntegerBinaryOperation::AvgU16x8 | PackedIntegerBinaryOperation::MulHighU16x8 | PackedIntegerBinaryOperation::MulAddWordsToI32x4 | PackedIntegerBinaryOperation::CmpEqU64x2 | PackedIntegerBinaryOperation::CmpGtI64x2 | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. } | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 | PackedIntegerBinaryOperation::BitAndI32x4 | PackedIntegerBinaryOperation::BitAndNotI32x4 | PackedIntegerBinaryOperation::BitOrI32x4 | PackedIntegerBinaryOperation::BitXorI32x4 | PackedIntegerBinaryOperation::BitOrI16x8 | PackedIntegerBinaryOperation::BitXorI16x8 | PackedIntegerBinaryOperation::BitAndU16x8 | PackedIntegerBinaryOperation::BitAndNotU16x8 | PackedIntegerBinaryOperation::BitOrU16x8 | PackedIntegerBinaryOperation::BitXorU16x8 | PackedIntegerBinaryOperation::BitAndI8x16 | PackedIntegerBinaryOperation::BitAndNotI8x16 | PackedIntegerBinaryOperation::BitOrI8x16 | PackedIntegerBinaryOperation::BitXorI8x16 | PackedIntegerBinaryOperation::BitAndNotU8x16 | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 | PackedIntegerBinaryOperation::WrappingAddI16x16 | PackedIntegerBinaryOperation::WrappingSubI16x16 | PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 | PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating | PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating | PackedIntegerBinaryOperation::WrappingAddU8x32 | PackedIntegerBinaryOperation::WrappingSubU8x32 | PackedIntegerBinaryOperation::SaturatingAddU8x32 | PackedIntegerBinaryOperation::WrappingAddU16x16 | PackedIntegerBinaryOperation::WrappingSubU16x16 | PackedIntegerBinaryOperation::WrappingMulU16x16 | PackedIntegerBinaryOperation::SaturatingAddU16x16 | PackedIntegerBinaryOperation::SaturatingSubU16x16 | PackedIntegerBinaryOperation::MinU16x16 | PackedIntegerBinaryOperation::MaxU16x16 | PackedIntegerBinaryOperation::CmpEqU16x16 | PackedIntegerBinaryOperation::BitAndU16x16 | PackedIntegerBinaryOperation::BitOrU16x16 | PackedIntegerBinaryOperation::BitXorU16x16 | PackedIntegerBinaryOperation::WrappingAddI64x4 | PackedIntegerBinaryOperation::WrappingSubI64x4 | PackedIntegerBinaryOperation::CmpEqI64x4 | PackedIntegerBinaryOperation::CmpGtI64x4 | PackedIntegerBinaryOperation::BitAndI64x4 | PackedIntegerBinaryOperation::BitOrI64x4 | PackedIntegerBinaryOperation::BitXorI64x4 | PackedIntegerBinaryOperation::WrappingAddU16x32 | PackedIntegerBinaryOperation::WrappingSubU16x32 | PackedIntegerBinaryOperation::WrappingMulU16x32 | PackedIntegerBinaryOperation::SaturatingAddU16x32 | PackedIntegerBinaryOperation::SaturatingSubU16x32 | PackedIntegerBinaryOperation::MinU16x32 | PackedIntegerBinaryOperation::MaxU16x32 | PackedIntegerBinaryOperation::BitAndU16x32 | PackedIntegerBinaryOperation::BitOrU16x32 | PackedIntegerBinaryOperation::BitXorU16x32 | PackedIntegerBinaryOperation::WrappingAddI64x8 | PackedIntegerBinaryOperation::WrappingSubI64x8 | PackedIntegerBinaryOperation::BitAndI64x8 | PackedIntegerBinaryOperation::BitOrI64x8 | PackedIntegerBinaryOperation::BitXorI64x8 | PackedIntegerBinaryOperation::WrappingAddI8x64 | PackedIntegerBinaryOperation::WrappingSubI8x64 | PackedIntegerBinaryOperation::SaturatingAddI8x64 | PackedIntegerBinaryOperation::SaturatingSubI8x64 | PackedIntegerBinaryOperation::MinI8x64 | PackedIntegerBinaryOperation::MaxI8x64 | PackedIntegerBinaryOperation::BitAndI8x64 | PackedIntegerBinaryOperation::BitOrI8x64 | PackedIntegerBinaryOperation::BitXorI8x64 | PackedIntegerBinaryOperation::SaturatingAddI8x32 | PackedIntegerBinaryOperation::SaturatingSubI8x32 | PackedIntegerBinaryOperation::MinI8x32 | PackedIntegerBinaryOperation::MaxI8x32 | PackedIntegerBinaryOperation::CmpGtI8x32 | PackedIntegerBinaryOperation::BitAndNotU8x32 | PackedIntegerBinaryOperation::SaturatingSubU8x32 | PackedIntegerBinaryOperation::BitXorU8x32 | PackedIntegerBinaryOperation::BitAndU8x32 | PackedIntegerBinaryOperation::BitOrU8x32 | PackedIntegerBinaryOperation::MinU8x32 | PackedIntegerBinaryOperation::ShuffleBytesU8x32 | PackedIntegerBinaryOperation::MaxU8x32 | PackedIntegerBinaryOperation::EqualU8x32 | PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16 | PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating | PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 | PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating | PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 | PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32 | PackedIntegerBinaryOperation::CmpGeU16x8 | PackedIntegerBinaryOperation::CmpGtU16x8 | PackedIntegerBinaryOperation::SubHalvingU16x8 | PackedIntegerBinaryOperation::ShiftLanesI16x8 | PackedIntegerBinaryOperation::ShiftLanesU16x8 | PackedIntegerBinaryOperation::WrappingMulI16x16 | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16 | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8 | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 | PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32 | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32 | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 | PackedIntegerBinaryOperation::PermuteVarI32x8 | PackedIntegerBinaryOperation::MinI16x16 | PackedIntegerBinaryOperation::MaxI16x16 | PackedIntegerBinaryOperation::BitOrI16x16 | PackedIntegerBinaryOperation::CmpGtI16x16 | PackedIntegerBinaryOperation::BitAndI16x16 | PackedIntegerBinaryOperation::BitAndNotI16x16 | PackedIntegerBinaryOperation::AbsDiffI16x16 | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16 | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8 | PackedIntegerBinaryOperation::MulHighI16x16 | PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. } | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. } | PackedIntegerBinaryOperation::UnpackLowBytesU8x16 | PackedIntegerBinaryOperation::UnpackHighBytesU8x16 | PackedIntegerBinaryOperation::UnpackLowWordsU8x16 | PackedIntegerBinaryOperation::UnpackHighWordsU8x16 | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => unreachable!(),
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::PermuteVarI32x8 => {
                let values: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let indices: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                (0..8)
                    .map(|i| {
                        let idx = ((indices[i] as i32 as u32) & 7) as usize;
                        let v = values[idx] as i32;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                l.into_iter()
                    .chain(r)
                    .map(|raw| {
                        let v = (raw as i32).clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                l.into_iter()
                    .chain(r)
                    .map(|raw| {
                        let v = (raw as i16).clamp(0, 255) as u8;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::WrappingAddU16x32 => map_u16x32(u16::wrapping_add)?,
            PackedIntegerBinaryOperation::WrappingSubU16x32 => map_u16x32(u16::wrapping_sub)?,
            PackedIntegerBinaryOperation::WrappingMulU16x32 => map_u16x32(u16::wrapping_mul)?,
            PackedIntegerBinaryOperation::SaturatingAddU16x32 => map_u16x32(u16::saturating_add)?,
            PackedIntegerBinaryOperation::SaturatingSubU16x32 => map_u16x32(u16::saturating_sub)?,
            PackedIntegerBinaryOperation::MinU16x32 => map_u16x32(u16::min)?,
            PackedIntegerBinaryOperation::MaxU16x32 => map_u16x32(u16::max)?,
            PackedIntegerBinaryOperation::BitAndU16x32 => map_u16x32(|left, right| left & right)?,
            PackedIntegerBinaryOperation::BitOrU16x32 => map_u16x32(|left, right| left | right)?,
            PackedIntegerBinaryOperation::BitXorU16x32 => map_u16x32(|left, right| left ^ right)?,
            PackedIntegerBinaryOperation::WrappingAddI64x8 => map_i64x8(i64::wrapping_add)?,
            PackedIntegerBinaryOperation::WrappingSubI64x8 => map_i64x8(i64::wrapping_sub)?,
            PackedIntegerBinaryOperation::BitAndI64x8 => map_i64x8(|left, right| left & right)?,
            PackedIntegerBinaryOperation::BitOrI64x8 => map_i64x8(|left, right| left | right)?,
            PackedIntegerBinaryOperation::BitXorI64x8 => map_i64x8(|left, right| left ^ right)?,
            PackedIntegerBinaryOperation::WrappingAddI8x64 => map_i8x64(i8::wrapping_add)?,
            PackedIntegerBinaryOperation::WrappingSubI8x64 => map_i8x64(i8::wrapping_sub)?,
            PackedIntegerBinaryOperation::SaturatingAddI8x64 => map_i8x64(i8::saturating_add)?,
            PackedIntegerBinaryOperation::SaturatingSubI8x64 => map_i8x64(i8::saturating_sub)?,
            PackedIntegerBinaryOperation::MinI8x64 => map_i8x64(i8::min)?,
            PackedIntegerBinaryOperation::MaxI8x64 => map_i8x64(i8::max)?,
            PackedIntegerBinaryOperation::BitAndI8x64 => map_i8x64(|left, right| left & right)?,
            PackedIntegerBinaryOperation::BitOrI8x64 => map_i8x64(|left, right| left | right)?,
            PackedIntegerBinaryOperation::BitXorI8x64 => map_i8x64(|left, right| left ^ right)?,
            PackedIntegerBinaryOperation::WrappingAddU16x16 => map_words(u16::wrapping_add)?,
            PackedIntegerBinaryOperation::WrappingSubU16x16 => map_words(u16::wrapping_sub)?,
            PackedIntegerBinaryOperation::WrappingMulU16x16 => map_words(u16::wrapping_mul)?,
            PackedIntegerBinaryOperation::SaturatingAddU16x16 => map_words(u16::saturating_add)?,
            PackedIntegerBinaryOperation::SaturatingSubU16x16 => map_words(u16::saturating_sub)?,
            PackedIntegerBinaryOperation::MinU16x16 => map_words(u16::min)?,
            PackedIntegerBinaryOperation::MaxU16x16 => map_words(u16::max)?,
            PackedIntegerBinaryOperation::CmpEqU16x16 => {
                map_words(|left, right| u16::from(left == right).wrapping_neg())?
            }
            PackedIntegerBinaryOperation::BitAndU16x16 => map_words(|left, right| left & right)?,
            PackedIntegerBinaryOperation::BitOrU16x16 => map_words(|left, right| left | right)?,
            PackedIntegerBinaryOperation::BitXorU16x16 => map_words(|left, right| left ^ right)?,
            PackedIntegerBinaryOperation::WrappingAddI64x4 => map_qwords(|left, right| {
                IntegerValue::Signed(i128::from(left.wrapping_add(right)))
            })?,
            PackedIntegerBinaryOperation::WrappingSubI64x4 => map_qwords(|left, right| {
                IntegerValue::Signed(i128::from(left.wrapping_sub(right)))
            })?,
            PackedIntegerBinaryOperation::CmpEqI64x4 => map_qwords(|left, right| {
                IntegerValue::Unsigned(u128::from(u64::from(left == right).wrapping_neg()))
            })?,
            PackedIntegerBinaryOperation::CmpGtI64x4 => map_qwords(|left, right| {
                IntegerValue::Unsigned(u128::from(u64::from(left > right).wrapping_neg()))
            })?,
            PackedIntegerBinaryOperation::BitAndI64x4 => {
                map_qwords(|left, right| IntegerValue::Signed(i128::from(left & right)))?
            }
            PackedIntegerBinaryOperation::BitOrI64x4 => {
                map_qwords(|left, right| IntegerValue::Signed(i128::from(left | right)))?
            }
            PackedIntegerBinaryOperation::BitXorI64x4 => {
                map_qwords(|left, right| IntegerValue::Signed(i128::from(left ^ right)))?
            }
            PackedIntegerBinaryOperation::WrappingAddU8x32
            | PackedIntegerBinaryOperation::WrappingSubU8x32
            | PackedIntegerBinaryOperation::SaturatingAddU8x32
            | PackedIntegerBinaryOperation::SaturatingAddI8x32
            | PackedIntegerBinaryOperation::SaturatingSubI8x32
            | PackedIntegerBinaryOperation::MinI8x32
            | PackedIntegerBinaryOperation::MaxI8x32
            | PackedIntegerBinaryOperation::CmpGtI8x32
            | PackedIntegerBinaryOperation::BitAndNotU8x32
            | PackedIntegerBinaryOperation::SaturatingSubU8x32
            | PackedIntegerBinaryOperation::BitXorU8x32
            | PackedIntegerBinaryOperation::BitAndU8x32
            | PackedIntegerBinaryOperation::BitOrU8x32
            | PackedIntegerBinaryOperation::MinU8x32
            | PackedIntegerBinaryOperation::ShuffleBytesU8x32
            | PackedIntegerBinaryOperation::MaxU8x32
            | PackedIntegerBinaryOperation::EqualU8x32 => {
                let l: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 32] = self.packed_input_u64_lanes(right, input_check)?;
                (0..32)
                    .map(|i| {
                        let a = l[i] as u8;
                        let b = r[i] as u8;
                        let v = match op {
                            PackedIntegerBinaryOperation::WrappingAddU8x32 => a.wrapping_add(b),
                            PackedIntegerBinaryOperation::WrappingSubU8x32 => a.wrapping_sub(b),
                            PackedIntegerBinaryOperation::SaturatingAddU8x32 => a.saturating_add(b),
                            PackedIntegerBinaryOperation::SaturatingAddI8x32 => (a as i8).saturating_add(b as i8) as u8,
                            PackedIntegerBinaryOperation::SaturatingSubI8x32 => (a as i8).saturating_sub(b as i8) as u8,
                            PackedIntegerBinaryOperation::MinI8x32 => (a as i8).min(b as i8) as u8,
                            PackedIntegerBinaryOperation::MaxI8x32 => (a as i8).max(b as i8) as u8,
                            PackedIntegerBinaryOperation::CmpGtI8x32 => u8::from((a as i8) > (b as i8)).wrapping_neg(),
                            PackedIntegerBinaryOperation::BitAndNotU8x32 => !a & b,
                            PackedIntegerBinaryOperation::SaturatingSubU8x32 => a.saturating_sub(b),
                            PackedIntegerBinaryOperation::BitXorU8x32 => a ^ b,
                            PackedIntegerBinaryOperation::BitAndU8x32 => a & b,
                            PackedIntegerBinaryOperation::BitOrU8x32 => a | b,
                            PackedIntegerBinaryOperation::MinU8x32 => a.min(b),
                            PackedIntegerBinaryOperation::ShuffleBytesU8x32 => {
                                if b & 0x80 == 0 {
                                    l[(i & !15) | usize::from(b & 15)] as u8
                                } else {
                                    0
                                }
                            }
                            PackedIntegerBinaryOperation::MaxU8x32 => a.max(b),
                            PackedIntegerBinaryOperation::WrappingAddI16x8 | PackedIntegerBinaryOperation::WrappingSubI16x8 | PackedIntegerBinaryOperation::ShuffleI16x8 { .. } | PackedIntegerBinaryOperation::WrappingAddU8x16 | PackedIntegerBinaryOperation::MinI16x8 | PackedIntegerBinaryOperation::CmpGtI16x8 | PackedIntegerBinaryOperation::BitAndI16x8 | PackedIntegerBinaryOperation::BitAndNotI16x8 | PackedIntegerBinaryOperation::WrappingAddU32x4 | PackedIntegerBinaryOperation::UdotU8x16ToU32x4 | PackedIntegerBinaryOperation::BitXorU64x2 | PackedIntegerBinaryOperation::ClmulStepU64x2 | PackedIntegerBinaryOperation::AbsDiffI16x8 | PackedIntegerBinaryOperation::WrappingMulI16x8 | PackedIntegerBinaryOperation::ShuffleBytesU8x16 | PackedIntegerBinaryOperation::BitOrU8x16 | PackedIntegerBinaryOperation::WrappingAddI32x4 | PackedIntegerBinaryOperation::WrappingMulI32x4 | PackedIntegerBinaryOperation::WrappingSubI32x4 | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating | PackedIntegerBinaryOperation::ConcatU8x8 | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating | PackedIntegerBinaryOperation::CmpEqU8x16 | PackedIntegerBinaryOperation::CmpGtI8x16 | PackedIntegerBinaryOperation::BitAndU8x16 | PackedIntegerBinaryOperation::BitAndU32x4 | PackedIntegerBinaryOperation::BitAndNotU32x4 | PackedIntegerBinaryOperation::BitXorU32x4 | PackedIntegerBinaryOperation::BitOrU32x4 | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4 | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4 | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4 | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4 | PackedIntegerBinaryOperation::WrappingSubU8x16 | PackedIntegerBinaryOperation::MinU8x16 | PackedIntegerBinaryOperation::MaxU8x16 | PackedIntegerBinaryOperation::CmpEqU32x4 | PackedIntegerBinaryOperation::CmpGtI32x4 | PackedIntegerBinaryOperation::MulHighI16x8 | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8 | PackedIntegerBinaryOperation::WrappingAddU64x2 | PackedIntegerBinaryOperation::WrappingSubU64x2 | PackedIntegerBinaryOperation::MaxI16x8 | PackedIntegerBinaryOperation::CmpEqI16x8 | PackedIntegerBinaryOperation::WrappingSubU32x4 | PackedIntegerBinaryOperation::SaturatingAddU8x16 | PackedIntegerBinaryOperation::SaturatingSubU8x16 | PackedIntegerBinaryOperation::SaturatingAddI8x16 | PackedIntegerBinaryOperation::SaturatingSubI8x16 | PackedIntegerBinaryOperation::SaturatingAddI16x8 | PackedIntegerBinaryOperation::SaturatingSubI16x8 | PackedIntegerBinaryOperation::SaturatingAddU16x8 | PackedIntegerBinaryOperation::SaturatingSubU16x8 | PackedIntegerBinaryOperation::MinI8x16 | PackedIntegerBinaryOperation::MaxI8x16 | PackedIntegerBinaryOperation::MinU16x8 | PackedIntegerBinaryOperation::MaxU16x8 | PackedIntegerBinaryOperation::MinI32x4 | PackedIntegerBinaryOperation::MaxI32x4 | PackedIntegerBinaryOperation::MinU32x4 | PackedIntegerBinaryOperation::MaxU32x4 | PackedIntegerBinaryOperation::AvgU8x16 | PackedIntegerBinaryOperation::AvgU8x8 | PackedIntegerBinaryOperation::AvgU16x8 | PackedIntegerBinaryOperation::MulHighU16x8 | PackedIntegerBinaryOperation::MulAddWordsToI32x4 | PackedIntegerBinaryOperation::CmpEqU64x2 | PackedIntegerBinaryOperation::CmpGtI64x2 | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. } | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4 | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4 | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4 | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4 | PackedIntegerBinaryOperation::BitAndI32x4 | PackedIntegerBinaryOperation::BitAndNotI32x4 | PackedIntegerBinaryOperation::BitOrI32x4 | PackedIntegerBinaryOperation::BitXorI32x4 | PackedIntegerBinaryOperation::BitOrI16x8 | PackedIntegerBinaryOperation::BitXorI16x8 | PackedIntegerBinaryOperation::BitAndU16x8 | PackedIntegerBinaryOperation::BitAndNotU16x8 | PackedIntegerBinaryOperation::BitOrU16x8 | PackedIntegerBinaryOperation::BitXorU16x8 | PackedIntegerBinaryOperation::BitAndI8x16 | PackedIntegerBinaryOperation::BitAndNotI8x16 | PackedIntegerBinaryOperation::BitOrI8x16 | PackedIntegerBinaryOperation::BitXorI8x16 | PackedIntegerBinaryOperation::BitAndNotU8x16 | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8 | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8 | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8 | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8 | PackedIntegerBinaryOperation::WrappingAddI16x16 | PackedIntegerBinaryOperation::WrappingSubI16x16 | PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8 | PackedIntegerBinaryOperation::WrappingAddI32x8 | PackedIntegerBinaryOperation::WrappingSubI32x8 | PackedIntegerBinaryOperation::WrappingMulI32x8 | PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating | PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating | PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16 | PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating | PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16 | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 | PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating | PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 | PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32 | PackedIntegerBinaryOperation::CmpGeU16x8 | PackedIntegerBinaryOperation::CmpGtU16x8 | PackedIntegerBinaryOperation::SubHalvingU16x8 | PackedIntegerBinaryOperation::ShiftLanesI16x8 | PackedIntegerBinaryOperation::ShiftLanesU16x8 | PackedIntegerBinaryOperation::WrappingMulI16x16 | PackedIntegerBinaryOperation::MulHighRoundScaleI16x16 | PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8 | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 | PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32 | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 | PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32 | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 | PackedIntegerBinaryOperation::MinI32x8 | PackedIntegerBinaryOperation::MaxI32x8 | PackedIntegerBinaryOperation::BitAndI32x8 | PackedIntegerBinaryOperation::BitOrI32x8 | PackedIntegerBinaryOperation::PermuteVarI32x8 | PackedIntegerBinaryOperation::MinI16x16 | PackedIntegerBinaryOperation::MaxI16x16 | PackedIntegerBinaryOperation::BitOrI16x16 | PackedIntegerBinaryOperation::CmpGtI16x16 | PackedIntegerBinaryOperation::BitAndI16x16 | PackedIntegerBinaryOperation::BitAndNotI16x16 | PackedIntegerBinaryOperation::AbsDiffI16x16 | PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16 | PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8 | PackedIntegerBinaryOperation::MulHighI16x16 | PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8 | PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16 | PackedIntegerBinaryOperation::AlignRightBytesU8x32 { .. } | PackedIntegerBinaryOperation::Permute2x128I16x16 { .. } | PackedIntegerBinaryOperation::UnpackLowBytesU8x16 | PackedIntegerBinaryOperation::UnpackHighBytesU8x16 | PackedIntegerBinaryOperation::UnpackLowWordsU8x16 | PackedIntegerBinaryOperation::UnpackHighWordsU8x16 | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16 | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16 | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16 | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => unreachable!(),
                            PackedIntegerBinaryOperation::WrappingAddU16x16 | PackedIntegerBinaryOperation::WrappingSubU16x16 | PackedIntegerBinaryOperation::WrappingMulU16x16 | PackedIntegerBinaryOperation::SaturatingAddU16x16 | PackedIntegerBinaryOperation::SaturatingSubU16x16 | PackedIntegerBinaryOperation::MinU16x16 | PackedIntegerBinaryOperation::MaxU16x16 | PackedIntegerBinaryOperation::CmpEqU16x16 | PackedIntegerBinaryOperation::BitAndU16x16 | PackedIntegerBinaryOperation::BitOrU16x16 | PackedIntegerBinaryOperation::BitXorU16x16 | PackedIntegerBinaryOperation::WrappingAddI64x4 | PackedIntegerBinaryOperation::WrappingSubI64x4 | PackedIntegerBinaryOperation::CmpEqI64x4 | PackedIntegerBinaryOperation::CmpGtI64x4 | PackedIntegerBinaryOperation::BitAndI64x4 | PackedIntegerBinaryOperation::BitOrI64x4 | PackedIntegerBinaryOperation::BitXorI64x4 | PackedIntegerBinaryOperation::WrappingAddU16x32 | PackedIntegerBinaryOperation::WrappingSubU16x32 | PackedIntegerBinaryOperation::WrappingMulU16x32 | PackedIntegerBinaryOperation::SaturatingAddU16x32 | PackedIntegerBinaryOperation::SaturatingSubU16x32 | PackedIntegerBinaryOperation::MinU16x32 | PackedIntegerBinaryOperation::MaxU16x32 | PackedIntegerBinaryOperation::BitAndU16x32 | PackedIntegerBinaryOperation::BitOrU16x32 | PackedIntegerBinaryOperation::BitXorU16x32 | PackedIntegerBinaryOperation::WrappingAddI64x8 | PackedIntegerBinaryOperation::WrappingSubI64x8 | PackedIntegerBinaryOperation::BitAndI64x8 | PackedIntegerBinaryOperation::BitOrI64x8 | PackedIntegerBinaryOperation::BitXorI64x8 | PackedIntegerBinaryOperation::WrappingAddI8x64 | PackedIntegerBinaryOperation::WrappingSubI8x64 | PackedIntegerBinaryOperation::SaturatingAddI8x64 | PackedIntegerBinaryOperation::SaturatingSubI8x64 | PackedIntegerBinaryOperation::MinI8x64 | PackedIntegerBinaryOperation::MaxI8x64 | PackedIntegerBinaryOperation::BitAndI8x64 | PackedIntegerBinaryOperation::BitOrI8x64 | PackedIntegerBinaryOperation::BitXorI8x64 => unreachable!(),
                            PackedIntegerBinaryOperation::EqualU8x32 => {
                                if a == b {
                                    0xFF
                                } else {
                                    0
                                }
                            }
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
            | PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                let start = if matches!(
                    op,
                    PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16
                ) {
                    0usize
                } else {
                    4usize
                };
                let mut out = Vec::with_capacity(16);
                for half in [0usize, 8usize] {
                    for k in start..(start + 4) {
                        for raw in [l[half + k], r[half + k]] {
                            out.push(TerminalScalarValue::Integer {
                                scalar_type: result_int,
                                value: IntegerValue::Signed(i128::from(raw as i16)),
                            });
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8
            | PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8 => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                let start = if matches!(
                    op,
                    PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8
                ) {
                    0usize
                } else {
                    2usize
                };
                let mut out = Vec::with_capacity(8);
                for half in [0usize, 4usize] {
                    for k in start..(start + 2) {
                        for raw in [l[half + k], r[half + k]] {
                            out.push(TerminalScalarValue::Integer {
                                scalar_type: result_int,
                                value: IntegerValue::Signed(i128::from(raw as i32)),
                            });
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32
            | PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32 => {
                let l: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 32] = self.packed_input_u64_lanes(right, input_check)?;
                let start =
                    if matches!(op, PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32) {
                        0usize
                    } else {
                        8usize
                    };
                let mut out = Vec::with_capacity(32);
                for half in [0usize, 16usize] {
                    for k in start..(start + 8) {
                        for raw in [l[half + k], r[half + k]] {
                            out.push(TerminalScalarValue::Integer {
                                scalar_type: result_int,
                                value: IntegerValue::Unsigned(u128::from(raw & 0xff)),
                            });
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32
            | PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32 => {
                let l: [u64; 32] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 32] = self.packed_input_u64_lanes(right, input_check)?;
                let start =
                    if matches!(op, PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32) {
                        0usize
                    } else {
                        8usize
                    };
                let mut out = Vec::with_capacity(32);
                for half in [0usize, 16usize] {
                    for k in (start..(start + 8)).step_by(2) {
                        for raw in [l[half + k], l[half + k + 1], r[half + k], r[half + k + 1]] {
                            out.push(TerminalScalarValue::Integer {
                                scalar_type: result_int,
                                value: IntegerValue::Unsigned(u128::from(raw & 0xff)),
                            });
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, input_check)?;
                l[0..4]
                    .iter()
                    .chain(r[0..4].iter())
                    .chain(l[4..8].iter())
                    .chain(r[4..8].iter())
                    .map(|&raw| {
                        let v = (raw as i32).clamp(i32::from(i16::MIN), i32::from(i16::MAX)) as i16;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
            | PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                let start = if matches!(
                    op,
                    PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16
                ) {
                    0usize
                } else {
                    4usize
                };
                let mut out = Vec::with_capacity(16);
                for half in [0usize, 8usize] {
                    for pair in [start, start + 2] {
                        for src in [&l, &r] {
                            for raw in [src[half + pair], src[half + pair + 1]] {
                                out.push(TerminalScalarValue::Integer {
                                    scalar_type: result_int,
                                    value: IntegerValue::Signed(i128::from(raw as i16)),
                                });
                            }
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16
            | PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16 => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                let start = if matches!(
                    op,
                    PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16
                ) {
                    0usize
                } else {
                    4usize
                };
                let mut out = Vec::with_capacity(16);
                for half in [0usize, 8usize] {
                    for src in [&l, &r] {
                        for &raw in &src[(half + start)..(half + start + 4)] {
                            out.push(TerminalScalarValue::Integer {
                                scalar_type: result_int,
                                value: IntegerValue::Signed(i128::from(raw as i16)),
                            });
                        }
                    }
                }
                out
            }
            PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating => {
                let l: [i64; 16] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 16] = self.packed_input_i64_lanes(right, input_check)?;
                l[0..8]
                    .iter()
                    .chain(r[0..8].iter())
                    .chain(l[8..16].iter())
                    .chain(r[8..16].iter())
                    .map(|&raw| {
                        let v = (raw as i16).clamp(0, 255) as u8;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(v)),
                        }
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [i64; 4] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 4] = self.packed_input_i64_lanes(right, right_check)?;
                l.iter()
                    .chain(l.iter())
                    .chain(r.iter())
                    .chain(r.iter())
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(raw as i16)),
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [u64; 16] = self.packed_input_u64_lanes(left, input_check)?;
                let r: [u64; 16] = self.packed_input_u64_lanes(right, right_check)?;
                l.iter()
                    .chain(r.iter())
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(raw as u8)),
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [i64; 8] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, right_check)?;
                l.iter()
                    .chain(r.iter())
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(raw as i16)),
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::ConcatPairI32x4ToI32x8 => {
                let right_check = |ty| {
                    terminal_semantics::packed_integer_array_type(
                        types,
                        ty,
                        op,
                        PackedArrayRole::RightInput,
                    )
                };
                let l: [i64; 4] = self.packed_input_i64_lanes(left, input_check)?;
                let r: [i64; 4] = self.packed_input_i64_lanes(right, right_check)?;
                l.iter()
                    .chain(r.iter())
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(raw as i32)),
                    })
                    .collect()
            }
            PackedIntegerBinaryOperation::WrappingAddI16x8
            | PackedIntegerBinaryOperation::WrappingSubI16x8
            | PackedIntegerBinaryOperation::ShuffleI16x8 { .. }
            | PackedIntegerBinaryOperation::WrappingAddU8x16
            | PackedIntegerBinaryOperation::MinI16x8
            | PackedIntegerBinaryOperation::CmpGtI16x8
            | PackedIntegerBinaryOperation::BitAndI16x8
            | PackedIntegerBinaryOperation::BitAndNotI16x8
            | PackedIntegerBinaryOperation::WrappingAddU32x4
            | PackedIntegerBinaryOperation::UdotU8x16ToU32x4
            | PackedIntegerBinaryOperation::BitXorU64x2
            | PackedIntegerBinaryOperation::ClmulStepU64x2
            | PackedIntegerBinaryOperation::AbsDiffI16x8
            | PackedIntegerBinaryOperation::WrappingMulI16x8
            | PackedIntegerBinaryOperation::ShuffleBytesU8x16
            | PackedIntegerBinaryOperation::BitOrU8x16
            | PackedIntegerBinaryOperation::WrappingAddI32x4
            | PackedIntegerBinaryOperation::WrappingMulI32x4
            | PackedIntegerBinaryOperation::WrappingSubI32x4
            | PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating
            | PackedIntegerBinaryOperation::ConcatU8x8
            | PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating
            | PackedIntegerBinaryOperation::CmpEqU8x16
            | PackedIntegerBinaryOperation::CmpGtI8x16
            | PackedIntegerBinaryOperation::BitAndU8x16
            | PackedIntegerBinaryOperation::BitAndU32x4
            | PackedIntegerBinaryOperation::BitAndNotU32x4
            | PackedIntegerBinaryOperation::BitXorU32x4
            | PackedIntegerBinaryOperation::BitOrU32x4
            | PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4
            | PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4
            | PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4
            | PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4
            | PackedIntegerBinaryOperation::WrappingSubU8x16
            | PackedIntegerBinaryOperation::MinU8x16
            | PackedIntegerBinaryOperation::MaxU8x16
            | PackedIntegerBinaryOperation::CmpEqU32x4
            | PackedIntegerBinaryOperation::CmpGtI32x4
            | PackedIntegerBinaryOperation::MulHighI16x8
            | PackedIntegerBinaryOperation::MulHighRoundScaleI16x8
            | PackedIntegerBinaryOperation::WrappingAddU64x2
            | PackedIntegerBinaryOperation::WrappingSubU64x2
            | PackedIntegerBinaryOperation::MaxI16x8
            | PackedIntegerBinaryOperation::CmpEqI16x8
            | PackedIntegerBinaryOperation::WrappingSubU32x4
            | PackedIntegerBinaryOperation::SaturatingAddU8x16
            | PackedIntegerBinaryOperation::SaturatingSubU8x16
            | PackedIntegerBinaryOperation::SaturatingAddI8x16
            | PackedIntegerBinaryOperation::SaturatingSubI8x16
            | PackedIntegerBinaryOperation::SaturatingAddI16x8
            | PackedIntegerBinaryOperation::SaturatingSubI16x8
            | PackedIntegerBinaryOperation::SaturatingAddU16x8
            | PackedIntegerBinaryOperation::SaturatingSubU16x8
            | PackedIntegerBinaryOperation::MinI8x16
            | PackedIntegerBinaryOperation::MaxI8x16
            | PackedIntegerBinaryOperation::MinU16x8
            | PackedIntegerBinaryOperation::MaxU16x8
            | PackedIntegerBinaryOperation::MinI32x4
            | PackedIntegerBinaryOperation::MaxI32x4
            | PackedIntegerBinaryOperation::MinU32x4
            | PackedIntegerBinaryOperation::MaxU32x4
            | PackedIntegerBinaryOperation::AvgU8x16
            | PackedIntegerBinaryOperation::AvgU8x8
            | PackedIntegerBinaryOperation::AvgU16x8
            | PackedIntegerBinaryOperation::MulHighU16x8
            | PackedIntegerBinaryOperation::MulAddWordsToI32x4
            | PackedIntegerBinaryOperation::CmpEqU64x2
            | PackedIntegerBinaryOperation::CmpGtI64x2
            | PackedIntegerBinaryOperation::AlignRightBytesU8x16 { .. }
            | PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4
            | PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4
            | PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4
            | PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4
            | PackedIntegerBinaryOperation::BitAndI32x4
            | PackedIntegerBinaryOperation::BitAndNotI32x4
            | PackedIntegerBinaryOperation::BitOrI32x4
            | PackedIntegerBinaryOperation::BitXorI32x4
            | PackedIntegerBinaryOperation::BitOrI16x8
            | PackedIntegerBinaryOperation::BitXorI16x8
            | PackedIntegerBinaryOperation::BitAndU16x8
            | PackedIntegerBinaryOperation::BitAndNotU16x8
            | PackedIntegerBinaryOperation::BitOrU16x8
            | PackedIntegerBinaryOperation::BitXorU16x8
            | PackedIntegerBinaryOperation::BitAndI8x16
            | PackedIntegerBinaryOperation::BitAndNotI8x16
            | PackedIntegerBinaryOperation::BitOrI8x16
            | PackedIntegerBinaryOperation::BitXorI8x16
            | PackedIntegerBinaryOperation::BitAndNotU8x16
            | PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8
            | PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8
            | PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8
            | PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8
            | PackedIntegerBinaryOperation::CmpGeU16x8
            | PackedIntegerBinaryOperation::CmpGtU16x8
            | PackedIntegerBinaryOperation::SubHalvingU16x8
            | PackedIntegerBinaryOperation::ShiftLanesI16x8
            | PackedIntegerBinaryOperation::ShiftLanesU16x8
            | PackedIntegerBinaryOperation::UnpackLowBytesU8x16
            | PackedIntegerBinaryOperation::UnpackHighBytesU8x16
            | PackedIntegerBinaryOperation::UnpackLowWordsU8x16
            | PackedIntegerBinaryOperation::UnpackHighWordsU8x16
            | PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16
            | PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16
            | PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16
            | PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16 => return Err(malformed()),
        };
        let len = values.len() as u64;
        self.publish_packed_scalar_array(
            result.place,
            result.structural_type,
            len,
            values.into_iter().map(Ok),
        )
    }

    pub(super) fn execute_packed_int256_unary(
        &mut self,
        result: &StructuralOperationResult,
        op: semantic_vocabulary::PackedIntegerUnaryOperation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::PackedIntegerUnaryOperation::*;
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_unary_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_integer_unary_array_type(
                types,
                ty,
                op,
                PackedArrayRole::Input,
            )
        };
        let values: Vec<TerminalScalarValue> = match op {
            ShiftRightArithmeticI16x16 { count } => {
                if count >= 16 {
                    return Err(malformed());
                }
                let src: [i64; 16] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from((raw as i16) >> count)),
                    })
                    .collect()
            }
            ShiftLeftI16x16 { count } => {
                if count >= 16 {
                    return Err(malformed());
                }
                let src: [i64; 16] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(
                            ((raw as i16 as u16) << count) as i16,
                        )),
                    })
                    .collect()
            }
            ShiftRightLogicalI16x16 { count } => {
                if count >= 16 {
                    return Err(malformed());
                }
                let src: [i64; 16] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(
                            ((raw as i16 as u16) >> count) as i16,
                        )),
                    })
                    .collect()
            }
            AbsI8x32 | BitcastU8x32ToI8x32 => {
                let bytes: [u64; 32] = self.packed_input_u64_lanes(source, input_check)?;
                bytes
                    .into_iter()
                    .map(|byte| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: if op == AbsI8x32 {
                            IntegerValue::Unsigned(u128::from((byte as i8).unsigned_abs()))
                        } else {
                            IntegerValue::Signed(i128::from(byte as i8))
                        },
                    })
                    .collect()
            }
            BitcastI8x32ToU8x32 => {
                let bytes: [i64; 32] = self.packed_input_i64_lanes(source, input_check)?;
                bytes
                    .into_iter()
                    .map(|byte| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(byte as u8)),
                    })
                    .collect()
            }
            BitcastI16x16ToU8x32 => {
                let src: [i64; 16] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .flat_map(|raw| (raw as i16).to_le_bytes())
                    .map(|byte| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(byte)),
                    })
                    .collect()
            }
            BitcastU8x32ToI16x16 => {
                let src: [u64; 32] = self.packed_input_u64_lanes(source, input_check)?;
                (0..16)
                    .map(|lane| {
                        let lo = src[lane * 2] as u8;
                        let hi = src[lane * 2 + 1] as u8;
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(i16::from_le_bytes([lo, hi]))),
                        }
                    })
                    .collect()
            }
            ShiftRightArithmeticI32x8 { count } => {
                if count >= 32 {
                    return Err(malformed());
                }
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from((raw as i32) >> count)),
                    })
                    .collect()
            }
            ShiftRightLogicalI32x8 { count } => {
                if count >= 32 {
                    return Err(malformed());
                }
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(
                            ((raw as i32 as u32) >> count) as i32,
                        )),
                    })
                    .collect()
            }
            LoadLeI32x8 => {
                let bytes: [u64; 32] = self.packed_input_u64_lanes(source, input_check)?;
                bytes
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|word| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(i32::from_le_bytes([
                            word[0] as u8,
                            word[1] as u8,
                            word[2] as u8,
                            word[3] as u8,
                        ]))),
                    })
                    .collect()
            }
            BitcastI32x8ToU8x32 => {
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .flat_map(|raw| (raw as i32).to_le_bytes())
                    .map(|byte| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(byte)),
                    })
                    .collect()
            }
            WidenU8x16ToI16x16 => {
                let src: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from((raw & 0xff) as i16)),
                    })
                    .collect()
            }
            WidenI16x8ToI32x8 => {
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(i32::from(raw as i16))),
                    })
                    .collect()
            }
            WidenU8x8ToI32x8 => {
                let src: [u64; 8] = self.packed_input_u64_lanes(source, input_check)?;
                src.into_iter()
                    .map(|raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from((raw & 0xff) as i32)),
                    })
                    .collect()
            }
            WidenLowInLanesU8x32ToI16x16 | WidenHighInLanesU8x32ToI16x16 => {
                let src: [u64; 32] = self.packed_input_u64_lanes(source, input_check)?;
                let start = if matches!(op, WidenLowInLanesU8x32ToI16x16) {
                    0usize
                } else {
                    8usize
                };
                [0usize, 16usize]
                    .into_iter()
                    .flat_map(|lane| src[(lane + start)..(lane + start + 8)].iter())
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from((raw & 0xff) as i16)),
                    })
                    .collect()
            }
            LowHalfU8x32 | HighHalfU8x32 => {
                let src: [u64; 32] = self.packed_input_u64_lanes(source, input_check)?;
                let start = if matches!(op, LowHalfU8x32) {
                    0usize
                } else {
                    16usize
                };
                src[start..(start + 16)]
                    .iter()
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(raw as u8)),
                    })
                    .collect()
            }
            LowHalfI16x16 | HighHalfI16x16 => {
                let src: [i64; 16] = self.packed_input_i64_lanes(source, input_check)?;
                let start = if matches!(op, LowHalfI16x16) {
                    0usize
                } else {
                    8usize
                };
                src[start..(start + 8)]
                    .iter()
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(raw as i16)),
                    })
                    .collect()
            }
            LowHalfI32x8 | HighHalfI32x8 => {
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                let start = if matches!(op, LowHalfI32x8) {
                    0usize
                } else {
                    4usize
                };
                src[start..(start + 4)]
                    .iter()
                    .map(|&raw| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Signed(i128::from(raw as i32)),
                    })
                    .collect()
            }
            ShiftRightArithmeticI16x8 { .. }
            | WidenU8x8ToI16x8
            | NarrowI16x8ToU8x8Saturating
            | LoadI16x4ZeroExtend
            | WidenU8x4ToI16x8
            | NarrowI16x8ToU8x4Saturating
            | AbsI16x8
            | ShiftRightArithmeticI32x4 { .. }
            | WidenI16x4ToI32x4
            | NarrowI32x4ToI16x4Saturating
            | Deinterleave3U8x16
            | Interleave3U8x16
            | Deinterleave4U8x16
            | Interleave4U8x16
            | Interleave4U8x8
            | WidenDupU8x4ToI16x8
            | RoundingShiftRightArithmeticI32x4 { .. }
            | WidenLowI16x8ToI32x4
            | WidenHighI16x8ToI32x4
            | MovemaskU8x16
            | MovemaskU8x32
            | MovemaskU32x4
            | MovemaskU64x2
            | ShiftLeftU32x4 { .. }
            | ShiftRightLogicalU32x4 { .. }
            | LoadLeU32x4
            | ShiftLeftI16x8 { .. }
            | ShiftRightLogicalI16x8 { .. }
            | ShiftLeftU64x2 { .. }
            | ShiftRightLogicalU64x2 { .. }
            | AbsI8x16
            | AbsI32x4
            | ShiftLeftBytesU8x16 { .. }
            | ShiftRightBytesU8x16 { .. }
            | ShuffleU32x4 { .. }
            | ShiftLeftI32x4 { .. }
            | ShiftRightLogicalI32x4 { .. }
            | RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. }
            | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
            | ReduceAddU8x16
            | ReduceMinU8x16
            | ReduceMaxU8x16
            | ReduceAddI16x8
            | ReduceMinI16x8
            | ReduceMaxI16x8
            | ReduceMinU16x8
            | ReduceMaxU16x8
            | ReduceAddI32x4
            | ReduceMinI32x4
            | ReduceMaxI32x4
            | ReduceMinU32x4
            | ReduceMaxU32x4
            | LoadLeI16x8
            | StoreLeI16x8
            | LoadLeU16x8
            | StoreLeU16x8
            | LoadLeI32x4
            | StoreLeI32x4
            | StoreLeU32x4
            | CastU16x8ToI16x8
            | CastI16x8ToU16x8
            | CastU32x4ToI32x4
            | CastI32x4ToU32x4
            | CastU64x2ToU8x16
            | CastU8x16ToU64x2 => return Err(malformed()),
        };
        let len = values.len() as u64;
        self.publish_packed_scalar_array(
            result.place,
            result.structural_type,
            len,
            values.into_iter().map(Ok),
        )
    }
}
