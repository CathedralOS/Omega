// Wave-Z2 (512-bit) packed float and integer execution kernels.

// Executes packed ternary, widening, 256-bit integer, and extended float/integer
// SIMD operations plus deterministic IEEE 754 `minNum`/`maxNum` and binary16 codecs.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::TerminalExecution;
use semantic_vocabulary::IntegerValue;
use terminal_psi::{StructuralArgument, StructuralOperationResult};
use terminal_semantics::PackedArrayRole;

use super::packed_ternary_widen::{
    half_to_single, ieee_max_num_f32, ieee_max_num_f64, ieee_min_num_f32, ieee_min_num_f64,
    single_to_half,
};

impl TerminalExecution<'_> {
    pub(super) fn try_execute_packed_wave_z2_float(
        &mut self,
        result: &StructuralOperationResult,
        kind: &terminal_psi::OperationKind,
    ) -> Option<Result<(), TerminalInterpretError>> {
        use semantic_vocabulary::PackedFloatUnaryOperation::*;
        let terminal_psi::OperationKind::PackedFloatUnary {
            operation: op,
            source,
        } = kind
        else {
            return None;
        };
        if !matches!(
            op,
            AbsF32x4
                | AbsF64x2
                | NegF64x2
                | HsumF32x4
                | HminF32x4
                | HmaxF32x4
                | HsumF64x2
                | HminF64x2
                | HmaxF64x2
                | LoadLeF32x4
                | StoreLeF32x4
                | LoadLeF64x2
                | StoreLeF64x2
                | ConvertF16x4ToF32x4
                | ConvertF32x4ToF16x4
                | ConvertF16x8ToF32x8
                | ConvertF32x8ToF16x8
        ) {
            return None;
        }
        Some(self.execute_packed_wave_z2_float(result, *op, source))
    }

    fn execute_packed_wave_z2_float(
        &mut self,
        result: &StructuralOperationResult,
        op: semantic_vocabulary::PackedFloatUnaryOperation,
        source: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::{IeeeFloatValue, PackedFloatUnaryOperation::*};
        use terminal_semantics::PackedFloatRole;
        let result_scalar = terminal_semantics::packed_float_unary_operand_type(
            self.structural_types(),
            result.structural_type,
            op,
            PackedFloatRole::Result,
        )
        .ok_or(malformed())?;
        let input_check = |ty| {
            terminal_semantics::packed_float_unary_operand_type(
                self.structural_types(),
                ty,
                op,
                PackedFloatRole::FirstInput,
            )
        };
        let values: Vec<TerminalScalarValue> = match op {
            ConvertF16x4ToF32x4 => {
                let lanes: [u64; 4] = self.packed_input_u64_lanes(source, |ty| {
                    let semantic_vocabulary::ScalarType::Integer(integer) = input_check(ty)? else {
                        return None;
                    };
                    Some(integer)
                })?;
                lanes
                    .into_iter()
                    .map(|lane| {
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(half_to_single(
                            lane as u16,
                        )))
                    })
                    .collect()
            }
            ConvertF32x4ToF16x4 => {
                let semantic_vocabulary::ScalarType::Integer(result_int) = result_scalar else {
                    return Err(malformed());
                };
                let lanes = self.packed_input_f32_vec(source, 4, input_check)?;
                lanes
                    .into_iter()
                    .map(|lane| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(single_to_half(lane.to_bits()))),
                    })
                    .collect()
            }
            ConvertF16x8ToF32x8 => {
                let lanes: [u64; 8] = self.packed_input_u64_lanes(source, |ty| {
                    let semantic_vocabulary::ScalarType::Integer(integer) = input_check(ty)? else {
                        return None;
                    };
                    Some(integer)
                })?;
                lanes
                    .into_iter()
                    .map(|lane| {
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(half_to_single(
                            lane as u16,
                        )))
                    })
                    .collect()
            }
            ConvertF32x8ToF16x8 => {
                let semantic_vocabulary::ScalarType::Integer(result_int) = result_scalar else {
                    return Err(malformed());
                };
                let lanes = self.packed_input_f32_vec(source, 8, input_check)?;
                lanes
                    .into_iter()
                    .map(|lane| TerminalScalarValue::Integer {
                        scalar_type: result_int,
                        value: IntegerValue::Unsigned(u128::from(single_to_half(lane.to_bits()))),
                    })
                    .collect()
            }
            AbsF32x4 => {
                let a = self.packed_input_f32_vec(source, 4, input_check)?;
                a.into_iter()
                    .map(|v| {
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(
                            v.to_bits() & 0x7FFF_FFFF,
                        ))
                    })
                    .collect()
            }
            AbsF64x2 => {
                let a = self.packed_input_f64_lanes(source, input_check)?;
                a.into_iter()
                    .map(|v| {
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                            v.to_bits() & 0x7FFF_FFFF_FFFF_FFFF,
                        ))
                    })
                    .collect()
            }
            NegF64x2 => {
                let a = self.packed_input_f64_lanes(source, input_check)?;
                a.into_iter()
                    .map(|v| {
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                            v.to_bits() ^ 0x8000_0000_0000_0000,
                        ))
                    })
                    .collect()
            }
            HsumF32x4 => {
                let a = self.packed_input_f32_vec(source, 4, input_check)?;
                let sum = (a[0] + a[1]) + (a[2] + a[3]);
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(
                    sum.to_bits(),
                ))]
            }
            HminF32x4 => {
                let a = self.packed_input_f32_vec(source, 4, input_check)?;
                let m =
                    ieee_min_num_f32(ieee_min_num_f32(a[0], a[1]), ieee_min_num_f32(a[2], a[3]));
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(
                    m.to_bits(),
                ))]
            }
            HmaxF32x4 => {
                let a = self.packed_input_f32_vec(source, 4, input_check)?;
                let m =
                    ieee_max_num_f32(ieee_max_num_f32(a[0], a[1]), ieee_max_num_f32(a[2], a[3]));
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(
                    m.to_bits(),
                ))]
            }
            HsumF64x2 => {
                let a = self.packed_input_f64_lanes(source, input_check)?;
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                    (a[0] + a[1]).to_bits(),
                ))]
            }
            HminF64x2 => {
                let a = self.packed_input_f64_lanes(source, input_check)?;
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                    ieee_min_num_f64(a[0], a[1]).to_bits(),
                ))]
            }
            HmaxF64x2 => {
                let a = self.packed_input_f64_lanes(source, input_check)?;
                vec![TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                    ieee_max_num_f64(a[0], a[1]).to_bits(),
                ))]
            }
            LoadLeF32x4 => {
                let bytes: [u64; 16] = self.packed_input_u64_lanes(source, |ty| {
                    let semantic_vocabulary::ScalarType::Integer(int_ty) = input_check(ty)? else {
                        return None;
                    };
                    Some(int_ty)
                })?;
                (0..4)
                    .map(|j| {
                        let base = j * 4;
                        let bits = u32::from_le_bytes([
                            bytes[base] as u8,
                            bytes[base + 1] as u8,
                            bytes[base + 2] as u8,
                            bytes[base + 3] as u8,
                        ]);
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(bits))
                    })
                    .collect()
            }
            StoreLeF32x4 => {
                let semantic_vocabulary::ScalarType::Integer(result_int) = result_scalar else {
                    return Err(malformed());
                };
                let a = self.packed_input_f32_vec(source, 4, input_check)?;
                let mut out = Vec::with_capacity(16);
                for lane in a {
                    for b in lane.to_bits().to_le_bytes() {
                        out.push(TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(b)),
                        });
                    }
                }
                out
            }
            LoadLeF64x2 => {
                let bytes: [u64; 16] = self.packed_input_u64_lanes(source, |ty| {
                    let semantic_vocabulary::ScalarType::Integer(int_ty) = input_check(ty)? else {
                        return None;
                    };
                    Some(int_ty)
                })?;
                (0..2)
                    .map(|j| {
                        let base = j * 8;
                        let bits = u64::from_le_bytes([
                            bytes[base] as u8,
                            bytes[base + 1] as u8,
                            bytes[base + 2] as u8,
                            bytes[base + 3] as u8,
                            bytes[base + 4] as u8,
                            bytes[base + 5] as u8,
                            bytes[base + 6] as u8,
                            bytes[base + 7] as u8,
                        ]);
                        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(bits))
                    })
                    .collect()
            }
            StoreLeF64x2 => {
                let semantic_vocabulary::ScalarType::Integer(result_int) = result_scalar else {
                    return Err(malformed());
                };
                let a = self.packed_input_f64_lanes(source, input_check)?;
                let mut out = Vec::with_capacity(16);
                for lane in a {
                    for b in lane.to_bits().to_le_bytes() {
                        out.push(TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(b)),
                        });
                    }
                }
                out
            }
            SplatF32x8
            | HsumF32x8
            | SqrtF32x4
            | SqrtF64x2
            | ConvertI32x4ToF32x4
            | ConvertF32x4ToI32x4Saturating
            | NegF32x4
            | ShuffleF32x4 { .. }
            | ConvertF32x8ToI32x8Saturating
            | ConvertI32x8ToF32x8
            | LowHalfF32x8
            | HighHalfF32x8
            | NegF32x8 => return Err(malformed()),
        };
        let len = values.len() as u64;
        self.publish_packed_scalar_array(
            result.place,
            result.structural_type,
            len,
            values.into_iter().map(Ok),
        )
    }

    pub(super) fn try_execute_packed_wave_z2_integer(
        &mut self,
        result: &StructuralOperationResult,
        kind: &terminal_psi::OperationKind,
    ) -> Option<Result<(), TerminalInterpretError>> {
        use semantic_vocabulary::PackedIntegerBinaryOperation as Bin;
        use semantic_vocabulary::PackedIntegerUnaryOperation as Un;
        match kind {
            terminal_psi::OperationKind::PackedIntegerBinary {
                operation:
                    op @ (Bin::CmpGeU16x8
                    | Bin::CmpGtU16x8
                    | Bin::SubHalvingU16x8
                    | Bin::ShiftLanesI16x8
                    | Bin::ShiftLanesU16x8),
                left,
                right,
            } => Some(self.execute_packed_wave_z2_binary(result, *op, left, right)),
            terminal_psi::OperationKind::PackedIntegerUnary {
                operation:
                    op @ (Un::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
                    | Un::ReduceAddU8x16
                    | Un::ReduceMinU8x16
                    | Un::ReduceMaxU8x16
                    | Un::ReduceAddI16x8
                    | Un::ReduceMinI16x8
                    | Un::ReduceMaxI16x8
                    | Un::ReduceMinU16x8
                    | Un::ReduceMaxU16x8
                    | Un::ReduceAddI32x4
                    | Un::ReduceMinI32x4
                    | Un::ReduceMaxI32x4
                    | Un::ReduceMinU32x4
                    | Un::ReduceMaxU32x4
                    | Un::LoadLeI16x8
                    | Un::StoreLeI16x8
                    | Un::LoadLeU16x8
                    | Un::StoreLeU16x8
                    | Un::LoadLeI32x4
                    | Un::StoreLeI32x4
                    | Un::StoreLeU32x4
                    | Un::CastU16x8ToI16x8
                    | Un::CastI16x8ToU16x8
                    | Un::CastU32x4ToI32x4
                    | Un::CastI32x4ToU32x4
                    | Un::CastU64x2ToU8x16
                    | Un::CastU8x16ToU64x2),
                source,
            } => Some(self.execute_packed_wave_z2_unary(result, *op, source)),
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

    fn execute_packed_wave_z2_binary(
        &mut self,
        result: &StructuralOperationResult,
        op: semantic_vocabulary::PackedIntegerBinaryOperation,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        use semantic_vocabulary::PackedIntegerBinaryOperation::*;
        let types = self.structural_types();
        let result_int = terminal_semantics::packed_integer_array_type(
            types,
            result.structural_type,
            op,
            PackedArrayRole::Result,
        )
        .ok_or(malformed())?;
        let left_check = |ty| {
            terminal_semantics::packed_integer_array_type(types, ty, op, PackedArrayRole::Input)
        };
        let right_check = |ty| {
            terminal_semantics::packed_integer_array_type(
                types,
                ty,
                op,
                PackedArrayRole::RightInput,
            )
        };
        let values: Vec<TerminalScalarValue> = match op {
            CmpGeU16x8 | CmpGtU16x8 | SubHalvingU16x8 => {
                let l: [u64; 8] = self.packed_input_u64_lanes(left, left_check)?;
                let r: [u64; 8] = self.packed_input_u64_lanes(right, right_check)?;
                (0..8)
                    .map(|i| {
                        let a = l[i] as u16;
                        let b = r[i] as u16;
                        let v: u16 = match op {
                            CmpGeU16x8 => {
                                if a >= b {
                                    u16::MAX
                                } else {
                                    0
                                }
                            }
                            CmpGtU16x8 => {
                                if a > b {
                                    u16::MAX
                                } else {
                                    0
                                }
                            }
                            SubHalvingU16x8 => ((i32::from(a) - i32::from(b)) >> 1) as u16,
                            WrappingAddI16x8
                            | WrappingSubI16x8
                            | ShuffleI16x8 { .. }
                            | WrappingAddU8x16
                            | MinI16x8
                            | CmpGtI16x8
                            | BitAndI16x8
                            | BitAndNotI16x8
                            | WrappingAddU32x4
                            | UdotU8x16ToU32x4
                            | BitXorU64x2
                            | ClmulStepU64x2
                            | AbsDiffI16x8
                            | WrappingMulI16x8
                            | ShuffleBytesU8x16
                            | BitOrU8x16
                            | WrappingAddI32x4
                            | WrappingMulI32x4
                            | WrappingSubI32x4
                            | PackI32x4PairToI16x8Saturating
                            | ConcatU8x8
                            | NarrowPairI16x8ToU8x16Saturating
                            | CmpEqU8x16
                            | CmpGtI8x16
                            | BitAndU8x16
                            | BitAndU32x4
                            | BitAndNotU32x4
                            | BitXorU32x4
                            | BitOrU32x4
                            | UnpackLowDoublewordsU32x4
                            | UnpackHighDoublewordsU32x4
                            | UnpackLowQuadwordsU32x4
                            | UnpackHighQuadwordsU32x4
                            | WrappingSubU8x16
                            | MinU8x16
                            | MaxU8x16
                            | CmpEqU32x4
                            | CmpGtI32x4
                            | MulHighI16x8
                            | MulHighRoundScaleI16x8
                            | WrappingAddU64x2
                            | WrappingSubU64x2
                            | MaxI16x8
                            | CmpEqI16x8
                            | WrappingSubU32x4
                            | SaturatingAddU8x16
                            | SaturatingSubU8x16
                            | SaturatingAddI8x16
                            | SaturatingSubI8x16
                            | SaturatingAddI16x8
                            | SaturatingSubI16x8
                            | SaturatingAddU16x8
                            | SaturatingSubU16x8
                            | MinI8x16
                            | MaxI8x16
                            | MinU16x8
                            | MaxU16x8
                            | MinI32x4
                            | MaxI32x4
                            | MinU32x4
                            | MaxU32x4
                            | AvgU8x16
                            | AvgU8x8
                            | AvgU16x8
                            | MulHighU16x8
                            | MulAddWordsToI32x4
                            | CmpEqU64x2
                            | CmpGtI64x2
                            | AlignRightBytesU8x16 { .. }
                            | UnpackLowDoublewordsI32x4
                            | UnpackHighDoublewordsI32x4
                            | UnpackLowQuadwordsI32x4
                            | UnpackHighQuadwordsI32x4
                            | BitAndI32x4
                            | BitAndNotI32x4
                            | BitOrI32x4
                            | BitXorI32x4
                            | BitOrI16x8
                            | BitXorI16x8
                            | BitAndU16x8
                            | BitAndNotU16x8
                            | BitOrU16x8
                            | BitXorU16x8
                            | BitAndI8x16
                            | BitAndNotI8x16
                            | BitOrI8x16
                            | BitXorI8x16
                            | BitAndNotU8x16
                            | WidenAddU8x8ToI16x8
                            | WidenAddLowU8x16ToI16x8
                            | WidenAddHighU8x16ToI16x8
                            | WidenMulU8x8ToU16x8
                            | WrappingAddI16x16
                            | WrappingSubI16x16
                            | MulAddWordsI16x16ToI32x8
                            | WrappingAddI32x8
                            | WrappingSubI32x8
                            | WrappingMulI32x8
                            | PackI32x8PairToI16x16Saturating
                            | NarrowPairI16x16ToU8x32Saturating
                            | WrappingAddU8x32
                            | WrappingSubU8x32
                            | SaturatingAddU8x32
                            | SaturatingAddI8x32
                            | WrappingAddU16x16
                            | WrappingSubU16x16
                            | WrappingMulU16x16
                            | SaturatingAddU16x16
                            | SaturatingSubU16x16
                            | MinU16x16
                            | MaxU16x16
                            | CmpEqU16x16
                            | BitAndU16x16
                            | BitOrU16x16
                            | BitXorU16x16
                            | WrappingAddI64x4
                            | WrappingSubI64x4
                            | CmpEqI64x4
                            | CmpGtI64x4
                            | BitAndI64x4
                            | BitOrI64x4
                            | BitXorI64x4
                            | WrappingAddU16x32
                            | WrappingSubU16x32
                            | WrappingMulU16x32
                            | SaturatingAddU16x32
                            | SaturatingSubU16x32
                            | MinU16x32
                            | MaxU16x32
                            | BitAndU16x32
                            | BitOrU16x32
                            | BitXorU16x32
                            | WrappingAddI64x8
                            | WrappingSubI64x8
                            | BitAndI64x8
                            | BitOrI64x8
                            | BitXorI64x8
                            | WrappingAddI8x64
                            | WrappingSubI8x64
                            | SaturatingAddI8x64
                            | SaturatingSubI8x64
                            | MinI8x64
                            | MaxI8x64
                            | BitAndI8x64
                            | BitOrI8x64
                            | BitXorI8x64
                            | SaturatingSubI8x32
                            | MinI8x32
                            | MaxI8x32
                            | CmpGtI8x32
                            | BitAndNotU8x32
                            | SaturatingSubU8x32
                            | BitXorU8x32
                            | BitAndU8x32
                            | BitOrU8x32
                            | MinU8x32
                            | ShuffleBytesU8x32
                            | MaxU8x32
                            | EqualU8x32
                            | UnpackLowWordsInLanesI16x16
                            | UnpackHighWordsInLanesI16x16
                            | PackI32x8PairInLanesToI16x16Saturating
                            | UnpackLowDoublewordsInLanesI16x16
                            | UnpackHighDoublewordsInLanesI16x16
                            | UnpackLowQuadwordsInLanesI16x16
                            | UnpackHighQuadwordsInLanesI16x16
                            | NarrowPairInLanesI16x16ToU8x32Saturating
                            | BroadcastPairI16x4ToI16x16
                            | ConcatPairU8x16ToU8x32
                            | ShiftLanesI16x8
                            | ShiftLanesU16x8
                            | WrappingMulI16x16
                            | MulHighRoundScaleI16x16
                            | UnpackLowDwordsInLanesI32x8
                            | UnpackHighDwordsInLanesI32x8
                            | UnpackLowBytesInLanesU8x32
                            | UnpackHighBytesInLanesU8x32
                            | UnpackLowWordsInLanesU8x32
                            | UnpackHighWordsInLanesU8x32
                            | MinI32x8
                            | MaxI32x8
                            | BitAndI32x8
                            | BitOrI32x8
                            | PermuteVarI32x8
                            | MinI16x16
                            | MaxI16x16
                            | BitOrI16x16
                            | CmpGtI16x16
                            | BitAndI16x16
                            | BitAndNotI16x16
                            | AbsDiffI16x16
                            | ConcatPairI16x8ToI16x16
                            | ConcatPairI32x4ToI32x8
                            | MulHighI16x16
                            | MulAddBytesU8x16I8x16SaturatingToI16x8
                            | MulAddBytesU8x32I8x32SaturatingToI16x16
                            | AlignRightBytesU8x32 { .. }
                            | Permute2x128I16x16 { .. }
                            | UnpackLowBytesU8x16
                            | UnpackHighBytesU8x16
                            | UnpackLowWordsU8x16
                            | UnpackHighWordsU8x16
                            | UnpackLowDoublewordsU8x16
                            | UnpackHighDoublewordsU8x16
                            | UnpackLowQuadwordsU8x16
                            | UnpackHighQuadwordsU8x16 => unreachable!(),
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(v)),
                        }
                    })
                    .collect()
            }
            ShiftLanesI16x8 => {
                let l: [i64; 8] = self.packed_input_i64_lanes(left, left_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, right_check)?;
                (0..8)
                    .map(|i| {
                        let a = l[i] as i16;
                        let shift = (r[i] as i16 as u16 as u8) as i8;
                        let v: i16 = if shift >= 0 {
                            if shift >= 16 {
                                0
                            } else {
                                ((a as u16) << shift) as i16
                            }
                        } else {
                            let rshift = -(shift as i32);
                            if rshift >= 16 { a >> 15 } else { a >> rshift }
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Signed(i128::from(v)),
                        }
                    })
                    .collect()
            }
            ShiftLanesU16x8 => {
                let l: [u64; 8] = self.packed_input_u64_lanes(left, left_check)?;
                let r: [i64; 8] = self.packed_input_i64_lanes(right, right_check)?;
                (0..8)
                    .map(|i| {
                        let a = l[i] as u16;
                        let shift = (r[i] as i16 as u16 as u8) as i8;
                        let v: u16 = if shift >= 0 {
                            if shift >= 16 { 0 } else { a << shift }
                        } else {
                            let rshift = -(shift as i32);
                            if rshift >= 16 { 0 } else { a >> rshift }
                        };
                        TerminalScalarValue::Integer {
                            scalar_type: result_int,
                            value: IntegerValue::Unsigned(u128::from(v)),
                        }
                    })
                    .collect()
            }
            WrappingAddI16x8
            | WrappingSubI16x8
            | ShuffleI16x8 { .. }
            | WrappingAddU8x16
            | MinI16x8
            | CmpGtI16x8
            | BitAndI16x8
            | BitAndNotI16x8
            | WrappingAddU32x4
            | UdotU8x16ToU32x4
            | BitXorU64x2
            | ClmulStepU64x2
            | AbsDiffI16x8
            | WrappingMulI16x8
            | ShuffleBytesU8x16
            | BitOrU8x16
            | WrappingAddI32x4
            | WrappingMulI32x4
            | WrappingSubI32x4
            | PackI32x4PairToI16x8Saturating
            | ConcatU8x8
            | NarrowPairI16x8ToU8x16Saturating
            | CmpEqU8x16
            | CmpGtI8x16
            | BitAndU8x16
            | BitAndU32x4
            | BitAndNotU32x4
            | BitXorU32x4
            | BitOrU32x4
            | UnpackLowDoublewordsU32x4
            | UnpackHighDoublewordsU32x4
            | UnpackLowQuadwordsU32x4
            | UnpackHighQuadwordsU32x4
            | WrappingSubU8x16
            | MinU8x16
            | MaxU8x16
            | CmpEqU32x4
            | CmpGtI32x4
            | MulHighI16x8
            | MulHighRoundScaleI16x8
            | WrappingAddU64x2
            | WrappingSubU64x2
            | MaxI16x8
            | CmpEqI16x8
            | WrappingSubU32x4
            | SaturatingAddU8x16
            | SaturatingSubU8x16
            | SaturatingAddI8x16
            | SaturatingSubI8x16
            | SaturatingAddI16x8
            | SaturatingSubI16x8
            | SaturatingAddU16x8
            | SaturatingSubU16x8
            | MinI8x16
            | MaxI8x16
            | MinU16x8
            | MaxU16x8
            | MinI32x4
            | MaxI32x4
            | MinU32x4
            | MaxU32x4
            | AvgU8x16
            | AvgU8x8
            | AvgU16x8
            | MulHighU16x8
            | MulAddWordsToI32x4
            | CmpEqU64x2
            | CmpGtI64x2
            | AlignRightBytesU8x16 { .. }
            | UnpackLowDoublewordsI32x4
            | UnpackHighDoublewordsI32x4
            | UnpackLowQuadwordsI32x4
            | UnpackHighQuadwordsI32x4
            | BitAndI32x4
            | BitAndNotI32x4
            | BitOrI32x4
            | BitXorI32x4
            | BitOrI16x8
            | BitXorI16x8
            | BitAndU16x8
            | BitAndNotU16x8
            | BitOrU16x8
            | BitXorU16x8
            | BitAndI8x16
            | BitAndNotI8x16
            | BitOrI8x16
            | BitXorI8x16
            | BitAndNotU8x16
            | WidenAddU8x8ToI16x8
            | WidenAddLowU8x16ToI16x8
            | WidenAddHighU8x16ToI16x8
            | WidenMulU8x8ToU16x8
            | WrappingAddI16x16
            | WrappingSubI16x16
            | MulAddWordsI16x16ToI32x8
            | WrappingAddI32x8
            | WrappingSubI32x8
            | WrappingMulI32x8
            | PackI32x8PairToI16x16Saturating
            | NarrowPairI16x16ToU8x32Saturating
            | WrappingAddU8x32
            | WrappingSubU8x32
            | SaturatingAddU8x32
            | SaturatingAddI8x32
            | WrappingAddU16x16
            | WrappingSubU16x16
            | WrappingMulU16x16
            | SaturatingAddU16x16
            | SaturatingSubU16x16
            | MinU16x16
            | MaxU16x16
            | CmpEqU16x16
            | BitAndU16x16
            | BitOrU16x16
            | BitXorU16x16
            | WrappingAddI64x4
            | WrappingSubI64x4
            | CmpEqI64x4
            | CmpGtI64x4
            | BitAndI64x4
            | BitOrI64x4
            | BitXorI64x4
            | WrappingAddU16x32
            | WrappingSubU16x32
            | WrappingMulU16x32
            | SaturatingAddU16x32
            | SaturatingSubU16x32
            | MinU16x32
            | MaxU16x32
            | BitAndU16x32
            | BitOrU16x32
            | BitXorU16x32
            | WrappingAddI64x8
            | WrappingSubI64x8
            | BitAndI64x8
            | BitOrI64x8
            | BitXorI64x8
            | WrappingAddI8x64
            | WrappingSubI8x64
            | SaturatingAddI8x64
            | SaturatingSubI8x64
            | MinI8x64
            | MaxI8x64
            | BitAndI8x64
            | BitOrI8x64
            | BitXorI8x64
            | SaturatingSubI8x32
            | MinI8x32
            | MaxI8x32
            | CmpGtI8x32
            | BitAndNotU8x32
            | SaturatingSubU8x32
            | BitXorU8x32
            | BitAndU8x32
            | BitOrU8x32
            | MinU8x32
            | ShuffleBytesU8x32
            | MaxU8x32
            | EqualU8x32
            | UnpackLowWordsInLanesI16x16
            | UnpackHighWordsInLanesI16x16
            | PackI32x8PairInLanesToI16x16Saturating
            | UnpackLowDoublewordsInLanesI16x16
            | UnpackHighDoublewordsInLanesI16x16
            | UnpackLowQuadwordsInLanesI16x16
            | UnpackHighQuadwordsInLanesI16x16
            | NarrowPairInLanesI16x16ToU8x32Saturating
            | BroadcastPairI16x4ToI16x16
            | ConcatPairU8x16ToU8x32
            | WrappingMulI16x16
            | MulHighRoundScaleI16x16
            | UnpackLowDwordsInLanesI32x8
            | UnpackHighDwordsInLanesI32x8
            | UnpackLowBytesInLanesU8x32
            | UnpackHighBytesInLanesU8x32
            | UnpackLowWordsInLanesU8x32
            | UnpackHighWordsInLanesU8x32
            | MinI32x8
            | MaxI32x8
            | BitAndI32x8
            | BitOrI32x8
            | PermuteVarI32x8
            | MinI16x16
            | MaxI16x16
            | BitOrI16x16
            | CmpGtI16x16
            | BitAndI16x16
            | BitAndNotI16x16
            | AbsDiffI16x16
            | ConcatPairI16x8ToI16x16
            | ConcatPairI32x4ToI32x8
            | MulHighI16x16
            | MulAddBytesU8x16I8x16SaturatingToI16x8
            | MulAddBytesU8x32I8x32SaturatingToI16x16
            | AlignRightBytesU8x32 { .. }
            | Permute2x128I16x16 { .. }
            | UnpackLowBytesU8x16
            | UnpackHighBytesU8x16
            | UnpackLowWordsU8x16
            | UnpackHighWordsU8x16
            | UnpackLowDoublewordsU8x16
            | UnpackHighDoublewordsU8x16
            | UnpackLowQuadwordsU8x16
            | UnpackHighQuadwordsU8x16 => return Err(malformed()),
        };
        let len = values.len() as u64;
        self.publish_packed_scalar_array(
            result.place,
            result.structural_type,
            len,
            values.into_iter().map(Ok),
        )
    }

    fn execute_packed_wave_z2_unary(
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
        let uval = |v: u128| TerminalScalarValue::Integer {
            scalar_type: result_int,
            value: IntegerValue::Unsigned(v),
        };
        let sval = |v: i128| TerminalScalarValue::Integer {
            scalar_type: result_int,
            value: IntegerValue::Signed(v),
        };
        let values: Vec<TerminalScalarValue> = match op {
            RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count } => {
                if count > 8 {
                    return Err(malformed());
                }
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                let round = if count == 0 {
                    0i32
                } else {
                    1i32 << (count - 1)
                };
                src.into_iter()
                    .map(|raw| {
                        let shifted = (i32::from(raw as i16) + round) >> count;
                        uval(u128::from(shifted.clamp(0, 255) as u8))
                    })
                    .collect()
            }
            ReduceAddU8x16 | ReduceMinU8x16 | ReduceMaxU8x16 => {
                let src: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                let acc: u8 = match op {
                    ReduceAddU8x16 => src.into_iter().fold(0u8, |a, b| a.wrapping_add(b as u8)),
                    ReduceMinU8x16 => src.into_iter().map(|b| b as u8).min().unwrap_or(0),
                    ReduceMaxU8x16 => src.into_iter().map(|b| b as u8).max().unwrap_or(0),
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
                    | ShiftRightArithmeticI16x16 { .. }
                    | ShiftRightArithmeticI32x8 { .. }
                    | WidenU8x16ToI16x16
                    | WidenI16x8ToI32x8
                    | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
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
                    | WidenLowInLanesU8x32ToI16x16
                    | WidenHighInLanesU8x32ToI16x16
                    | LowHalfU8x32
                    | HighHalfU8x32
                    | LowHalfI16x16
                    | HighHalfI16x16
                    | LowHalfI32x8
                    | HighHalfI32x8
                    | WidenU8x8ToI32x8
                    | ShiftRightLogicalI32x8 { .. }
                    | BitcastI32x8ToU8x32
                    | ShiftLeftI16x16 { .. }
                    | ShiftRightLogicalI16x16 { .. }
                    | BitcastI16x16ToU8x32
                    | BitcastU8x32ToI16x16
                    | AbsI8x32
                    | BitcastI8x32ToU8x32
                    | BitcastU8x32ToI8x32
                    | LoadLeI32x8
                    | CastU64x2ToU8x16
                    | CastU8x16ToU64x2 => unreachable!(),
                };
                vec![uval(u128::from(acc))]
            }
            ReduceAddI16x8 | ReduceMinI16x8 | ReduceMaxI16x8 => {
                let src: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                let acc: i16 = match op {
                    ReduceAddI16x8 => src.into_iter().fold(0i16, |a, b| a.wrapping_add(b as i16)),
                    ReduceMinI16x8 => src.into_iter().map(|b| b as i16).min().unwrap_or(0),
                    ReduceMaxI16x8 => src.into_iter().map(|b| b as i16).max().unwrap_or(0),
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
                    | ShiftRightArithmeticI16x16 { .. }
                    | ShiftRightArithmeticI32x8 { .. }
                    | WidenU8x16ToI16x16
                    | WidenI16x8ToI32x8
                    | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
                    | ReduceAddU8x16
                    | ReduceMinU8x16
                    | ReduceMaxU8x16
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
                    | WidenLowInLanesU8x32ToI16x16
                    | WidenHighInLanesU8x32ToI16x16
                    | LowHalfU8x32
                    | HighHalfU8x32
                    | LowHalfI16x16
                    | HighHalfI16x16
                    | LowHalfI32x8
                    | HighHalfI32x8
                    | WidenU8x8ToI32x8
                    | ShiftRightLogicalI32x8 { .. }
                    | BitcastI32x8ToU8x32
                    | ShiftLeftI16x16 { .. }
                    | ShiftRightLogicalI16x16 { .. }
                    | BitcastI16x16ToU8x32
                    | BitcastU8x32ToI16x16
                    | AbsI8x32
                    | BitcastI8x32ToU8x32
                    | BitcastU8x32ToI8x32
                    | LoadLeI32x8
                    | CastU64x2ToU8x16
                    | CastU8x16ToU64x2 => unreachable!(),
                };
                vec![uval(u128::from(acc as u16))]
            }
            ReduceMinU16x8 | ReduceMaxU16x8 => {
                let src: [u64; 8] = self.packed_input_u64_lanes(source, input_check)?;
                let acc: u16 = match op {
                    ReduceMinU16x8 => src.into_iter().map(|b| b as u16).min().unwrap_or(0),
                    ReduceMaxU16x8 => src.into_iter().map(|b| b as u16).max().unwrap_or(0),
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
                    | ShiftRightArithmeticI16x16 { .. }
                    | ShiftRightArithmeticI32x8 { .. }
                    | WidenU8x16ToI16x16
                    | WidenI16x8ToI32x8
                    | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
                    | ReduceAddU8x16
                    | ReduceMinU8x16
                    | ReduceMaxU8x16
                    | ReduceAddI16x8
                    | ReduceMinI16x8
                    | ReduceMaxI16x8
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
                    | WidenLowInLanesU8x32ToI16x16
                    | WidenHighInLanesU8x32ToI16x16
                    | LowHalfU8x32
                    | HighHalfU8x32
                    | LowHalfI16x16
                    | HighHalfI16x16
                    | LowHalfI32x8
                    | HighHalfI32x8
                    | WidenU8x8ToI32x8
                    | ShiftRightLogicalI32x8 { .. }
                    | BitcastI32x8ToU8x32
                    | ShiftLeftI16x16 { .. }
                    | ShiftRightLogicalI16x16 { .. }
                    | BitcastI16x16ToU8x32
                    | BitcastU8x32ToI16x16
                    | AbsI8x32
                    | BitcastI8x32ToU8x32
                    | BitcastU8x32ToI8x32
                    | LoadLeI32x8
                    | CastU64x2ToU8x16
                    | CastU8x16ToU64x2 => unreachable!(),
                };
                vec![uval(u128::from(acc))]
            }
            ReduceAddI32x4 | ReduceMinI32x4 | ReduceMaxI32x4 => {
                let src: [i64; 4] = self.packed_input_i64_lanes(source, input_check)?;
                let acc: i32 = match op {
                    ReduceAddI32x4 => src.into_iter().fold(0i32, |a, b| a.wrapping_add(b as i32)),
                    ReduceMinI32x4 => src.into_iter().map(|b| b as i32).min().unwrap_or(0),
                    ReduceMaxI32x4 => src.into_iter().map(|b| b as i32).max().unwrap_or(0),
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
                    | ShiftRightArithmeticI16x16 { .. }
                    | ShiftRightArithmeticI32x8 { .. }
                    | WidenU8x16ToI16x16
                    | WidenI16x8ToI32x8
                    | RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
                    | ReduceAddU8x16
                    | ReduceMinU8x16
                    | ReduceMaxU8x16
                    | ReduceAddI16x8
                    | ReduceMinI16x8
                    | ReduceMaxI16x8
                    | ReduceMinU16x8
                    | ReduceMaxU16x8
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
                    | WidenLowInLanesU8x32ToI16x16
                    | WidenHighInLanesU8x32ToI16x16
                    | LowHalfU8x32
                    | HighHalfU8x32
                    | LowHalfI16x16
                    | HighHalfI16x16
                    | LowHalfI32x8
                    | HighHalfI32x8
                    | WidenU8x8ToI32x8
                    | ShiftRightLogicalI32x8 { .. }
                    | BitcastI32x8ToU8x32
                    | ShiftLeftI16x16 { .. }
                    | ShiftRightLogicalI16x16 { .. }
                    | BitcastI16x16ToU8x32
                    | BitcastU8x32ToI16x16
                    | AbsI8x32
                    | BitcastI8x32ToU8x32
                    | BitcastU8x32ToI8x32
                    | LoadLeI32x8
                    | CastU64x2ToU8x16
                    | CastU8x16ToU64x2 => unreachable!(),
                };
                vec![uval(u128::from(acc as u32))]
            }
            ReduceMinU32x4 | ReduceMaxU32x4 => {
                let src: [u64; 4] = self.packed_input_u64_lanes(source, input_check)?;
                let acc: u32 = match op {
                    ReduceMinU32x4 => src.into_iter().map(|b| b as u32).min().unwrap_or(0),
                    ReduceMaxU32x4 => src.into_iter().map(|b| b as u32).max().unwrap_or(0),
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
                    | ShiftRightArithmeticI16x16 { .. }
                    | ShiftRightArithmeticI32x8 { .. }
                    | WidenU8x16ToI16x16
                    | WidenI16x8ToI32x8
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
                    | WidenLowInLanesU8x32ToI16x16
                    | WidenHighInLanesU8x32ToI16x16
                    | LowHalfU8x32
                    | HighHalfU8x32
                    | LowHalfI16x16
                    | HighHalfI16x16
                    | LowHalfI32x8
                    | HighHalfI32x8
                    | WidenU8x8ToI32x8
                    | ShiftRightLogicalI32x8 { .. }
                    | BitcastI32x8ToU8x32
                    | ShiftLeftI16x16 { .. }
                    | ShiftRightLogicalI16x16 { .. }
                    | BitcastI16x16ToU8x32
                    | BitcastU8x32ToI16x16
                    | AbsI8x32
                    | BitcastI8x32ToU8x32
                    | BitcastU8x32ToI8x32
                    | LoadLeI32x8
                    | CastU64x2ToU8x16
                    | CastU8x16ToU64x2 => unreachable!(),
                };
                vec![uval(u128::from(acc))]
            }
            LoadLeI16x8 => {
                let b: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                (0..8)
                    .map(|j| {
                        sval(i128::from(i16::from_le_bytes([
                            b[2 * j] as u8,
                            b[2 * j + 1] as u8,
                        ])))
                    })
                    .collect()
            }
            StoreLeI16x8 => {
                let s: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                let mut out = Vec::with_capacity(16);
                for v in s {
                    for byte in (v as i16).to_le_bytes() {
                        out.push(uval(u128::from(byte)));
                    }
                }
                out
            }
            LoadLeU16x8 => {
                let b: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                (0..8)
                    .map(|j| {
                        uval(u128::from(u16::from_le_bytes([
                            b[2 * j] as u8,
                            b[2 * j + 1] as u8,
                        ])))
                    })
                    .collect()
            }
            StoreLeU16x8 => {
                let s: [u64; 8] = self.packed_input_u64_lanes(source, input_check)?;
                let mut out = Vec::with_capacity(16);
                for v in s {
                    for byte in (v as u16).to_le_bytes() {
                        out.push(uval(u128::from(byte)));
                    }
                }
                out
            }
            LoadLeI32x4 => {
                let b: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                (0..4)
                    .map(|j| {
                        let k = j * 4;
                        sval(i128::from(i32::from_le_bytes([
                            b[k] as u8,
                            b[k + 1] as u8,
                            b[k + 2] as u8,
                            b[k + 3] as u8,
                        ])))
                    })
                    .collect()
            }
            StoreLeI32x4 => {
                let s: [i64; 4] = self.packed_input_i64_lanes(source, input_check)?;
                let mut out = Vec::with_capacity(16);
                for v in s {
                    for byte in (v as i32).to_le_bytes() {
                        out.push(uval(u128::from(byte)));
                    }
                }
                out
            }
            StoreLeU32x4 => {
                let s: [u64; 4] = self.packed_input_u64_lanes(source, input_check)?;
                let mut out = Vec::with_capacity(16);
                for v in s {
                    for byte in (v as u32).to_le_bytes() {
                        out.push(uval(u128::from(byte)));
                    }
                }
                out
            }
            CastU16x8ToI16x8 => {
                let s: [u64; 8] = self.packed_input_u64_lanes(source, input_check)?;
                s.into_iter()
                    .map(|v| sval(i128::from(v as u16 as i16)))
                    .collect()
            }
            CastI16x8ToU16x8 => {
                let s: [i64; 8] = self.packed_input_i64_lanes(source, input_check)?;
                s.into_iter()
                    .map(|v| uval(u128::from(v as i16 as u16)))
                    .collect()
            }
            CastU32x4ToI32x4 => {
                let s: [u64; 4] = self.packed_input_u64_lanes(source, input_check)?;
                s.into_iter()
                    .map(|v| sval(i128::from(v as u32 as i32)))
                    .collect()
            }
            CastI32x4ToU32x4 => {
                let s: [i64; 4] = self.packed_input_i64_lanes(source, input_check)?;
                s.into_iter()
                    .map(|v| uval(u128::from(v as i32 as u32)))
                    .collect()
            }
            CastU64x2ToU8x16 => {
                let s: [u64; 2] = self.packed_input_u64_lanes(source, input_check)?;
                s.into_iter()
                    .flat_map(|v| v.to_le_bytes().into_iter().map(|b| uval(u128::from(b))))
                    .collect()
            }
            CastU8x16ToU64x2 => {
                let s: [u64; 16] = self.packed_input_u64_lanes(source, input_check)?;
                let lo = u64::from_le_bytes(std::array::from_fn(|i| s[i] as u8));
                let hi = u64::from_le_bytes(std::array::from_fn(|i| s[8 + i] as u8));
                vec![uval(u128::from(lo)), uval(u128::from(hi))]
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
            | ShiftRightArithmeticI16x16 { .. }
            | ShiftRightArithmeticI32x8 { .. }
            | WidenU8x16ToI16x16
            | WidenI16x8ToI32x8
            | WidenLowInLanesU8x32ToI16x16
            | WidenHighInLanesU8x32ToI16x16
            | LowHalfU8x32
            | HighHalfU8x32
            | LowHalfI16x16
            | HighHalfI16x16
            | LowHalfI32x8
            | HighHalfI32x8
            | WidenU8x8ToI32x8
            | ShiftRightLogicalI32x8 { .. }
            | BitcastI32x8ToU8x32
            | ShiftLeftI16x16 { .. }
            | ShiftRightLogicalI16x16 { .. }
            | BitcastI16x16ToU8x32
            | BitcastU8x32ToI16x16
            | AbsI8x32
            | BitcastI8x32ToU8x32
            | BitcastU8x32ToI8x32
            | LoadLeI32x8 => return Err(malformed()),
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
