// Lazily reconstructs per-lane scalar terms for checked packed SIMD integer
// operations (`PackedIntegerUnary` and `PackedIntegerBinary`) on demand when
// a reaching walk lands on a fixed element of a packed operation's result.

use super::super::*;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, PackedIntegerBinaryOperation,
    PackedIntegerUnaryOperation,
};
use terminal_semantics::PackedArrayRole;

const MAX_PACKED_LANE_DEPTH: usize = 16;

fn unsigned_byte_type() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is a valid integer type")
}

fn integer_constant(scalar_type: IntegerType, value: u64) -> Option<ScalarTerm> {
    let literal = match scalar_type.sign() {
        IntegerSign::Unsigned => IntegerValue::Unsigned(u128::from(value)),
        IntegerSign::Signed => IntegerValue::Signed(i128::from(value)),
    };
    ScalarTerm::integer(scalar_type, literal).ok()
}

fn unpack_interleave_source(
    lane: u64,
    half_len: u64,
    group_len: u64,
    high_half: bool,
) -> (bool, u64) {
    let lane_base = (lane / half_len) * half_len;
    let in_half = lane % half_len;
    let pair_index = in_half / (2 * group_len);
    let in_pair = in_half % (2 * group_len);
    let from_right = in_pair >= group_len;
    let element_offset = in_pair % group_len;
    let start_offset = if high_half { half_len / 2 } else { 0 };
    (
        from_right,
        lane_base + start_offset + pair_index * group_len + element_offset,
    )
}

impl<'a> Storage<'a> {
    /// Emits `read_result == <packed lane scalar term>` when a scalar read
    /// observes a fixed lane produced by a dominating packed SIMD integer op.
    pub(in crate::storage::places) fn packed_lane_equation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        measurement: &Operation,
        producer: OperationId,
        lane: u64,
        trace: &Reaching,
    ) -> Checked<Option<Proposition>> {
        let concerns = Construct::Operation(measurement.id);
        let Some(result) = measurement.result.scalar_ref() else {
            return Err(self.foreign(concerns, "a packed lane read has no scalar result"));
        };
        let Some(lane_term) = self.packed_lane_contents(
            references,
            tables,
            producer,
            lane,
            ProgramPoint::AfterOperation(measurement.id),
            result.scalar_type,
            trace,
        )?
        else {
            return Ok(None);
        };
        Ok(Some(Proposition::Equal(
            ScalarTerm::value(result.id, result.scalar_type),
            lane_term,
        )))
    }

    /// Reconstructs the exact scalar term for `lane` of `producer`'s packed
    /// integer output at `at`, failing closed (`Ok(None)`) whenever dominance,
    /// loop-iteration currency, operand availability, or scalar expressibility
    /// cannot be established.
    #[allow(clippy::too_many_arguments)]
    pub(in crate::storage::places) fn packed_lane_contents(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        producer: OperationId,
        lane: u64,
        at: ProgramPoint,
        scalar: ScalarType,
        trace: &Reaching,
    ) -> Checked<Option<ScalarTerm>> {
        self.packed_lane_contents_at_depth(references, tables, producer, lane, at, scalar, trace, 0)
    }

    #[allow(clippy::too_many_arguments)]
    fn packed_lane_contents_at_depth(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        producer: OperationId,
        lane: u64,
        at: ProgramPoint,
        scalar: ScalarType,
        trace: &Reaching,
        depth: usize,
    ) -> Checked<Option<ScalarTerm>> {
        if depth >= MAX_PACKED_LANE_DEPTH {
            return Ok(None);
        }
        let ScalarType::Integer(expected_int) = scalar else {
            return Ok(None);
        };
        let concerns = Construct::Operation(producer);
        if !self
            .graph
            .dominates(ProgramPoint::AfterOperation(producer), at)?
            || !self.current_extent(producer, trace)?
        {
            return Ok(None);
        }
        let (owner_block, after) = self.graph.locate(ProgramPoint::AfterOperation(producer))?;
        let Some(before) = after.checked_sub(1) else {
            return Ok(None);
        };
        let before_point = self.block_point(owner_block, before)?;
        let operation = self.operation(producer, concerns)?;
        let Some(result_structural) = operation.result.structural() else {
            return Ok(None);
        };
        let StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(result_lanes),
            ..
        } = self
            .declaration(result_structural.structural_type, concerns)?
            .shape
        else {
            return Ok(None);
        };
        if lane >= result_lanes {
            return Ok(None);
        }
        if let OperationKind::PackedIntegerBinary {
            operation: binary_op,
            left,
            right,
        } = &operation.kind
        {
            if terminal_semantics::packed_integer_array_type(
                self.type_index,
                result_structural.structural_type,
                *binary_op,
                PackedArrayRole::Result,
            ) != Some(expected_int)
            {
                return Ok(None);
            }
            self.packed_binary_lane_term(
                references,
                tables,
                *binary_op,
                left,
                right,
                lane,
                (owner_block, before),
                before_point,
                expected_int,
                depth,
                concerns,
            )
        } else if let OperationKind::PackedIntegerUnary {
            operation: unary_op,
            source,
        } = &operation.kind
        {
            if terminal_semantics::packed_integer_unary_array_type(
                self.type_index,
                result_structural.structural_type,
                *unary_op,
                PackedArrayRole::Result,
            ) != Some(expected_int)
            {
                return Ok(None);
            }
            self.packed_unary_lane_term(
                references,
                tables,
                *unary_op,
                source,
                lane,
                (owner_block, before),
                before_point,
                expected_int,
                depth,
                concerns,
            )
        } else {
            Ok(None)
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn observe_packed_input_lane(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        argument: &StructuralArgument,
        lane: u64,
        (at_block, at_before): (BlockId, usize),
        at_point: ProgramPoint,
        expected_int: IntegerType,
        depth: usize,
        concerns: Construct,
    ) -> Checked<Option<ScalarTerm>> {
        let mut place = self.argument(argument, concerns)?;
        place.segments.push(Segment::FixedIndex(lane));
        let expected_scalar = ScalarType::Integer(expected_int);
        if !matches!(
            self.shape(&place, concerns)?,
            Shape::Scalar(declared) if declared == expected_scalar
        ) {
            return Ok(None);
        }
        let mut input_trace = self.snapshot_budget();
        let reached = self.reaching(
            references,
            tables,
            Asked::Contents(&place),
            (at_block, at_before),
            &mut input_trace,
            concerns,
        )?;
        if let Reached::PackedLane {
            producer: inner_producer,
            lane: inner_lane,
        } = reached
        {
            return self.packed_lane_contents_at_depth(
                references,
                tables,
                inner_producer,
                inner_lane,
                at_point,
                expected_scalar,
                &input_trace,
                depth + 1,
            );
        }
        let Some((term, term_type)) = self.reached_scalar_term(tables, reached, concerns)? else {
            return Ok(None);
        };
        if term_type != expected_scalar {
            return Ok(None);
        }
        Ok(Some(term))
    }

    #[allow(clippy::too_many_arguments)]
    fn packed_binary_lane_term(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: PackedIntegerBinaryOperation,
        left: &StructuralArgument,
        right: &StructuralArgument,
        lane: u64,
        before: (BlockId, usize),
        before_point: ProgramPoint,
        expected_int: IntegerType,
        depth: usize,
        concerns: Construct,
    ) -> Checked<Option<ScalarTerm>> {
        use PackedIntegerBinaryOperation::*;

        let same_lane_pair =
            |references: &mut DescriptorAnalysis<'a>| -> Checked<Option<(ScalarTerm, ScalarTerm)>> {
                let Some(left_term) = self.observe_packed_input_lane(
                    references,
                    tables,
                    left,
                    lane,
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
                else {
                    return Ok(None);
                };
                let Some(right_term) = self.observe_packed_input_lane(
                    references,
                    tables,
                    right,
                    lane,
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
                else {
                    return Ok(None);
                };
                Ok(Some((left_term, right_term)))
            };

        let term = match operation {
            WrappingAddI16x8 | WrappingAddU8x16 | WrappingAddU32x4 | WrappingAddI32x4
            | WrappingAddU64x2 | WrappingAddI16x16 | WrappingAddI32x8 | WrappingAddU8x32
            | WrappingAddU16x16 | WrappingAddI64x4 | WrappingAddU16x32 | WrappingAddI64x8
            | WrappingAddI8x64 => {
                let Some((left_term, right_term)) = same_lane_pair(references)? else {
                    return Ok(None);
                };
                ScalarTerm::wrapping_integer_add(expected_int, left_term, right_term).ok()
            }
            WrappingSubI16x8 | WrappingSubI32x4 | WrappingSubU8x16 | WrappingSubU64x2
            | WrappingSubU32x4 | WrappingSubI16x16 | WrappingSubI32x8 | WrappingSubU8x32
            | WrappingSubU16x16 | WrappingSubI64x4 | WrappingSubU16x32 | WrappingSubI64x8
            | WrappingSubI8x64 => {
                let Some((left_term, right_term)) = same_lane_pair(references)? else {
                    return Ok(None);
                };
                ScalarTerm::wrapping_integer_subtract(expected_int, left_term, right_term).ok()
            }
            WrappingMulI16x8 | WrappingMulI32x4 | WrappingMulI32x8 | WrappingMulU16x16
            | WrappingMulU16x32 | WrappingMulI16x16 => {
                let Some((left_term, right_term)) = same_lane_pair(references)? else {
                    return Ok(None);
                };
                ScalarTerm::wrapping_integer_multiply(expected_int, left_term, right_term).ok()
            }
            SaturatingAddU8x16 | SaturatingAddI16x8 | SaturatingAddU8x32 | SaturatingAddU16x16
            | SaturatingAddU16x32 | SaturatingAddI8x64 => {
                let Some((left_term, right_term)) = same_lane_pair(references)? else {
                    return Ok(None);
                };
                ScalarTerm::saturating_integer_add(expected_int, left_term, right_term).ok()
            }
            SaturatingSubU8x16 | SaturatingSubI16x8 | SaturatingSubU8x32 | SaturatingSubU16x16
            | SaturatingSubU16x32 | SaturatingSubI8x64 => {
                let Some((left_term, right_term)) = same_lane_pair(references)? else {
                    return Ok(None);
                };
                ScalarTerm::saturating_integer_subtract(expected_int, left_term, right_term).ok()
            }
            BitAndI16x8 | BitAndU8x16 | BitAndU32x4 | BitAndI32x4 | BitAndU16x8 | BitAndI8x16
            | BitAndU16x16 | BitAndI64x4 | BitAndU16x32 | BitAndI64x8 | BitAndI8x64
            | BitAndU8x32 | BitAndI32x8 | BitAndI16x16 => {
                let Some((left_term, right_term)) = same_lane_pair(references)? else {
                    return Ok(None);
                };
                ScalarTerm::integer_bitwise_and(expected_int, left_term, right_term).ok()
            }
            BitOrU8x16 | BitOrU32x4 | BitOrI32x4 | BitOrI16x8 | BitOrU16x8 | BitOrI8x16
            | BitOrU16x16 | BitOrI64x4 | BitOrU16x32 | BitOrI64x8 | BitOrI8x64 | BitOrU8x32
            | BitOrI32x8 | BitOrI16x16 => {
                let Some((left_term, right_term)) = same_lane_pair(references)? else {
                    return Ok(None);
                };
                ScalarTerm::integer_bitwise_or(expected_int, left_term, right_term).ok()
            }
            BitXorU64x2 | BitXorU32x4 | BitXorI32x4 | BitXorI16x8 | BitXorU16x8 | BitXorI8x16
            | BitXorU16x16 | BitXorI64x4 | BitXorU16x32 | BitXorI64x8 | BitXorI8x64
            | BitXorU8x32 => {
                let Some((left_term, right_term)) = same_lane_pair(references)? else {
                    return Ok(None);
                };
                ScalarTerm::integer_bitwise_xor(expected_int, left_term, right_term).ok()
            }
            BitAndNotI16x8 | BitAndNotU32x4 | BitAndNotI32x4 | BitAndNotU16x8 | BitAndNotI8x16
            | BitAndNotU8x16 | BitAndNotU8x32 | BitAndNotI16x16 => {
                let Some((left_term, right_term)) = same_lane_pair(references)? else {
                    return Ok(None);
                };
                let Some(inverted_left) =
                    ScalarTerm::integer_bitwise_not(expected_int, left_term).ok()
                else {
                    return Ok(None);
                };
                ScalarTerm::integer_bitwise_and(expected_int, inverted_left, right_term).ok()
            }
            ShuffleI16x8 { lanes } => {
                let selector = lanes[lane as usize];
                let (selected_arg, selected_lane) = if selector < 8 {
                    (left, u64::from(selector))
                } else if selector < 16 {
                    (right, u64::from(selector - 8))
                } else {
                    return Ok(None);
                };
                self.observe_packed_input_lane(
                    references,
                    tables,
                    selected_arg,
                    selected_lane,
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
            }
            ConcatU8x8 | ConcatPairI16x8ToI16x16 => {
                let (selected_arg, selected_lane) = if lane < 8 {
                    (left, lane)
                } else {
                    (right, lane - 8)
                };
                self.observe_packed_input_lane(
                    references,
                    tables,
                    selected_arg,
                    selected_lane,
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
            }
            ConcatPairU8x16ToU8x32 => {
                let (selected_arg, selected_lane) = if lane < 16 {
                    (left, lane)
                } else {
                    (right, lane - 16)
                };
                self.observe_packed_input_lane(
                    references,
                    tables,
                    selected_arg,
                    selected_lane,
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
            }
            ConcatPairI32x4ToI32x8 => {
                let (selected_arg, selected_lane) = if lane < 4 {
                    (left, lane)
                } else {
                    (right, lane - 4)
                };
                self.observe_packed_input_lane(
                    references,
                    tables,
                    selected_arg,
                    selected_lane,
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
            }
            BroadcastPairI16x4ToI16x16 => {
                let selected_arg = if lane < 8 { left } else { right };
                self.observe_packed_input_lane(
                    references,
                    tables,
                    selected_arg,
                    lane % 4,
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
            }
            AlignRightBytesU8x16 { count } if count <= 15 => {
                let source_index = lane + u64::from(count);
                let (selected_arg, selected_lane) = if source_index < 16 {
                    (right, source_index)
                } else {
                    (left, source_index - 16)
                };
                self.observe_packed_input_lane(
                    references,
                    tables,
                    selected_arg,
                    selected_lane,
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
            }
            AlignRightBytesU8x32 { count } if count <= 15 => {
                let base = lane & !15;
                let source_index = (lane & 15) + u64::from(count);
                let (selected_arg, selected_lane) = if source_index < 16 {
                    (right, base + source_index)
                } else {
                    (left, base + source_index - 16)
                };
                self.observe_packed_input_lane(
                    references,
                    tables,
                    selected_arg,
                    selected_lane,
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
            }
            Permute2x128I16x16 { imm } => {
                let selector = if lane < 8 {
                    imm & 0x0f
                } else {
                    (imm >> 4) & 0x0f
                };
                if (selector & 8) != 0 {
                    integer_constant(expected_int, 0)
                } else {
                    let offset = lane % 8;
                    let (selected_arg, selected_lane) = match selector & 3 {
                        0 => (left, offset),
                        1 => (left, 8 + offset),
                        2 => (right, offset),
                        _ => (right, 8 + offset),
                    };
                    self.observe_packed_input_lane(
                        references,
                        tables,
                        selected_arg,
                        selected_lane,
                        before,
                        before_point,
                        expected_int,
                        depth,
                        concerns,
                    )?
                }
            }
            UnpackLowBytesU8x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 1, false),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackHighBytesU8x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 1, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackLowWordsU8x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 2, false),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackHighWordsU8x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 2, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackLowDoublewordsU8x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 4, false),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackHighDoublewordsU8x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 4, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackLowQuadwordsU8x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 8, false),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackHighQuadwordsU8x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 8, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackLowDoublewordsU32x4 | UnpackLowDoublewordsI32x4 | UnpackLowDwordsInLanesI32x8 => {
                self.observe_unpack_lane(
                    references,
                    tables,
                    left,
                    right,
                    lane,
                    (4, 1, false),
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
            }
            UnpackHighDoublewordsU32x4
            | UnpackHighDoublewordsI32x4
            | UnpackHighDwordsInLanesI32x8 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (4, 1, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackLowQuadwordsU32x4 | UnpackLowQuadwordsI32x4 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (4, 2, false),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackHighQuadwordsU32x4 | UnpackHighQuadwordsI32x4 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (4, 2, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackLowWordsInLanesI16x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (8, 1, false),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackHighWordsInLanesI16x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (8, 1, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackLowDoublewordsInLanesI16x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (8, 2, false),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackHighDoublewordsInLanesI16x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (8, 2, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackLowQuadwordsInLanesI16x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (8, 4, false),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackHighQuadwordsInLanesI16x16 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (8, 4, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackLowBytesInLanesU8x32 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 1, false),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackHighBytesInLanesU8x32 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 1, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackLowWordsInLanesU8x32 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 2, false),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            UnpackHighWordsInLanesU8x32 => self.observe_unpack_lane(
                references,
                tables,
                left,
                right,
                lane,
                (16, 2, true),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            WidenAddU8x8ToI16x8 | WidenAddLowU8x16ToI16x8 | WidenAddHighU8x16ToI16x8 => {
                let offset = if operation == WidenAddHighU8x16ToI16x8 {
                    8
                } else {
                    0
                };
                let source_int = unsigned_byte_type();
                let Some(left_byte) = self.observe_packed_input_lane(
                    references,
                    tables,
                    left,
                    lane + offset,
                    before,
                    before_point,
                    source_int,
                    depth,
                    concerns,
                )?
                else {
                    return Ok(None);
                };
                let Some(right_byte) = self.observe_packed_input_lane(
                    references,
                    tables,
                    right,
                    lane + offset,
                    before,
                    before_point,
                    source_int,
                    depth,
                    concerns,
                )?
                else {
                    return Ok(None);
                };
                let Some(left_wide) =
                    ScalarTerm::integer_exact_cast(source_int, expected_int, left_byte).ok()
                else {
                    return Ok(None);
                };
                let Some(right_wide) =
                    ScalarTerm::integer_exact_cast(source_int, expected_int, right_byte).ok()
                else {
                    return Ok(None);
                };
                ScalarTerm::exact_integer_add(expected_int, left_wide, right_wide).ok()
            }
            WidenMulU8x8ToU16x8 => {
                let source_int = unsigned_byte_type();
                let Some(left_byte) = self.observe_packed_input_lane(
                    references,
                    tables,
                    left,
                    lane,
                    before,
                    before_point,
                    source_int,
                    depth,
                    concerns,
                )?
                else {
                    return Ok(None);
                };
                let Some(right_byte) = self.observe_packed_input_lane(
                    references,
                    tables,
                    right,
                    lane,
                    before,
                    before_point,
                    source_int,
                    depth,
                    concerns,
                )?
                else {
                    return Ok(None);
                };
                let Some(left_wide) =
                    ScalarTerm::integer_exact_cast(source_int, expected_int, left_byte).ok()
                else {
                    return Ok(None);
                };
                let Some(right_wide) =
                    ScalarTerm::integer_exact_cast(source_int, expected_int, right_byte).ok()
                else {
                    return Ok(None);
                };
                ScalarTerm::exact_integer_multiply(expected_int, left_wide, right_wide).ok()
            }
            AlignRightBytesU8x16 { .. }
            | AlignRightBytesU8x32 { .. }
            | UdotU8x16ToU32x4
            | ClmulStepU64x2
            | ClmulProductU64x2 { .. }
            | AesEncryptRound
            | AesEncryptLastRound
            | AesDecryptRound
            | AesDecryptLastRound
            | AesEncryptAfterKey
            | AesDecryptAfterKey
            | Sha256Message1
            | Sha256Message2
            | RotateAndExclusiveOr1
            | AbsDiffI16x8
            | ShuffleBytesU8x16
            | PackI32x4PairToI16x8Saturating
            | NarrowPairI16x8ToU8x16Saturating
            | CmpEqU8x16
            | CmpGtI8x16
            | MinU8x16
            | MaxU8x16
            | CmpEqU32x4
            | CmpGtI32x4
            | MulHighI16x8
            | MulHighRoundScaleI16x8
            | MinI16x8
            | MaxI16x8
            | CmpEqI16x8
            | CmpGtI16x8
            | SaturatingAddI8x16
            | SaturatingSubI8x16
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
            | MulAddWordsI16x16ToI32x8
            | PackI32x8PairToI16x16Saturating
            | NarrowPairI16x16ToU8x32Saturating
            | SaturatingAddI8x32
            | SaturatingSubI8x32
            | MinU16x16
            | MaxU16x16
            | CmpEqU16x16
            | CmpEqI64x4
            | CmpGtI64x4
            | MinU16x32
            | MaxU16x32
            | MinI8x64
            | MaxI8x64
            | MinI8x32
            | MaxI8x32
            | CmpGtI8x32
            | MinU8x32
            | ShuffleBytesU8x32
            | MaxU8x32
            | EqualU8x32
            | PackI32x8PairInLanesToI16x16Saturating
            | NarrowPairInLanesI16x16ToU8x32Saturating
            | CmpGeU16x8
            | CmpGtU16x8
            | SubHalvingU16x8
            | ShiftLanesI16x8
            | ShiftLanesU16x8
            | MulHighRoundScaleI16x16
            | MinI32x8
            | MaxI32x8
            | PermuteVarI32x8
            | MinI16x16
            | MaxI16x16
            | CmpGtI16x16
            | AbsDiffI16x16
            | MulHighI16x16
            | MulAddBytesU8x16I8x16SaturatingToI16x8
            | MulAddBytesU8x32I8x32SaturatingToI16x16 => None,
        };
        Ok(term)
    }

    #[allow(clippy::too_many_arguments)]
    fn packed_unary_lane_term(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: PackedIntegerUnaryOperation,
        source: &StructuralArgument,
        lane: u64,
        before: (BlockId, usize),
        before_point: ProgramPoint,
        expected_int: IntegerType,
        depth: usize,
        concerns: Construct,
    ) -> Checked<Option<ScalarTerm>> {
        use PackedIntegerUnaryOperation::*;

        let u8_type = unsigned_byte_type();
        let term = match operation {
            ShuffleU32x4 { control } => {
                let source_lane = u64::from((control >> (lane * 2)) & 3);
                self.observe_packed_input_lane(
                    references,
                    tables,
                    source,
                    source_lane,
                    before,
                    before_point,
                    expected_int,
                    depth,
                    concerns,
                )?
            }
            LowHalfU8x32 | LowHalfI16x16 | LowHalfI32x8 => self.observe_packed_input_lane(
                references,
                tables,
                source,
                lane,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            HighHalfU8x32 => self.observe_packed_input_lane(
                references,
                tables,
                source,
                16 + lane,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            HighHalfI16x16 => self.observe_packed_input_lane(
                references,
                tables,
                source,
                8 + lane,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            HighHalfI32x8 => self.observe_packed_input_lane(
                references,
                tables,
                source,
                4 + lane,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            ShiftLeftBytesU8x16 { count } if count <= 15 => {
                let shift = u64::from(count);
                if lane >= shift {
                    self.observe_packed_input_lane(
                        references,
                        tables,
                        source,
                        lane - shift,
                        before,
                        before_point,
                        expected_int,
                        depth,
                        concerns,
                    )?
                } else {
                    integer_constant(expected_int, 0)
                }
            }
            ShiftRightBytesU8x16 { count } if count <= 15 => {
                let shift = u64::from(count);
                if lane + shift < 16 {
                    self.observe_packed_input_lane(
                        references,
                        tables,
                        source,
                        lane + shift,
                        before,
                        before_point,
                        expected_int,
                        depth,
                        concerns,
                    )?
                } else {
                    integer_constant(expected_int, 0)
                }
            }
            Deinterleave3U8x16 => self.observe_packed_input_lane(
                references,
                tables,
                source,
                (lane % 16) * 3 + (lane / 16),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            Interleave3U8x16 => self.observe_packed_input_lane(
                references,
                tables,
                source,
                (lane % 3) * 16 + (lane / 3),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            Deinterleave4U8x16 => self.observe_packed_input_lane(
                references,
                tables,
                source,
                (lane % 16) * 4 + (lane / 16),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            Interleave4U8x16 => self.observe_packed_input_lane(
                references,
                tables,
                source,
                (lane % 4) * 16 + (lane / 4),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            Interleave4U8x8 => self.observe_packed_input_lane(
                references,
                tables,
                source,
                (lane % 4) * 8 + (lane / 4),
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            LoadI16x4ZeroExtend => {
                if lane < 4 {
                    self.observe_packed_input_lane(
                        references,
                        tables,
                        source,
                        lane,
                        before,
                        before_point,
                        expected_int,
                        depth,
                        concerns,
                    )?
                } else {
                    integer_constant(expected_int, 0)
                }
            }
            WidenU8x8ToI16x8 | WidenU8x16ToI16x16 | WidenU8x8ToI32x8 => {
                let Some(byte_term) = self.observe_packed_input_lane(
                    references,
                    tables,
                    source,
                    lane,
                    before,
                    before_point,
                    u8_type,
                    depth,
                    concerns,
                )?
                else {
                    return Ok(None);
                };
                ScalarTerm::integer_exact_cast(u8_type, expected_int, byte_term).ok()
            }
            WidenU8x4ToI16x8 => {
                if lane < 4 {
                    let Some(byte_term) = self.observe_packed_input_lane(
                        references,
                        tables,
                        source,
                        lane,
                        before,
                        before_point,
                        u8_type,
                        depth,
                        concerns,
                    )?
                    else {
                        return Ok(None);
                    };
                    ScalarTerm::integer_exact_cast(u8_type, expected_int, byte_term).ok()
                } else {
                    integer_constant(expected_int, 0)
                }
            }
            WidenDupU8x4ToI16x8 => {
                let Some(byte_term) = self.observe_packed_input_lane(
                    references,
                    tables,
                    source,
                    lane / 2,
                    before,
                    before_point,
                    u8_type,
                    depth,
                    concerns,
                )?
                else {
                    return Ok(None);
                };
                ScalarTerm::integer_exact_cast(u8_type, expected_int, byte_term).ok()
            }
            WidenLowInLanesU8x32ToI16x16 | WidenHighInLanesU8x32ToI16x16 => {
                let offset = if operation == WidenHighInLanesU8x32ToI16x16 {
                    8
                } else {
                    0
                };
                let source_lane = if lane < 8 {
                    offset + lane
                } else {
                    16 + offset + (lane - 8)
                };
                let Some(byte_term) = self.observe_packed_input_lane(
                    references,
                    tables,
                    source,
                    source_lane,
                    before,
                    before_point,
                    u8_type,
                    depth,
                    concerns,
                )?
                else {
                    return Ok(None);
                };
                ScalarTerm::integer_exact_cast(u8_type, expected_int, byte_term).ok()
            }
            WidenI16x4ToI32x4
            | WidenLowI16x8ToI32x4
            | WidenHighI16x8ToI32x4
            | WidenI16x8ToI32x8 => {
                let source_int =
                    IntegerType::new(IntegerSign::Signed, 16).expect("i16 is a valid integer type");
                let source_lane = if operation == WidenHighI16x8ToI32x4 {
                    4 + lane
                } else {
                    lane
                };
                let Some(word_term) = self.observe_packed_input_lane(
                    references,
                    tables,
                    source,
                    source_lane,
                    before,
                    before_point,
                    source_int,
                    depth,
                    concerns,
                )?
                else {
                    return Ok(None);
                };
                ScalarTerm::integer_exact_cast(source_int, expected_int, word_term).ok()
            }
            ShiftLeftU32x4 { count } | ShiftLeftI32x4 { count } if count < 32 => self
                .packed_shift_lane_term(
                    references,
                    tables,
                    source,
                    lane,
                    before,
                    before_point,
                    expected_int,
                    count,
                    true,
                    depth,
                    concerns,
                )?,
            ShiftLeftU64x2 { count } if count < 64 => self.packed_shift_lane_term(
                references,
                tables,
                source,
                lane,
                before,
                before_point,
                expected_int,
                count,
                true,
                depth,
                concerns,
            )?,
            ShiftLeftI16x8 { count } | ShiftLeftI16x16 { count } if count < 16 => self
                .packed_shift_lane_term(
                    references,
                    tables,
                    source,
                    lane,
                    before,
                    before_point,
                    expected_int,
                    count,
                    true,
                    depth,
                    concerns,
                )?,
            ShiftRightLogicalU32x4 { count }
            | ShiftRightArithmeticI32x4 { count }
            | ShiftRightArithmeticI32x8 { count }
                if count < 32 =>
            {
                self.packed_shift_lane_term(
                    references,
                    tables,
                    source,
                    lane,
                    before,
                    before_point,
                    expected_int,
                    count,
                    false,
                    depth,
                    concerns,
                )?
            }
            ShiftRightLogicalU64x2 { count } if count < 64 => self.packed_shift_lane_term(
                references,
                tables,
                source,
                lane,
                before,
                before_point,
                expected_int,
                count,
                false,
                depth,
                concerns,
            )?,
            ShiftRightArithmeticI16x8 { count } | ShiftRightArithmeticI16x16 { count }
                if count < 16 =>
            {
                self.packed_shift_lane_term(
                    references,
                    tables,
                    source,
                    lane,
                    before,
                    before_point,
                    expected_int,
                    count,
                    false,
                    depth,
                    concerns,
                )?
            }
            StoreLeU16x8 => self.store_le_lane_term(
                references,
                tables,
                source,
                lane,
                IntegerType::new(IntegerSign::Unsigned, 16).expect("u16 is valid"),
                2,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            StoreLeI16x8 | BitcastI16x16ToU8x32 => self.store_le_lane_term(
                references,
                tables,
                source,
                lane,
                IntegerType::new(IntegerSign::Signed, 16).expect("i16 is valid"),
                2,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            StoreLeU32x4 => self.store_le_lane_term(
                references,
                tables,
                source,
                lane,
                IntegerType::new(IntegerSign::Unsigned, 32).expect("u32 is valid"),
                4,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            StoreLeI32x4 | BitcastI32x8ToU8x32 => self.store_le_lane_term(
                references,
                tables,
                source,
                lane,
                IntegerType::new(IntegerSign::Signed, 32).expect("i32 is valid"),
                4,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            CastU64x2ToU8x16 => self.store_le_lane_term(
                references,
                tables,
                source,
                lane,
                IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid"),
                8,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            LoadLeU16x8 => self.load_le_lane_term(
                references,
                tables,
                source,
                lane,
                2,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            LoadLeU32x4 => self.load_le_lane_term(
                references,
                tables,
                source,
                lane,
                4,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            CastU8x16ToU64x2 => self.load_le_lane_term(
                references,
                tables,
                source,
                lane,
                8,
                before,
                before_point,
                expected_int,
                depth,
                concerns,
            )?,
            ShiftLeftBytesU8x16 { .. }
            | ShiftRightBytesU8x16 { .. }
            | ShiftLeftU32x4 { .. }
            | ShiftLeftI32x4 { .. }
            | ShiftLeftU64x2 { .. }
            | ShiftLeftI16x8 { .. }
            | ShiftLeftI16x16 { .. }
            | ShiftRightLogicalU32x4 { .. }
            | ShiftRightLogicalU64x2 { .. }
            | ShiftRightArithmeticI16x8 { .. }
            | ShiftRightArithmeticI32x4 { .. }
            | ShiftRightArithmeticI16x16 { .. }
            | ShiftRightArithmeticI32x8 { .. }
            | NarrowI16x8ToU8x8Saturating
            | NarrowI16x8ToU8x4Saturating
            | AbsI16x8
            | NarrowI32x4ToI16x4Saturating
            | RoundingShiftRightArithmeticI32x4 { .. }
            | MovemaskU8x16
            | MovemaskU32x4
            | MovemaskU64x2
            | ShiftRightLogicalI16x8 { .. }
            | AbsI8x16
            | AbsI32x4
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
            | LoadLeI32x4
            | CastU16x8ToI16x8
            | CastI16x8ToU16x8
            | CastU32x4ToI32x4
            | CastI32x4ToU32x4
            | ShiftRightLogicalI32x8 { .. }
            | ShiftRightLogicalI16x16 { .. }
            | BitcastU8x32ToI16x16
            | AesMixColumns
            | AesInverseMixColumns
            | MovemaskU8x32
            | AbsI8x32
            | BitcastI8x32ToU8x32
            | BitcastU8x32ToI8x32
            | LoadLeI32x8 => None,
        };
        Ok(term)
    }

    #[allow(clippy::too_many_arguments)]
    fn observe_unpack_lane(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        left: &StructuralArgument,
        right: &StructuralArgument,
        lane: u64,
        (half_len, group_len, high_half): (u64, u64, bool),
        before: (BlockId, usize),
        before_point: ProgramPoint,
        expected_int: IntegerType,
        depth: usize,
        concerns: Construct,
    ) -> Checked<Option<ScalarTerm>> {
        let (from_right, selected_lane) =
            unpack_interleave_source(lane, half_len, group_len, high_half);
        let selected_arg = if from_right { right } else { left };
        self.observe_packed_input_lane(
            references,
            tables,
            selected_arg,
            selected_lane,
            before,
            before_point,
            expected_int,
            depth,
            concerns,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn store_le_lane_term(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        source: &StructuralArgument,
        lane: u64,
        source_int: IntegerType,
        word_bytes: u64,
        before: (BlockId, usize),
        before_point: ProgramPoint,
        expected_int: IntegerType,
        depth: usize,
        concerns: Construct,
    ) -> Checked<Option<ScalarTerm>> {
        let u8_type = unsigned_byte_type();
        let Some(word_term) = self.observe_packed_input_lane(
            references,
            tables,
            source,
            lane / word_bytes,
            before,
            before_point,
            source_int,
            depth,
            concerns,
        )?
        else {
            return Ok(None);
        };
        let byte_shift = (lane % word_bytes) * 8;
        let shifted = if byte_shift == 0 {
            word_term
        } else {
            let Some(shift_const) = integer_constant(u8_type, byte_shift) else {
                return Ok(None);
            };
            let Some(shifted) =
                ScalarTerm::exact_integer_shift_right(source_int, u8_type, word_term, shift_const)
                    .ok()
            else {
                return Ok(None);
            };
            shifted
        };
        let Some(mask_const) = integer_constant(source_int, 255) else {
            return Ok(None);
        };
        let Some(masked) = ScalarTerm::integer_bitwise_and(source_int, shifted, mask_const).ok()
        else {
            return Ok(None);
        };
        Ok(ScalarTerm::integer_exact_cast(source_int, expected_int, masked).ok())
    }

    #[allow(clippy::too_many_arguments)]
    fn load_le_lane_term(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        source: &StructuralArgument,
        lane: u64,
        word_bytes: u64,
        before: (BlockId, usize),
        before_point: ProgramPoint,
        expected_int: IntegerType,
        depth: usize,
        concerns: Construct,
    ) -> Checked<Option<ScalarTerm>> {
        let u8_type = unsigned_byte_type();
        let base_byte = lane * word_bytes;
        let mut combined: Option<ScalarTerm> = None;
        for byte_offset in 0..word_bytes {
            let Some(byte_term) = self.observe_packed_input_lane(
                references,
                tables,
                source,
                base_byte + byte_offset,
                before,
                before_point,
                u8_type,
                depth,
                concerns,
            )?
            else {
                return Ok(None);
            };
            let Some(widened) =
                ScalarTerm::integer_exact_cast(u8_type, expected_int, byte_term).ok()
            else {
                return Ok(None);
            };
            let shifted = if byte_offset == 0 {
                widened
            } else {
                let Some(shift_const) = integer_constant(u8_type, byte_offset * 8) else {
                    return Ok(None);
                };
                let Some(shifted) = ScalarTerm::wrapping_integer_shift_left(
                    expected_int,
                    u8_type,
                    widened,
                    shift_const,
                )
                .ok() else {
                    return Ok(None);
                };
                shifted
            };
            combined = Some(match combined {
                None => shifted,
                Some(accumulator) => {
                    let Some(next) =
                        ScalarTerm::integer_bitwise_or(expected_int, accumulator, shifted).ok()
                    else {
                        return Ok(None);
                    };
                    next
                }
            });
        }
        Ok(combined)
    }

    #[allow(clippy::too_many_arguments)]
    fn packed_shift_lane_term(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        source: &StructuralArgument,
        lane: u64,
        before: (BlockId, usize),
        before_point: ProgramPoint,
        expected_int: IntegerType,
        count: u8,
        shift_left: bool,
        depth: usize,
        concerns: Construct,
    ) -> Checked<Option<ScalarTerm>> {
        let Some(input_term) = self.observe_packed_input_lane(
            references,
            tables,
            source,
            lane,
            before,
            before_point,
            expected_int,
            depth,
            concerns,
        )?
        else {
            return Ok(None);
        };
        if count == 0 {
            return Ok(Some(input_term));
        }
        let u8_type = unsigned_byte_type();
        let Some(count_term) = integer_constant(u8_type, u64::from(count)) else {
            return Ok(None);
        };
        Ok(if shift_left {
            ScalarTerm::wrapping_integer_shift_left(expected_int, u8_type, input_term, count_term)
                .ok()
        } else {
            ScalarTerm::exact_integer_shift_right(expected_int, u8_type, input_term, count_term)
                .ok()
        })
    }
}
