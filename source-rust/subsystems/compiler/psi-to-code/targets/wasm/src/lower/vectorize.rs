// Anchor for counted-loop SIMD vectorization in the Wasm backend.
//
// Because Wasm consumes admitted abstract operations before register selection,
// we recognize counted loops while block edges still name scalar and borrowed
// structural parameters directly. Recognition builds an acyclic vector
// expression DAG (`Expression` / `Node`), schedules it into a stack-machine
// evaluation order (`emit.rs`), and prepends a guarded `v128` prefix before
// the loop header. The vector prefix advances only the induction local (and
// the 32-bit reduction accumulator, if any), so the original scalar header,
// body, and exit remain responsible for short trip counts and the exact tail.
//
// Supported kernels:
// - Elementwise integer (`i8`/`i16`/`i32`) and bit-exact IEEE-754 `f32` maps
// - Widening integer loads (`i16`/`u16` -> `i32`, `u8`/`i8` -> `i16`/`i32`)
//   and in-place multiply-accumulate (`output[i] = ... op output[i]`)
// - Wrapping `i32`/`u32` horizontal reductions and dot products
// - Single-diamond absolute difference and SAD (`diff.rs`), plus low-halfword
//   narrowing wrappers proved from their admitted bodies (`narrow.rs`)

// Scope boundary: we stay strictly conservative on loop structure and memory
// safety. Reference chases, unknown calls, cleanup actions, non-unit induction
// steps, or more than one reduction accumulator keep the loop scalar. In
// addition, because foreign callers can pass raw `wasm32` pointers, `emit.rs`
// guards linear-memory bounds and physical pointer aliasing at runtime before
// issuing the first vector store so partial scalar effects before a fault are
// never reordered.

mod diff;
mod emit;
mod narrow;
#[cfg(test)]
mod tests;

use super::function::FnLowerCtx;
use super::storage::resolve_field_in_layout;
use crate::wasm::codec::{Instruction, ValType};
use crate::wasm::id_table::FlatIdMap;
use crate::wasm::memory::WasmTypeLayoutKind;
use crate::wasm::simd::*;
use abstract_operations::{
    AbstractBlock, AbstractBoundaryResult, AbstractCallTarget, AbstractFunction,
    AbstractOperation as Operation, AbstractOperationPlan, AbstractStructuralCallResult,
    IntegerArithmeticOperator as Arithmetic, IntegerOverflowPolicy as Overflow,
    IntegerShiftDirection, IntegerShiftPolicy,
};
use diff::{DifferencePattern, match_diamond};
use semantic_vocabulary::{
    IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, PlaceId, ScalarType,
    ValueId,
};
use target_vocabulary::{CompilerBuiltinExecution, IeeeFloatArithmeticOperation as FloatOp};
use terminal_psi::{StructuralAccess, StructuralPathSegment as Segment, StructuralTypeShape};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Array {
    base: u32,   // Wasm local holding the base pointer of the borrowed header place.
    offset: u64, // Constant byte displacement from `base` to element 0.
    count: u64,  // Static element count from the FixedBytes layout.
    stride: u64, // Element byte width: 1, 2, or 4.
}

impl Array {
    fn end(self) -> u64 {
        self.offset + self.count * self.stride
    }

    fn resolve(
        header: &AbstractBlock,
        context: &FnLowerCtx<'_>,
        place_aliases: &FlatIdMap<PlaceId, PlaceId>,
        place: PlaceId,
        path: &[Segment],
        scalar: ScalarType,
        write: bool,
    ) -> Option<(Self, ValueId)> {
        let header_place = place_aliases.get(&place).copied().unwrap_or(place);
        let parameter = header.structural_parameter(header_place)?;
        match parameter.access {
            StructuralAccess::MutableBorrow => {}
            StructuralAccess::SharedBorrow if !write => {}
            StructuralAccess::WriteOnlyBorrow if write => {}
            StructuralAccess::Owned
            | StructuralAccess::SharedBorrow
            | StructuralAccess::WriteOnlyBorrow => return None,
        }
        let [
            fields @ ..,
            Segment::RuntimeIndex {
                index: subscript, ..
            },
        ] = path
        else {
            return None;
        };
        let mut aggregate = parameter.structural_type;
        let mut offset = 0u64;
        for segment in fields {
            let Segment::Field(identity) = segment else {
                return None;
            };
            let declaration =
                terminal_psi::find_structural_type(&context.body_plan.structural_types, aggregate)?;
            let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
                return None;
            };
            let field = fields.iter().find(|field| field.identity == *identity)?;
            let (displacement, _, field_type) =
                resolve_field_in_layout(context.layouts, aggregate, None, field.id)?;
            offset = offset.checked_add(displacement)?;
            aggregate = field_type.as_structural()?;
        }
        let WasmTypeLayoutKind::FixedBytes {
            element_size: stride,
            count,
            ..
        } = context.layouts.get(aggregate)?.kind
        else {
            return None;
        };
        let (_, _, Some(element), false, 0) = context.resolve_element_indexing(Some(aggregate))?
        else {
            return None;
        };
        if element != scalar
            || !matches!(stride, 1 | 2 | 4)
            || offset.checked_add(count.checked_mul(stride)?)? > u64::from(u32::MAX)
        {
            return None;
        }
        Some((
            Self {
                base: *context.place_ptr_locals.get(&header_place)?,
                offset,
                count,
                stride,
            },
            *subscript,
        ))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Uniform {
    Constant(i32),
    F32Constant(u32),
    Local(u32, ValType),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Widening {
    None,
    I16ToI32 { signed: bool },
    I8ToI16 { signed: bool },
    I8ToI32 { signed: bool },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PairwiseKind {
    U8ToI32,
    I8ToI32,
    U16ToI32,
    I16ToI32,
}

#[derive(Clone, Copy)]
struct LoadedArray {
    array: Array,
    offset: Option<Uniform>,
    scalar: ScalarType,
}

#[derive(Clone, Copy)]
enum Value {
    Scalar(Uniform),
    OffsetIndex(Uniform),
    MaskedCount(Uniform),
    Loaded(LoadedArray),
    Vector(usize),
    LowHalf(usize),
    PairwiseReduce(usize),
    Accumulator,
}

#[derive(Clone, Copy)]
enum Node {
    Load {
        array: Array,
        offset: Option<Uniform>,
        widening: Widening,
    },
    Broadcast(Uniform),
    Binary(u32, usize, usize),
    Shift(u32, usize, Uniform),
    SignExtendHalf(usize),
    Abs(u64, usize),
    AbsDiff(u64, IntegerSign, usize, usize),
    PairwiseSum(PairwiseKind, usize),
}

#[derive(Default)]
struct Expression {
    nodes: Vec<Node>,
    values: FlatIdMap<ValueId, Value>,
    lane_bytes: u64, // Active vector lane width in bytes (1, 2, or 4); 0 until first vector op fixes it.
    is_float: bool, // True for `f32x4` pipelines; integer and float lanes never mix in one Expression.
}

impl Expression {
    fn push(&mut self, node: Node) -> usize {
        let index = self.nodes.len();
        self.nodes.push(node);
        index
    }

    fn set_lane(&mut self, bytes: u64, is_float: bool) -> Option<()> {
        if self.lane_bytes == 0 {
            self.lane_bytes = bytes;
            self.is_float = is_float;
            Some(())
        } else if self.lane_bytes == bytes && self.is_float == is_float {
            Some(())
        } else {
            None
        }
    }

    fn vector(&mut self, id: ValueId) -> Option<usize> {
        match *self.values.get(&id)? {
            Value::Vector(index) => Some(index),
            Value::Loaded(loaded) => {
                let (bytes, is_float) = match loaded.scalar {
                    ScalarType::Integer(integer) => (u64::from(integer.bits()?) / 8, false),
                    ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => (4, true),
                    ScalarType::UnsizedBoolean
                    | ScalarType::BooleanBits(_)
                    | ScalarType::IeeeFloat(_)
                    | ScalarType::Callable(_) => {
                        return None;
                    }
                };
                if loaded.array.stride != bytes {
                    return None;
                }
                self.set_lane(bytes, is_float)?;
                let node = self.push(Node::Load {
                    array: loaded.array,
                    offset: loaded.offset,
                    widening: Widening::None,
                });
                self.values.insert(id, Value::Vector(node));
                Some(node)
            }
            Value::Scalar(source) => {
                if self.is_float {
                    match source {
                        Uniform::F32Constant(_) | Uniform::Local(_, ValType::F32) => {}
                        Uniform::Constant(_) | Uniform::Local(..) => return None,
                    }
                } else {
                    match source {
                        Uniform::Constant(_) | Uniform::Local(_, ValType::I32 | ValType::I64) => {}
                        Uniform::F32Constant(_) | Uniform::Local(..) => return None,
                    }
                }
                Some(self.push(Node::Broadcast(source)))
            }
            Value::OffsetIndex(_)
            | Value::MaskedCount(_)
            | Value::LowHalf(_)
            | Value::PairwiseReduce(_)
            | Value::Accumulator => None,
        }
    }

    fn shift_count(&self, id: ValueId, policy: IntegerShiftPolicy) -> Option<Uniform> {
        match *self.values.get(&id)? {
            // Wasm already masks the count by the lane width. Elide only
            // the identical source mask, never an arbitrary bitwise AND.
            Value::MaskedCount(source) => Some(source),
            Value::Scalar(Uniform::Constant(count)) if (count as u64) < self.lane_bytes * 8 => {
                Some(Uniform::Constant(count))
            }
            Value::Scalar(source) if policy == IntegerShiftPolicy::Wrapping => Some(source),
            Value::Scalar(_)
            | Value::OffsetIndex(_)
            | Value::Loaded(_)
            | Value::Vector(_)
            | Value::LowHalf(_)
            | Value::PairwiseReduce(_)
            | Value::Accumulator => None,
        }
    }

    fn matches_lane(&self, integer: IntegerType) -> bool {
        !self.is_float && integer.bits().map(u64::from) == Some(self.lane_bytes * 8)
    }

    fn apply_difference(&mut self, result: ValueId, pattern: DifferencePattern) -> Option<()> {
        match pattern {
            DifferencePattern::Ordered {
                left,
                right,
                scalar_type,
            } => {
                let bytes = u64::from(scalar_type.bits()?) / 8;
                self.set_lane(bytes, false)?;
                let left_vec = self.vector(left)?;
                let right_vec = self.vector(right)?;
                let node = self.push(Node::AbsDiff(
                    bytes,
                    scalar_type.sign(),
                    left_vec,
                    right_vec,
                ));
                self.values.insert(result, Value::Vector(node));
                Some(())
            }
            DifferencePattern::WrappedAbs { value, scalar_type } => {
                let bytes = u64::from(scalar_type.bits()?) / 8;
                self.set_lane(bytes, false)?;
                let operand = self.vector(value)?;
                let node = self.push(Node::Abs(bytes, operand));
                self.values.insert(result, Value::Vector(node));
                Some(())
            }
        }
    }

    fn operation(
        &mut self,
        operation: &Operation,
        plan: &AbstractOperationPlan,
        header: &AbstractBlock,
        context: &FnLowerCtx<'_>,
        place_aliases: &FlatIdMap<PlaceId, PlaceId>,
        index: ValueId,
    ) -> Option<()> {
        let (result, value) = match operation {
            Operation::PrimitiveScalarRead {
                result,
                source,
                path,
                ..
            } => {
                let (array, subscript) = Array::resolve(
                    header,
                    context,
                    place_aliases,
                    *source,
                    path,
                    result.scalar_type,
                    false,
                )?;
                let offset = if subscript == index {
                    None
                } else {
                    let Value::OffsetIndex(offset) = *self.values.get(&subscript)? else {
                        return None;
                    };
                    Some(offset)
                };
                match result.scalar_type {
                    ScalarType::Integer(integer)
                        if matches!(integer.bits(), Some(8 | 16 | 32))
                            && array.stride == u64::from(integer.bits()?) / 8 => {}
                    ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) if array.stride == 4 => {}
                    ScalarType::UnsizedBoolean
                    | ScalarType::BooleanBits(_)
                    | ScalarType::Integer(_)
                    | ScalarType::IeeeFloat(_)
                    | ScalarType::Callable(_) => return None,
                }
                (
                    result.value,
                    Value::Loaded(LoadedArray {
                        array,
                        offset,
                        scalar: result.scalar_type,
                    }),
                )
            }
            Operation::IntegerConstant {
                observed: None,
                result,
                value,
                ..
            } => {
                let constant = match *value {
                    IntegerValue::Signed(value) => i32::try_from(value).ok()?,
                    IntegerValue::Unsigned(value) => u32::try_from(value).ok()? as i32,
                };
                (*result, Value::Scalar(Uniform::Constant(constant)))
            }
            Operation::IeeeFloatConstant {
                result,
                value: IeeeFloatValue::Binary32(bits),
                ..
            } => (*result, Value::Scalar(Uniform::F32Constant(*bits))),
            Operation::IntegerArithmetic {
                result,
                arithmetic,
                left,
                right,
                scalar_type,
                ..
            } if arithmetic.is(Overflow::Exact, Arithmetic::Add)
                && scalar_type.sign() == IntegerSign::Unsigned
                && (*left == index || *right == index) =>
            {
                let offset = if *left == index { right } else { left };
                let Value::Scalar(offset) = *self.values.get(offset)? else {
                    return None;
                };
                (*result, Value::OffsetIndex(offset))
            }
            Operation::IntegerArithmetic {
                result,
                scalar_type,
                arithmetic,
                left,
                right,
                ..
            } if arithmetic.policy() == Overflow::Wrapping => {
                let bytes = u64::from(scalar_type.bits()?) / 8;
                self.set_lane(bytes, false)?;
                let opcode = match (self.lane_bytes, arithmetic.operator()) {
                    (4, Arithmetic::Add) => SUBOP_I32X4_ADD,
                    (4, Arithmetic::Subtract) => SUBOP_I32X4_SUB,
                    (4, Arithmetic::Multiply) => SUBOP_I32X4_MUL,
                    (2, Arithmetic::Add) => SUBOP_I16X8_ADD,
                    (2, Arithmetic::Subtract) => SUBOP_I16X8_SUB,
                    (2, Arithmetic::Multiply) => SUBOP_I16X8_MUL,
                    (1, Arithmetic::Add) => SUBOP_I8X16_ADD,
                    (1, Arithmetic::Subtract) => SUBOP_I8X16_SUB,
                    _ => return None,
                };
                let left = self.vector(*left)?;
                let right = self.vector(*right)?;
                (
                    *result,
                    Value::Vector(self.push(Node::Binary(opcode, left, right))),
                )
            }
            Operation::BoundaryCall {
                boundary,
                arguments,
                result: AbstractBoundaryResult::Scalar(scalar_result),
                suspension_crossing: None,
                ..
            } if scalar_result.scalar_type == ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => {
                let Some(CompilerBuiltinExecution::NearestIeeeFloatArithmetic {
                    operation,
                    format: IeeeFloatFormat::Binary32,
                }) = context.compiler_builtins.get(boundary).copied()
                else {
                    return None;
                };
                let opcode = match operation {
                    FloatOp::Add => SUBOP_F32X4_ADD,
                    FloatOp::Subtract => SUBOP_F32X4_SUB,
                    FloatOp::Multiply => SUBOP_F32X4_MUL,
                    FloatOp::DirectedBinary { .. }
                    | FloatOp::DirectedSquareRoot { .. }
                    | FloatOp::DirectedFusedMultiplyAdd { .. }
                    | FloatOp::Divide
                    | FloatOp::Minimum
                    | FloatOp::Maximum
                    | FloatOp::Negate
                    | FloatOp::SquareRoot
                    | FloatOp::ConvertFormat
                    | FloatOp::FromInteger(_)
                    | FloatOp::TruncateToInteger { .. }
                    | FloatOp::MultiplyThenAdd
                    | FloatOp::FusedMultiplyAdd
                    | FloatOp::IsNan
                    | FloatOp::IsInfinite
                    | FloatOp::IsFinite
                    | FloatOp::IsNormal
                    | FloatOp::IsSubnormal
                    | FloatOp::Classify
                    | FloatOp::Compare(_) => return None,
                };
                let [left, right] = arguments.as_slice() else {
                    return None;
                };
                self.set_lane(4, true)?;
                // Preserve exact source operand order for IEEE-754 NaN payload propagation.
                let left = self.vector(*left)?;
                let right = self.vector(*right)?;
                (
                    scalar_result.value,
                    Value::Vector(self.push(Node::Binary(opcode, left, right))),
                )
            }
            Operation::IntegerBitwiseAnd {
                result,
                left,
                right,
                ..
            } => {
                let (Value::Scalar(left), Value::Scalar(right)) =
                    (*self.values.get(left)?, *self.values.get(right)?)
                else {
                    return None;
                };
                let input = match (left, right) {
                    (Uniform::Constant(31), source) | (source, Uniform::Constant(31)) => source,
                    _ => return None,
                };
                (*result, Value::MaskedCount(input))
            }
            Operation::IntegerShift {
                result,
                value_type,
                direction,
                policy,
                value,
                count,
                ..
            } if value_type.bits() == Some(32) => {
                self.set_lane(4, false)?;
                if !self.matches_lane(*value_type) {
                    return None;
                }
                let opcode = match direction {
                    IntegerShiftDirection::Left => SUBOP_I32X4_SHL,
                    IntegerShiftDirection::Right if value_type.sign() == IntegerSign::Signed => {
                        SUBOP_I32X4_SHR_S
                    }
                    IntegerShiftDirection::Right => SUBOP_I32X4_SHR_U,
                };
                let operand = self.vector(*value)?;
                let count = self.shift_count(*count, *policy)?;
                (
                    *result,
                    Value::Vector(self.push(Node::Shift(opcode, operand, count))),
                )
            }
            Operation::CallStructural {
                result: AbstractStructuralCallResult::Scalar(result),
                callee: AbstractCallTarget::Machine(callee),
                opening: None,
                arguments,
                structural_arguments,
                claim_transfers,
                suspension_crossing: None,
                requirement_obligations,
                crash_continuations,
                ..
            } if arguments.len() == 1
                && structural_arguments.is_empty()
                && claim_transfers.is_empty()
                && requirement_obligations.is_empty()
                && crash_continuations.is_empty()
                && narrow::wraps_word_to_halfword(plan, *callee) =>
            {
                let argument = arguments[0];
                self.set_lane(4, false)?;
                (result.value, Value::LowHalf(self.vector(argument)?))
            }
            Operation::IntegerWiden {
                result,
                operand,
                source_type,
                target_type,
                ..
            } => match *self.values.get(operand)? {
                Value::LowHalf(input)
                    if source_type.bits() == Some(16)
                        && source_type.sign() == IntegerSign::Signed
                        && target_type.bits() == Some(32) =>
                {
                    self.set_lane(4, false)?;
                    (
                        *result,
                        Value::Vector(self.push(Node::SignExtendHalf(input))),
                    )
                }
                Value::Loaded(loaded) if loaded.scalar == ScalarType::Integer(*source_type) => {
                    let signed = source_type.sign() == IntegerSign::Signed;
                    let (target_bytes, widening) = match (source_type.bits()?, target_type.bits()?)
                    {
                        (16, 32) => (4, Widening::I16ToI32 { signed }),
                        (8, 16) => (2, Widening::I8ToI16 { signed }),
                        (8, 32) => (4, Widening::I8ToI32 { signed }),
                        _ => return None,
                    };
                    self.set_lane(target_bytes, false)?;
                    let node = self.push(Node::Load {
                        array: loaded.array,
                        offset: loaded.offset,
                        widening,
                    });
                    (*result, Value::Vector(node))
                }
                Value::Vector(input) if target_type.bits() == Some(32) && !self.is_float => {
                    let signed = source_type.sign() == IntegerSign::Signed;
                    let kind = match (self.lane_bytes, source_type.bits()?, signed) {
                        (1, 8, false) => PairwiseKind::U8ToI32,
                        (1, 8, true) => PairwiseKind::I8ToI32,
                        (2, 16, false) => PairwiseKind::U16ToI32,
                        (2, 16, true) => PairwiseKind::I16ToI32,
                        _ => return None,
                    };
                    let node = self.push(Node::PairwiseSum(kind, input));
                    (*result, Value::PairwiseReduce(node))
                }
                Value::Scalar(_)
                | Value::OffsetIndex(_)
                | Value::MaskedCount(_)
                | Value::Loaded(_)
                | Value::Vector(_)
                | Value::LowHalf(_)
                | Value::PairwiseReduce(_)
                | Value::Accumulator => return None,
            },
            Operation::EstablishActivationClaim { .. }
            | Operation::ReleaseActivationClaim { .. }
            | Operation::SplitActivationClaim { .. }
            | Operation::MergeActivationClaim { .. }
            | Operation::EstablishNativeCodeLayout { .. }
            | Operation::MachineAddress { .. }
            | Operation::ActivateTaskRegister { .. }
            | Operation::ReloadSegmentDescriptors { .. }
            | Operation::ReadSegmentSelector { .. }
            | Operation::ReadTaskRegister { .. }
            | Operation::GlobalDescriptorTable { .. }
            | Operation::FxState { .. }
            | Operation::ObserveStorageLocation { .. }
            | Operation::EstablishScalarArray { .. }
            | Operation::EstablishStructuralArray { .. }
            | Operation::EstablishPrimitiveLocal { .. }
            | Operation::PrimitiveLocalStore { .. }
            | Operation::StructuralCaseMembership { .. }
            | Operation::ByteSequenceSubslice { .. }
            | Operation::ByteSequenceRead { .. }
            | Operation::ByteSequencePredicate { .. }
            | Operation::ByteSequenceEqual { .. }
            | Operation::ByteSequenceWrite { .. }
            | Operation::StructuralByteSequenceFieldByteStore { .. }
            | Operation::ByteSequenceStore { .. }
            | Operation::StructuralByteSequenceFieldStore { .. }
            | Operation::StructuralByteViewFieldStore { .. }
            | Operation::StructuralByteSequenceFieldRead { .. }
            | Operation::StructuralByteSequenceFieldLength { .. }
            | Operation::ByteSequenceLength { .. }
            | Operation::EstablishElementView { .. }
            | Operation::ElementViewLength { .. }
            | Operation::ElementViewRead { .. }
            | Operation::ElementViewWrite { .. }
            | Operation::ElementViewSubslice { .. }
            | Operation::ElementViewFixedArray { .. }
            | Operation::WriteOnlyPrimitiveStore { .. }
            | Operation::StructuralScalarFieldStore { .. }
            | Operation::MoveStructuralField { .. }
            | Operation::MoveStructuralValue { .. }
            | Operation::DecomposeStructuralValue { .. }
            | Operation::TransformContent { .. }
            | Operation::PackedIntegerUnary { .. }
            | Operation::PackedIntegerBinary { .. }
            | Operation::PackedFloatUnary { .. }
            | Operation::PackedFloatBinary { .. }
            | Operation::PackedIntegerTernary { .. }
            | Operation::PackedFloatTernary { .. }
            | Operation::StructuralLeafCopy { .. }
            | Operation::StoreStructuralField { .. }
            | Operation::AtomicEvent { .. }
            | Operation::EstablishCase { .. }
            | Operation::EstablishByteSequenceConcatenation { .. }
            | Operation::EstablishByteSequenceLiteral { .. }
            | Operation::EstablishTrivialAffineLocal { .. }
            | Operation::EstablishZeroedStructural { .. }
            | Operation::EstablishStructuralLocal { .. }
            | Operation::EstablishRecord { .. }
            | Operation::CallStructural { .. }
            | Operation::SelectMachine { .. }
            | Operation::BoundaryCall { .. }
            | Operation::PortWrite { .. }
            | Operation::RegisterAccess { .. }
            | Operation::IntegerConstant { .. }
            | Operation::WideIntegerConstant { .. }
            | Operation::IeeeFloatConstant { .. }
            | Operation::FloatResultPolicy { .. }
            | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Operation::IeeeFloatCompare { .. }
            | Operation::BooleanConstant { .. }
            | Operation::StructuralScalarFieldRead { .. }
            | Operation::BooleanNot { .. }
            | Operation::BooleanEqual { .. }
            | Operation::IntegerEqual { .. }
            | Operation::IntegerLessThan { .. }
            | Operation::IntegerLessOrEqual { .. }
            | Operation::IntegerBitwiseNot { .. }
            | Operation::IntegerBitOp { .. }
            | Operation::IntegerExactCast { .. }
            | Operation::ScalarRepresentationView { .. }
            | Operation::ScalarSelect { .. }
            | Operation::ScalarClassify { .. }
            | Operation::ScalarDeclassify { .. }
            | Operation::IntegerBitwiseOr { .. }
            | Operation::IntegerBitwiseXor { .. }
            | Operation::IntegerShift { .. }
            | Operation::IntegerArithmetic { .. }
            | Operation::TrappingInteger { .. }
            | Operation::Jump { .. }
            | Operation::Conditional { .. }
            | Operation::StructuralCase { .. }
            | Operation::Return { .. }
            | Operation::ReturnUnit { .. }
            | Operation::ReturnStructural { .. }
            | Operation::EstablishAccessReference { .. }
            | Operation::BorrowAt { .. }
            | Operation::UpgradeMutability { .. }
            | Operation::EstablishReference { .. }
            | Operation::ReleaseReference { .. }
            | Operation::EliminateEmpty { .. }
            | Operation::InvokeNoNormal { .. }
            | Operation::ExternalCompletion { .. }
            | Operation::Crash { .. }
            | Operation::PrivilegeExit { .. } => return None,
        };
        self.values.insert(result, value);
        Some(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LoopTarget {
    Map { output: Array },
    Reduction { acc_local: u32 },
}

struct CountedLoop {
    index: u32,          // Wasm local for the loop induction variable.
    index_type: ValType, // `I32` or `I64`; guarded in u64 before narrowing to wasm32 element index.
    bound: Uniform,      // Exclusive upper bound on the induction variable.
    target: LoopTarget,
    expression: Expression,
    root: usize, // Index in `expression.nodes` producing the stored or accumulated vector.
}

impl CountedLoop {
    fn recognize(
        plan: &AbstractOperationPlan,
        function: &AbstractFunction,
        header: &AbstractBlock,
        context: &FnLowerCtx<'_>,
    ) -> Option<Self> {
        let [
            constants @ ..,
            Operation::IntegerLessThan {
                result,
                left: header_index,
                right: limit,
                ..
            },
            Operation::Conditional {
                condition,
                when_true,
                ..
            },
        ] = header.operations.as_slice()
        else {
            return None;
        };
        if condition != result
            || !when_true.cleanup_actions.is_empty()
            || header.parameters.is_empty()
            || constants.len() > 1
        {
            return None;
        }
        let mut body = function.block(when_true.target)?;

        // Map header scalar parameters to their Wasm locals and build body aliases
        // when `when_true` (or a forwarding trampoline) passes parameters into `step`.
        let mut expression = Expression::default();
        let mut header_locals: FlatIdMap<ValueId, (u32, ValType, ScalarType)> = FlatIdMap::new();
        for parameter in &header.parameters {
            let &(local, ty) = context.value_locals.get(&parameter.value)?;
            header_locals.insert(parameter.value, (local, ty, parameter.scalar_type));
            if parameter.value != *header_index {
                match parameter.scalar_type {
                    ScalarType::Integer(_) | ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => {
                        expression
                            .values
                            .insert(parameter.value, Value::Scalar(Uniform::Local(local, ty)));
                    }
                    ScalarType::UnsizedBoolean
                    | ScalarType::BooleanBits(_)
                    | ScalarType::IeeeFloat(_)
                    | ScalarType::Callable(_) => {}
                }
            }
        }
        let &(index_local, index_type, _) = header_locals.get(header_index)?;

        let bound = match constants {
            [] => {
                let Value::Scalar(bound) = *expression.values.get(limit)? else {
                    return None;
                };
                bound
            }
            [
                Operation::IntegerConstant {
                    result,
                    value: IntegerValue::Unsigned(bound),
                    observed: None,
                    ..
                },
            ] if result == limit => Uniform::Constant(u32::try_from(*bound).ok()? as i32),
            _ => return None,
        };

        let mut value_aliases: FlatIdMap<ValueId, ValueId> = FlatIdMap::new();
        let mut place_aliases: FlatIdMap<PlaceId, PlaceId> = FlatIdMap::new();
        let compose_edge =
            |edge_bindings: &[abstract_operations::ValueBinding],
             edge_structural: &[abstract_operations::AbstractStructuralBinding],
             value_aliases: &mut FlatIdMap<ValueId, ValueId>,
             place_aliases: &mut FlatIdMap<PlaceId, PlaceId>,
             expression: &mut Expression|
             -> Option<()> {
                for binding in edge_bindings {
                    let root_arg = value_aliases
                        .get(&binding.argument)
                        .copied()
                        .unwrap_or(binding.argument);
                    if !header_locals.contains_key(&root_arg) {
                        return None;
                    }
                    value_aliases.insert(binding.parameter, root_arg);
                    if let Some(&value) = expression.values.get(&root_arg) {
                        expression.values.insert(binding.parameter, value);
                    }
                }
                for binding in edge_structural {
                    if !binding.argument.path.is_empty() {
                        return None;
                    }
                    let root_place = place_aliases
                        .get(&binding.argument.place)
                        .copied()
                        .unwrap_or(binding.argument.place);
                    let header_sp = header.structural_parameter(root_place)?;
                    if header_sp.access == StructuralAccess::Owned
                        || header_sp.access != binding.argument.access
                    {
                        return None;
                    }
                    place_aliases.insert(binding.parameter, root_place);
                }
                Some(())
            };

        compose_edge(
            &when_true.bindings,
            &when_true.structural_bindings,
            &mut value_aliases,
            &mut place_aliases,
            &mut expression,
        )?;
        for _ in 0..2 {
            if let [
                Operation::Jump {
                    target,
                    bindings,
                    structural_bindings,
                    cleanup_actions,
                    ..
                },
            ] = body.operations.as_slice()
                && cleanup_actions.is_empty()
                && *target != header.block
            {
                compose_edge(
                    bindings,
                    structural_bindings,
                    &mut value_aliases,
                    &mut place_aliases,
                    &mut expression,
                )?;
                body = function.block(*target)?;
            } else {
                break;
            }
        }

        let resolve_val = |id: ValueId| value_aliases.get(&id).copied().unwrap_or(id);
        let body_index = body
            .parameters
            .iter()
            .find(|parameter| resolve_val(parameter.value) == *header_index)
            .map_or(*header_index, |parameter| parameter.value);

        // Determine whether the body is straight-line or a single abs-diff diamond.
        let (prefix_ops, diamond, tail_block) =
            if matches!(body.operations.last(), Some(Operation::Conditional { .. }))
                && let Some((prefix, matched)) = match_diamond(function, body)
            {
                (prefix, Some(matched), matched.merge)
            } else {
                (&[][..], None, body)
            };

        let (
            Operation::Jump {
                target: raw_target,
                bindings: raw_bindings,
                structural_bindings: raw_structural,
                cleanup_actions,
                ..
            },
            tail_ops,
        ) = tail_block.operations.split_last()?
        else {
            return None;
        };
        if !cleanup_actions.is_empty() {
            return None;
        }
        // Allow one pure forwarding trampoline block on the backedge to `header`.
        let (target, bindings, structural_bindings) = if *raw_target == header.block {
            (
                *raw_target,
                raw_bindings.as_slice(),
                raw_structural.as_slice(),
            )
        } else {
            let tramp = function.block(*raw_target)?;
            let [
                Operation::Jump {
                    target: tramp_target,
                    bindings: tramp_bindings,
                    structural_bindings: tramp_structural,
                    cleanup_actions: tramp_cleanup,
                    ..
                },
            ] = tramp.operations.as_slice()
            else {
                return None;
            };
            if *tramp_target != header.block
                || !tramp_cleanup.is_empty()
                || !raw_bindings.is_empty()
                || !raw_structural.is_empty()
            {
                return None;
            }
            (
                *tramp_target,
                tramp_bindings.as_slice(),
                tramp_structural.as_slice(),
            )
        };
        if target != header.block
            || prefix_ops.len() + tail_ops.len() > 64
            || bindings.len() != header.parameters.len()
            || structural_bindings.len() != header.structural_parameters.len()
            || !structural_bindings.iter().all(|binding| {
                let source_place = place_aliases
                    .get(&binding.argument.place)
                    .copied()
                    .unwrap_or(binding.argument.place);
                binding.parameter == source_place
                    && binding.argument.path.is_empty()
                    && header
                        .structural_parameter(binding.parameter)
                        .is_some_and(|parameter| {
                            parameter.access != StructuralAccess::Owned
                                && parameter.access == binding.argument.access
                        })
            })
        {
            return None;
        }

        // Identify the updated induction binding and optional reduction accumulator.
        let mut next_index = None;
        let mut acc_info: Option<(ValueId, u32, ValueId)> = None;
        for binding in bindings {
            let arg_resolved = resolve_val(binding.argument);
            if binding.parameter == *header_index {
                if arg_resolved == *header_index {
                    return None;
                }
                next_index = Some(binding.argument);
            } else if arg_resolved != binding.parameter {
                if acc_info.is_some() {
                    return None;
                }
                let &(acc_local, ValType::I32, ScalarType::Integer(int_ty)) =
                    header_locals.get(&binding.parameter)?
                else {
                    return None;
                };
                if int_ty.bits() != Some(32) {
                    return None;
                }
                acc_info = Some((binding.parameter, acc_local, binding.argument));
            }
        }
        let next_index = next_index?;

        // Prevent expressions from accidentally broadcasting the accumulator as an invariant.
        let body_acc = acc_info.map(|(header_acc, _, _)| {
            expression.values.insert(header_acc, Value::Accumulator);
            let mapped = body
                .parameters
                .iter()
                .find(|parameter| resolve_val(parameter.value) == header_acc)
                .map_or(header_acc, |parameter| parameter.value);
            expression.values.insert(mapped, Value::Accumulator);
            mapped
        });

        // Locate the unit increment `index + 1u` in `tail_ops`.
        let mut inc_one = None;
        let mut inc_pos = None;
        for (operation_position, operation) in tail_ops.iter().enumerate() {
            if let Operation::IntegerArithmetic {
                result,
                arithmetic,
                left,
                right,
                scalar_type,
                ..
            } = operation
                && *result == next_index
                && arithmetic.is(Overflow::Exact, Arithmetic::Add)
                && scalar_type.sign() == IntegerSign::Unsigned
                && matches!(scalar_type.bits(), Some(32 | 64))
                && *left == body_index
            {
                let one_pos = tail_ops[..operation_position].iter().position(|prev| {
                    matches!(
                        prev,
                        Operation::IntegerConstant {
                            result: one,
                            observed: None,
                            value: IntegerValue::Unsigned(1),
                            ..
                        } if one == right
                    )
                })?;
                inc_one = Some(one_pos);
                inc_pos = Some(operation_position);
                break;
            }
        }
        let (inc_one, inc_pos) = (inc_one?, inc_pos?);

        // Loop-invariant motion can move the count mask into the preheader.
        // A dominating SSA definition outside this straight-line loop already
        // has a local containing the masked value. Keep the mask itself.
        if diamond.is_none() {
            for operation in tail_ops {
                if let Operation::IntegerShift {
                    count,
                    policy: IntegerShiftPolicy::Wrapping,
                    ..
                } = operation
                    && expression.values.get(count).is_none()
                    && let Some(&(local, ValType::I32)) = context.value_locals.get(count)
                    && function.blocks.iter().any(|block| {
                        block.block != body.block
                            && block.block != header.block
                            && block.operations.iter().any(|definition| {
                                matches!(
                                    definition,
                                    Operation::IntegerBitwiseAnd { result, .. } if result == count
                                )
                            })
                    })
                {
                    expression
                        .values
                        .insert(*count, Value::Scalar(Uniform::Local(local, ValType::I32)));
                }
            }
        }

        // Evaluate prefix operations (before diamond, if any).
        for operation in prefix_ops {
            expression.operation(operation, plan, header, context, &place_aliases, body_index)?;
        }
        if let Some(matched) = diamond {
            expression.apply_difference(matched.result, matched.pattern)?;
        }

        // Evaluate tail operations, capturing either the single map store or the reduction add.
        let mut map_store: Option<(Array, ValueId, ScalarType)> = None;
        let mut reduction_term: Option<ValueId> = None;

        for (operation_position, operation) in tail_ops.iter().enumerate() {
            if operation_position == inc_one || operation_position == inc_pos {
                continue;
            }
            if let Some((_, _, next_acc)) = acc_info {
                if let Operation::IntegerArithmetic {
                    result,
                    scalar_type,
                    arithmetic,
                    left,
                    right,
                    ..
                } = operation
                    && *result == next_acc
                    && arithmetic.is(Overflow::Wrapping, Arithmetic::Add)
                    && scalar_type.bits() == Some(32)
                {
                    let acc_id = body_acc?;
                    let term = if *left == acc_id {
                        *right
                    } else if *right == acc_id {
                        *left
                    } else {
                        return None;
                    };
                    if reduction_term.is_some() {
                        return None;
                    }
                    reduction_term = Some(term);
                    continue;
                }
            } else if let Operation::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                ..
            } = operation
            {
                if map_store.is_some() {
                    return None;
                }
                let (output, subscript) = Array::resolve(
                    header,
                    context,
                    &place_aliases,
                    destination.place(),
                    path,
                    value.scalar_type,
                    true,
                )?;
                if subscript != body_index {
                    return None;
                }
                map_store = Some((output, value.value, value.scalar_type));
                continue;
            }
            expression.operation(operation, plan, header, context, &place_aliases, body_index)?;
        }

        if let Some((_, acc_local, _)) = acc_info {
            let term = reduction_term?;
            let root = match *expression.values.get(&term)? {
                Value::PairwiseReduce(root) => root,
                Value::Vector(root) if expression.lane_bytes == 4 && !expression.is_float => root,
                Value::Loaded(_) => {
                    let root = expression.vector(term)?;
                    if expression.lane_bytes != 4 || expression.is_float {
                        return None;
                    }
                    root
                }
                Value::Scalar(_)
                | Value::OffsetIndex(_)
                | Value::MaskedCount(_)
                | Value::Vector(_)
                | Value::LowHalf(_)
                | Value::Accumulator => return None,
            };
            Some(Self {
                index: index_local,
                index_type,
                bound,
                target: LoopTarget::Reduction { acc_local },
                expression,
                root,
            })
        } else {
            let (output, value_id, value_scalar) = map_store?;
            let root = match *expression.values.get(&value_id)? {
                Value::Vector(root) if output.stride == expression.lane_bytes => root,
                Value::LowHalf(root) if output.stride == 2 && !expression.is_float => root,
                Value::Loaded(_) => {
                    let root = expression.vector(value_id)?;
                    if output.stride != expression.lane_bytes {
                        return None;
                    }
                    root
                }
                Value::Scalar(_)
                | Value::OffsetIndex(_)
                | Value::MaskedCount(_)
                | Value::Vector(_)
                | Value::LowHalf(_)
                | Value::PairwiseReduce(_)
                | Value::Accumulator => return None,
            };
            let is_float_out = matches!(
                value_scalar,
                ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)
            );
            if is_float_out != expression.is_float {
                return None;
            }
            Some(Self {
                index: index_local,
                index_type,
                bound,
                target: LoopTarget::Map { output },
                expression,
                root,
            })
        }
    }
}

pub(super) fn prepend(
    plan: &AbstractOperationPlan,
    function: &AbstractFunction,
    header: &AbstractBlock,
    context: &mut FnLowerCtx<'_>,
    instructions: &mut Vec<Instruction>,
) {
    if let Some(candidate) = CountedLoop::recognize(plan, function, header, context)
        && let Some(schedule) = candidate.schedule()
    {
        candidate.emit(schedule, context, instructions);
    }
}
