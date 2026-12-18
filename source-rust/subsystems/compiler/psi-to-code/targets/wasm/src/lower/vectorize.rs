//! Wasm consumes admitted operations before register selection. Recognize a
//! counted loop while its edges still name the scalar and borrowed parameters.
//! The vector prefix changes only the induction local. The original comparison,
//! scalar body and exit remain responsible for short ranges and the exact tail.
//!
//! Accept one store, fixed arrays with the same runtime index, and no carried
//! value except the unit increment. Record offsets come from the Wasm layout.
//! A reference chase, unknown call, cleanup or changed backedge keeps the loop
//! scalar. The emitter also checks the physical ranges of distinct pointers.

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
    AbstractBlock, AbstractFunction, AbstractOperation as Operation, AbstractOperationPlan,
    IntegerArithmeticOperator as Arithmetic, IntegerOverflowPolicy as Overflow,
    IntegerShiftDirection, IntegerShiftPolicy,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, PlaceId, ScalarType, ValueId};
use terminal_psi::{StructuralAccess, StructuralPathSegment as Segment, StructuralTypeShape};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Array {
    base: u32,
    offset: u64,
    count: u64,
    stride: u64,
}

impl Array {
    fn end(self) -> u64 {
        self.offset + self.count * self.stride
    }

    fn resolve(
        header: &AbstractBlock,
        context: &FnLowerCtx<'_>,
        place: PlaceId,
        path: &[Segment],
        scalar: ScalarType,
        write: bool,
    ) -> Option<(Self, ValueId)> {
        let parameter = header.structural_parameter(place)?;
        match parameter.access {
            StructuralAccess::MutableBorrow => {}
            StructuralAccess::SharedBorrow if !write => {}
            StructuralAccess::WriteOnlyBorrow if write => {}
            _ => return None,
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
            let declaration = context
                .module
                .types
                .structural_types
                .iter()
                .find(|declaration| declaration.id == aggregate)?;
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
            || !matches!(stride, 2 | 4)
            || offset.checked_add(count.checked_mul(stride)?)? > u64::from(u32::MAX)
        {
            return None;
        }
        Some((
            Self {
                base: *context.place_ptr_locals.get(&place)?,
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
    Local(u32, ValType),
}

#[derive(Clone, Copy)]
enum Value {
    Scalar(Uniform),
    OffsetIndex(Uniform),
    MaskedCount(Uniform),
    Vector(usize),
    LowHalf(usize),
}

#[derive(Clone, Copy)]
enum Node {
    Load(Array, Option<Uniform>),
    Broadcast(Uniform),
    Binary(u32, usize, usize),
    Shift(u32, usize, Uniform),
    SignExtendHalf(usize),
}

#[derive(Default)]
struct Expression {
    nodes: Vec<Node>,
    values: FlatIdMap<ValueId, Value>,
    lane_bytes: u64,
}

impl Expression {
    fn push(&mut self, node: Node) -> usize {
        let index = self.nodes.len();
        self.nodes.push(node);
        index
    }

    fn vector(&mut self, id: ValueId) -> Option<usize> {
        match *self.values.get(&id)? {
            Value::Vector(index) => Some(index),
            Value::Scalar(source) => Some(self.push(Node::Broadcast(source))),
            _ => None,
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
            _ => None,
        }
    }

    fn matches_lane(&self, integer: IntegerType) -> bool {
        integer.bits().map(u64::from) == Some(self.lane_bytes * 8)
    }

    fn operation(
        &mut self,
        operation: &Operation,
        plan: &AbstractOperationPlan,
        header: &AbstractBlock,
        context: &FnLowerCtx<'_>,
        index: ValueId,
    ) -> Option<()> {
        let (result, value) = match operation {
            Operation::PrimitiveScalarRead {
                result,
                source,
                path,
                ..
            } => {
                let (array, subscript) =
                    Array::resolve(header, context, *source, path, result.scalar_type, false)?;
                let offset = if subscript == index {
                    None
                } else {
                    let Value::OffsetIndex(offset) = *self.values.get(&subscript)? else {
                        return None;
                    };
                    Some(offset)
                };
                let ScalarType::Integer(integer) = result.scalar_type else {
                    return None;
                };
                if self.lane_bytes == 0 {
                    self.lane_bytes = array.stride;
                }
                if array.stride != self.lane_bytes || !self.matches_lane(integer) {
                    return None;
                }
                (
                    result.value,
                    Value::Vector(self.push(Node::Load(array, offset))),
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
            } if arithmetic.policy() == Overflow::Wrapping && self.matches_lane(*scalar_type) => {
                let opcode = match (self.lane_bytes, arithmetic.operator()) {
                    (4, Arithmetic::Add) => SUBOP_I32X4_ADD,
                    (4, Arithmetic::Subtract) => SUBOP_I32X4_SUB,
                    (4, Arithmetic::Multiply) => SUBOP_I32X4_MUL,
                    (2, Arithmetic::Add) => SUBOP_I16X8_ADD,
                    (2, Arithmetic::Subtract) => SUBOP_I16X8_SUB,
                    (2, Arithmetic::Multiply) => SUBOP_I16X8_MUL,
                    _ => return None,
                };
                let left = self.vector(*left)?;
                let right = self.vector(*right)?;
                (
                    *result,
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
            } if self.lane_bytes == 4 && self.matches_lane(*value_type) => {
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
            Operation::Call {
                result,
                callee,
                arguments,
                suspension_crossing: None,
                requirement_obligations,
                crash_continuations,
                ..
            } if self.lane_bytes == 4
                && requirement_obligations.is_empty()
                && crash_continuations.is_empty()
                && narrow::wraps_word_to_halfword(plan, *callee) =>
            {
                let [argument] = arguments.as_slice() else {
                    return None;
                };
                (*result, Value::LowHalf(self.vector(*argument)?))
            }
            Operation::IntegerWiden {
                result,
                operand,
                source_type,
                target_type,
                ..
            } if source_type.bits() == Some(16)
                && source_type.sign() == IntegerSign::Signed
                && target_type.bits() == Some(32) =>
            {
                let Value::LowHalf(input) = *self.values.get(operand)? else {
                    return None;
                };
                (
                    *result,
                    Value::Vector(self.push(Node::SignExtendHalf(input))),
                )
            }
            _ => return None,
        };
        self.values.insert(result, value);
        Some(())
    }
}

struct CountedLoop {
    index: u32,
    index_type: ValType,
    bound: Uniform,
    output: Array,
    expression: Expression,
    root: usize,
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
                left: index,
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
            || !when_true.bindings.is_empty()
            || !when_true.structural_bindings.is_empty()
            || !when_true.cleanup_actions.is_empty()
        {
            return None;
        }
        let body = function.block(when_true.target)?;
        let [
            operations @ ..,
            Operation::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                ..
            },
            Operation::IntegerConstant {
                result: one,
                observed: None,
                value: IntegerValue::Unsigned(1),
                ..
            },
            Operation::IntegerArithmetic {
                result: next,
                arithmetic,
                left,
                right,
                scalar_type,
                ..
            },
            Operation::Jump {
                target,
                bindings,
                structural_bindings,
                cleanup_actions,
                ..
            },
        ] = body.operations.as_slice()
        else {
            return None;
        };
        if *target != header.block
            || left != index
            || right != one
            || !arithmetic.is(Overflow::Exact, Arithmetic::Add)
            || scalar_type.sign() != IntegerSign::Unsigned
            || !matches!(scalar_type.bits(), Some(32 | 64))
            || !cleanup_actions.is_empty()
            || operations.len() > 64
            || bindings.len() != header.parameters.len()
            || structural_bindings.len() != header.structural_parameters.len()
            || !bindings.iter().all(|binding| {
                binding.argument
                    == if binding.parameter == *index {
                        *next
                    } else {
                        binding.parameter
                    }
            })
            || !structural_bindings.iter().all(|binding| {
                binding.parameter == binding.argument.place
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
        let mut expression = Expression::default();
        let mut induction = None;
        for parameter in &header.parameters {
            let &(local, ty) = context.value_locals.get(&parameter.value)?;
            if parameter.value == *index {
                induction = Some((local, ty));
            } else if matches!(parameter.scalar_type, ScalarType::Integer(_)) {
                expression
                    .values
                    .insert(parameter.value, Value::Scalar(Uniform::Local(local, ty)));
            }
        }
        let (index_local, index_type) = induction?;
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
        let (output, subscript) = Array::resolve(
            header,
            context,
            destination.place(),
            path,
            value.scalar_type,
            true,
        )?;
        if subscript != *index {
            return None;
        }
        for operation in operations {
            expression.operation(operation, plan, header, context, *index)?;
        }
        let root = match *expression.values.get(&value.value)? {
            Value::Vector(root) if output.stride == expression.lane_bytes => root,
            Value::LowHalf(root) if output.stride == 2 => root,
            _ => return None,
        };
        Some(Self {
            index: index_local,
            index_type,
            bound,
            output,
            expression,
            root,
        })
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
