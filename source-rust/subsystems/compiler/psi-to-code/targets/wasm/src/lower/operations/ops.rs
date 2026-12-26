// Lowers non-terminator `AbstractOperation`s (constants, integer/float/SIMD ops, structural reads/writes, views, calls, and activation claims) into Wasm instructions.

use abstract_operations::{
    AbstractCallTarget, AbstractOperation, AbstractStructuralCallResult, IntegerArithmeticOperator,
    IntegerOverflowPolicy, IntegerShiftDirection, IntegerShiftPolicy,
};
use diagnostics::Diagnostic;
use semantic_vocabulary::{
    IeeeFloatComparisonOperation, IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerValue,
    ScalarBitOperation, ScalarType,
};
use terminal_psi::{
    ElementViewRegion, FloatResultPolicy, StorageLocationQuery, StructuralPathSegment,
    TrappingIntegerOperation,
};

use crate::wasm::codec::{BlockType, FuncType, Instruction, MemArg, ValType};
use crate::wasm::lower::activation::{
    emit_establish_activation_claim_unchecked, emit_store_slice_field, emit_zero_struct,
};
use crate::wasm::lower::imports_exports::intern_type_vec;
use crate::wasm::lower::scalar::{
    IntegerLocal, emit_checked_int_conversion, emit_exact_int_conversion, emit_exact_integer_shift,
    emit_integer_carrier, emit_integer_shift, emit_trap_if_true, emit_trapping_arithmetic,
    integer_bit_width, scalar_to_val_type,
};
use crate::wasm::lower::storage::{
    emit_addr_add, emit_addr_const, emit_addr_load, emit_addr_store, emit_addr_sub,
    emit_memory_copy_const_len, emit_memory_zero_const_len, emit_read_sum_tag_i32,
    emit_scalar_load, emit_scalar_store, emit_write_sum_tag, resolve_field_in_layout,
};

use crate::wasm::lower::function::{FnLowerCtx, machine_for_descriptor};
use crate::wasm::lower::integer_arithmetic::Arithmetic;

fn integer_local(
    context: &mut FnLowerCtx<'_>,
    value: semantic_vocabulary::ValueId,
    ty: semantic_vocabulary::IntegerType,
    out: &mut Vec<Instruction>,
) -> IntegerLocal {
    let vt = scalar_to_val_type(ScalarType::Integer(ty), context.is_memory64);
    IntegerLocal {
        ty,
        index: context.ensure_value_as_type(value, vt, out),
    }
}

pub(in crate::wasm::lower) fn lower_operation(
    abstract_operation: &AbstractOperation,
    context: &mut FnLowerCtx<'_>,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    match abstract_operation {
        AbstractOperation::IntegerConstant {
            result,
            scalar_type,
            value,
            ..
        } => {
            let vt = scalar_to_val_type(*scalar_type, context.is_memory64);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, *scalar_type);
            let raw = match *value {
                IntegerValue::Signed(v) => v,
                IntegerValue::Unsigned(v) => v as i128,
            };
            if vt == ValType::I32 {
                out.push(Instruction::I32Const(raw as i32));
            } else {
                out.push(Instruction::I64Const(raw as i64));
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IntegerBitOp {
            result,
            scalar_type,
            operation,
            operand,
            ..
        } => {
            let res_sc = ScalarType::Integer(*scalar_type);
            let bits = integer_bit_width(*scalar_type, context.is_memory64);
            let vt = scalar_to_val_type(res_sc, context.is_memory64);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, res_sc);
            context.push_arg_as_type(*operand, vt, out);
            match (bits, *operation) {
                (32, ScalarBitOperation::TrailingZeros) => out.push(Instruction::I32Ctz),
                (32, ScalarBitOperation::LeadingZeros) => out.push(Instruction::I32Clz),
                (32, ScalarBitOperation::CountOnes) => out.push(Instruction::I32Popcnt),
                (32, ScalarBitOperation::SwapBytes) => {
                    emit_bswap32(context.tmp_i32_a, out);
                }
                (64, ScalarBitOperation::TrailingZeros) => out.push(Instruction::I64Ctz),
                (64, ScalarBitOperation::LeadingZeros) => out.push(Instruction::I64Clz),
                (64, ScalarBitOperation::CountOnes) => out.push(Instruction::I64Popcnt),
                (64, ScalarBitOperation::SwapBytes) => {
                    emit_bswap64(context.tmp_i64_a, out);
                }
                _ => {
                    return Err(vec![Diagnostic::error(format!(
                        "unsupported IntegerBitOp bit width {bits} on Wasm target"
                    ))]);
                }
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::BooleanConstant {
            result,
            result_type,
            value,
            ..
        } => {
            let destination = context.bind_value(*result, ValType::I32);
            context.value_scalars.insert(*result, *result_type);
            out.push(Instruction::I32Const(i32::from(*value)));
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IeeeFloatConstant { result, value, .. } => {
            let sc = ScalarType::IeeeFloat(value.format());
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);
            match *value {
                IeeeFloatValue::Binary32(bits) => out.push(Instruction::F32Const(bits)),
                IeeeFloatValue::Binary64(bits) => out.push(Instruction::F64Const(bits)),
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::EstablishByteSequenceLiteral { place, bytes, .. } => {
            let static_pointer = context.arena.intern_static(bytes, 1);
            let len = bytes.len() as u64;
            context.record_place_ptr(place.id, out);
            out.push(Instruction::LocalTee(context.tmp_addr_a));
            emit_addr_const(static_pointer, context.is_memory64, out);
            emit_addr_store(0, context.is_memory64, out);
            out.push(Instruction::LocalGet(context.tmp_addr_a));
            emit_addr_const(len, context.is_memory64, out);
            emit_addr_store(context.layouts.pointer_size, context.is_memory64, out);
        }
        AbstractOperation::TrappingInteger {
            result,
            operand_type,
            scalar_type,
            operation,
            ..
        } => {
            use IntegerArithmeticOperator as ArithmeticOp;
            use TrappingIntegerOperation as Trap;
            let sc = ScalarType::Integer(*scalar_type);
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);
            let mut arithmetic = |operator, left, right| {
                let lhs = context.ensure_value_as_type(left, vt, out);
                let rhs = context.ensure_value_as_type(right, vt, out);
                emit_trapping_arithmetic(operator, *scalar_type, context.is_memory64, lhs, rhs, out)
            };
            match *operation {
                Trap::Add { left, right } => arithmetic(ArithmeticOp::Add, left, right)?,
                Trap::Subtract { left, right } => arithmetic(ArithmeticOp::Subtract, left, right)?,
                Trap::Multiply { left, right } => arithmetic(ArithmeticOp::Multiply, left, right)?,
                Trap::Divide { left, right } => arithmetic(ArithmeticOp::Divide, left, right)?,
                Trap::Remainder { left, right } => {
                    arithmetic(ArithmeticOp::Remainder, left, right)?
                }
                Trap::ShiftLeft { value, count } | Trap::ShiftRight { value, count } => {
                    let direction = if matches!(operation, Trap::ShiftLeft { .. }) {
                        IntegerShiftDirection::Left
                    } else {
                        IntegerShiftDirection::Right
                    };
                    let value = integer_local(context, value, *scalar_type, out);
                    let count = integer_local(context, count, *operand_type, out);
                    emit_integer_shift(value, count, direction, false, context.is_memory64, out)?;
                }
                Trap::Convert { operand } => {
                    let value = integer_local(context, operand, *operand_type, out);
                    emit_checked_int_conversion(value, *scalar_type, context.is_memory64, out)?;
                }
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IntegerArithmetic {
            result,
            scalar_type,
            arithmetic,
            left,
            right,
            ..
        } => {
            let sc = ScalarType::Integer(*scalar_type);
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let left_local = context.ensure_value_as_type(*left, vt, out);
            let right_local = context.ensure_value_as_type(*right, vt, out);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);

            let policy = arithmetic.policy();
            Arithmetic::new(
                arithmetic.operator(),
                *scalar_type,
                context.is_memory64,
                left_local,
                right_local,
            )?
            .emit(policy, out);
            if policy == IntegerOverflowPolicy::Wrapping {
                emit_integer_carrier(*scalar_type, context.is_memory64, out);
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IntegerBitwiseNot {
            result,
            scalar_type,
            operand,
            ..
        } => {
            let sc = ScalarType::Integer(*scalar_type);
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let source_local = context.get_value_local(*operand, vt);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);
            out.push(Instruction::LocalGet(source_local));
            if vt == ValType::I32 {
                out.push(Instruction::I32Const(-1));
                out.push(Instruction::I32Xor);
            } else {
                out.push(Instruction::I64Const(-1));
                out.push(Instruction::I64Xor);
            }
            emit_integer_carrier(*scalar_type, context.is_memory64, out);
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IntegerBitwiseAnd {
            result,
            scalar_type,
            left,
            right,
            ..
        }
        | AbstractOperation::IntegerBitwiseOr {
            result,
            scalar_type,
            left,
            right,
            ..
        }
        | AbstractOperation::IntegerBitwiseXor {
            result,
            scalar_type,
            left,
            right,
            ..
        } => {
            let sc = ScalarType::Integer(*scalar_type);
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let left_local = context.ensure_value_as_type(*left, vt, out);
            let right_local = context.ensure_value_as_type(*right, vt, out);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);
            out.push(Instruction::LocalGet(left_local));
            out.push(Instruction::LocalGet(right_local));
            let insn = match (abstract_operation, vt) {
                (AbstractOperation::IntegerBitwiseAnd { .. }, ValType::I32) => Instruction::I32And,
                (AbstractOperation::IntegerBitwiseAnd { .. }, _) => Instruction::I64And,
                (AbstractOperation::IntegerBitwiseOr { .. }, ValType::I32) => Instruction::I32Or,
                (AbstractOperation::IntegerBitwiseOr { .. }, _) => Instruction::I64Or,
                (AbstractOperation::IntegerBitwiseXor { .. }, ValType::I32) => Instruction::I32Xor,
                _ => Instruction::I64Xor,
            };
            out.push(insn);
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IntegerShift {
            result,
            value_type,
            count_type,
            policy,
            direction,
            value,
            count,
            ..
        } => {
            let sc = ScalarType::Integer(*value_type);
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let value = integer_local(context, *value, *value_type, out);
            let count = integer_local(context, *count, *count_type, out);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);
            match *policy {
                IntegerShiftPolicy::Exact { .. } => {
                    emit_exact_integer_shift(value, count, *direction, context.is_memory64, out)?;
                }
                IntegerShiftPolicy::Wrapping => {
                    emit_integer_shift(value, count, *direction, true, context.is_memory64, out)?;
                }
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IntegerWiden {
            result,
            source_type,
            target_type,
            operand,
            ..
        } => {
            let src_vt = scalar_to_val_type(ScalarType::Integer(*source_type), context.is_memory64);
            let dst_sc = ScalarType::Integer(*target_type);
            let dst_vt = scalar_to_val_type(dst_sc, context.is_memory64);
            let source_local = context.ensure_value_as_type(*operand, src_vt, out);
            let destination = context.bind_value(*result, dst_vt);
            context.value_scalars.insert(*result, dst_sc);
            out.push(Instruction::LocalGet(source_local));
            if src_vt == ValType::I32 && dst_vt == ValType::I64 {
                out.push(if source_type.sign() == IntegerSign::Signed {
                    Instruction::I64ExtendI32S
                } else {
                    Instruction::I64ExtendI32U
                });
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IntegerExactCast {
            result,
            source_type,
            target_type,
            operand,
            ..
        } => {
            let source = integer_local(context, *operand, *source_type, out);
            let dst_sc = ScalarType::Integer(*target_type);
            let destination =
                context.bind_value(*result, scalar_to_val_type(dst_sc, context.is_memory64));
            context.value_scalars.insert(*result, dst_sc);
            emit_exact_int_conversion(source, *target_type, context.is_memory64, out)?;
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IntegerEqual {
            result,
            result_type,
            left,
            right,
            ..
        }
        | AbstractOperation::IntegerLessThan {
            result,
            result_type,
            left,
            right,
            ..
        }
        | AbstractOperation::IntegerLessOrEqual {
            result,
            result_type,
            left,
            right,
            ..
        } => {
            let (Some(&ScalarType::Integer(lhs)), Some(&ScalarType::Integer(rhs))) = (
                context.value_scalars.get(left),
                context.value_scalars.get(right),
            ) else {
                return Err(vec![Diagnostic::error(
                    "Wasm integer comparison requires both operand types",
                )]);
            };
            let left_signed = lhs.sign() == IntegerSign::Signed;
            let right_signed = rhs.sign() == IntegerSign::Signed;
            let signed = left_signed && right_signed;
            let op_vt = if [lhs, rhs]
                .into_iter()
                .any(|ty| integer_bit_width(ty, context.is_memory64) > 32)
            {
                ValType::I64
            } else {
                ValType::I32
            };
            context.push_arg_as_type(*left, op_vt, out);
            context.push_arg_as_type(*right, op_vt, out);
            let insn = match (abstract_operation, op_vt, signed) {
                (AbstractOperation::IntegerEqual { .. }, ValType::I32, _) => Instruction::I32Eq,
                (AbstractOperation::IntegerEqual { .. }, _, _) => Instruction::I64Eq,
                (AbstractOperation::IntegerLessThan { .. }, ValType::I32, true) => {
                    Instruction::I32LtS
                }
                (AbstractOperation::IntegerLessThan { .. }, ValType::I32, false) => {
                    Instruction::I32LtU
                }
                (AbstractOperation::IntegerLessThan { .. }, _, true) => Instruction::I64LtS,
                (AbstractOperation::IntegerLessThan { .. }, _, false) => Instruction::I64LtU,
                (AbstractOperation::IntegerLessOrEqual { .. }, ValType::I32, true) => {
                    Instruction::I32LeS
                }
                (AbstractOperation::IntegerLessOrEqual { .. }, ValType::I32, false) => {
                    Instruction::I32LeU
                }
                (AbstractOperation::IntegerLessOrEqual { .. }, _, true) => Instruction::I64LeS,
                _ => Instruction::I64LeU,
            };
            out.push(insn);
            // An unsigned comparison covers the nonnegative domain. A negative
            // signed operand only wins an ordering test from the left.
            if left_signed != right_signed {
                let operand = if left_signed { *left } else { *right };
                context.push_arg_as_type(operand, op_vt, out);
                if op_vt == ValType::I32 {
                    out.extend([Instruction::I32Const(0), Instruction::I32LtS]);
                } else {
                    out.extend([Instruction::I64Const(0), Instruction::I64LtS]);
                }
                if left_signed
                    && !matches!(abstract_operation, AbstractOperation::IntegerEqual { .. })
                {
                    out.push(Instruction::I32Or);
                } else {
                    out.extend([Instruction::I32Eqz, Instruction::I32And]);
                }
            }
            let destination = context.bind_value(*result, ValType::I32);
            context.value_scalars.insert(*result, *result_type);
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::BooleanNot {
            result,
            result_type,
            operand,
            ..
        } => {
            let op_loc = context.get_value_local(*operand, ValType::I32);
            let destination = context.bind_value(*result, ValType::I32);
            context.value_scalars.insert(*result, *result_type);
            out.push(Instruction::LocalGet(op_loc));
            out.push(Instruction::I32Eqz);
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::BooleanEqual {
            result,
            result_type,
            left,
            right,
            ..
        } => {
            let left_local = context.get_value_local(*left, ValType::I32);
            let right_local = context.get_value_local(*right, ValType::I32);
            let destination = context.bind_value(*result, ValType::I32);
            context.value_scalars.insert(*result, *result_type);
            out.push(Instruction::LocalGet(left_local));
            out.push(Instruction::LocalGet(right_local));
            out.push(Instruction::I32Eq);
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IeeeFloatCompare {
            result,
            result_type,
            comparison,
            format,
            left,
            right,
            ..
        } => {
            let vt = scalar_to_val_type(ScalarType::IeeeFloat(*format), context.is_memory64);
            let left_local = context.get_value_local(*left, vt);
            let right_local = context.get_value_local(*right, vt);
            let destination = context.bind_value(*result, ValType::I32);
            context.value_scalars.insert(*result, *result_type);
            out.push(Instruction::LocalGet(left_local));
            out.push(Instruction::LocalGet(right_local));
            let insn = match (vt, comparison) {
                (ValType::F32, IeeeFloatComparisonOperation::Equal) => Instruction::F32Eq,
                (ValType::F32, IeeeFloatComparisonOperation::Less) => Instruction::F32Lt,
                (ValType::F32, IeeeFloatComparisonOperation::LessOrEqual) => Instruction::F32Le,
                (ValType::F32, IeeeFloatComparisonOperation::Greater) => Instruction::F32Gt,
                (ValType::F32, IeeeFloatComparisonOperation::GreaterOrEqual) => Instruction::F32Ge,
                (ValType::F32, IeeeFloatComparisonOperation::NotEqual) => Instruction::F32Ne,
                (_, IeeeFloatComparisonOperation::Equal) => Instruction::F64Eq,
                (_, IeeeFloatComparisonOperation::Less) => Instruction::F64Lt,
                (_, IeeeFloatComparisonOperation::LessOrEqual) => Instruction::F64Le,
                (_, IeeeFloatComparisonOperation::Greater) => Instruction::F64Gt,
                (_, IeeeFloatComparisonOperation::GreaterOrEqual) => Instruction::F64Ge,
                (_, IeeeFloatComparisonOperation::NotEqual) => Instruction::F64Ne,
            };
            out.push(insn);
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::FloatResultPolicy {
            result,
            format,
            policy,
            ..
        } => {
            let sc = ScalarType::IeeeFloat(*format);
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);
            let raw_loc = context.get_value_local(policy.raw_result(), vt);
            if let FloatResultPolicy::Saturating { eligible, .. } = policy {
                let elig_loc = context.get_value_local(*eligible, ValType::I32);
                out.push(Instruction::LocalGet(elig_loc));
                out.push(Instruction::I32Eqz);
                emit_trap_if_true(out);
            }
            out.push(Instruction::LocalGet(raw_loc));
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::EstablishPrimitiveLocal { result, value, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            context
                .place_scalars
                .insert(result.place, value.scalar_type);
            let vt = scalar_to_val_type(value.scalar_type, context.is_memory64);
            let vloc = context.get_value_local(value.value, vt);
            context.record_place_ptr(result.place, out);
            out.push(Instruction::LocalGet(vloc));
            emit_scalar_store(value.scalar_type, 0, context.is_memory64, out);
        }
        AbstractOperation::PrimitiveScalarRead {
            result,
            source,
            path,
            ..
        } => {
            let vt = scalar_to_val_type(result.scalar_type, context.is_memory64);
            let destination = context.bind_value(result.value, vt);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            let (offset, _, _) = context.resolve_projection_addr(*source, path, out);
            emit_scalar_load(result.scalar_type, offset, context.is_memory64, out);
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::StructuralScalarFieldRead {
            result,
            source,
            path,
            field,
            ..
        } => {
            let vt = scalar_to_val_type(result.scalar_type, context.is_memory64);
            let destination = context.bind_value(result.value, vt);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            let (base_off, cur_ty) = context.resolve_canonical_projection_addr(*source, path, out);
            let f_off = cur_ty
                .and_then(|tid| resolve_field_in_layout(context.layouts, tid, None, *field))
                .map_or(0, |(offset, _, _)| offset);
            emit_scalar_load(
                result.scalar_type,
                base_off + f_off,
                context.is_memory64,
                out,
            );
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::StructuralScalarFieldStore {
            destination,
            path,
            field,
            value,
            ..
        } => {
            let vt = scalar_to_val_type(value.scalar_type, context.is_memory64);
            let vloc = context.get_value_local(value.value, vt);
            let dest_place = destination.place();
            let (base_off, cur_ty, _) = context.resolve_projection_addr(dest_place, path, out);
            let f_off = cur_ty
                .and_then(|tid| resolve_field_in_layout(context.layouts, tid, None, *field))
                .map_or(0, |(offset, _, _)| offset);
            out.push(Instruction::LocalGet(vloc));
            emit_scalar_store(
                value.scalar_type,
                base_off + f_off,
                context.is_memory64,
                out,
            );
        }
        AbstractOperation::EstablishZeroedStructural { result, .. }
        | AbstractOperation::EstablishStructuralLocal { result, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let byte_size = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            context.record_place_ptr(result.place, out);
            emit_memory_zero_const_len(byte_size, context.is_memory64, out);
        }
        AbstractOperation::MoveStructuralValue { result, source, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let byte_size = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            context.record_place_ptr(result.place, out);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            if field_offset > 0 {
                emit_addr_const(field_offset, context.is_memory64, out);
                emit_addr_add(context.is_memory64, out);
            }
            emit_memory_copy_const_len(byte_size, context.is_memory64, out);
        }
        AbstractOperation::EstablishCase {
            result,
            result_case,
            fields,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            context.record_place_ptr(result.place, out);
            out.push(Instruction::LocalSet(context.tmp_addr_a));
            emit_write_sum_tag(
                context.layouts,
                result.structural_type,
                *result_case,
                context.tmp_addr_a,
                out,
            );
            crate::wasm::lower::ops_ext::emit_record_field_inits(
                result.place,
                result.structural_type,
                Some(*result_case),
                fields,
                context,
                out,
            );
        }
        AbstractOperation::EstablishRecord { result, fields, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let byte_size = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            context.record_place_ptr(result.place, out);
            emit_memory_zero_const_len(byte_size, context.is_memory64, out);
            crate::wasm::lower::ops_ext::emit_record_field_inits(
                result.place,
                result.structural_type,
                None,
                fields,
                context,
                out,
            );
        }
        AbstractOperation::EstablishScalarArray {
            result, elements, ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let elem_stride = context
                .layouts
                .get(result.structural_type)
                .and_then(|layout| match layout.kind {
                    crate::wasm::memory::WasmTypeLayoutKind::FixedBytes {
                        element_size,
                        element_align,
                        ..
                    } => Some(crate::wasm::memory::align_up(
                        element_size.max(1),
                        element_align.max(1),
                    )),
                    crate::wasm::memory::WasmTypeLayoutKind::Empty
                    | crate::wasm::memory::WasmTypeLayoutKind::Scalar(_)
                    | crate::wasm::memory::WasmTypeLayoutKind::PointerSized
                    | crate::wasm::memory::WasmTypeLayoutKind::FatDescriptor
                    | crate::wasm::memory::WasmTypeLayoutKind::Reference(_)
                    | crate::wasm::memory::WasmTypeLayoutKind::Record { .. }
                    | crate::wasm::memory::WasmTypeLayoutKind::Sum { .. } => None,
                })
                .unwrap_or(context.layouts.pointer_size);
            for (element_index, &element_value) in elements.iter().enumerate() {
                let sc = context
                    .value_scalars
                    .get(&element_value)
                    .copied()
                    .unwrap_or(ScalarType::Boolean);
                let vt = scalar_to_val_type(sc, context.is_memory64);
                let vloc = context.get_value_local(element_value, vt);
                context.record_place_ptr(result.place, out);
                out.push(Instruction::LocalGet(vloc));
                emit_scalar_store(
                    sc,
                    (element_index as u64) * elem_stride,
                    context.is_memory64,
                    out,
                );
            }
        }
        AbstractOperation::EstablishStructuralArray {
            result, elements, ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let elem_stride = context
                .layouts
                .get(result.structural_type)
                .and_then(|layout| match layout.kind {
                    crate::wasm::memory::WasmTypeLayoutKind::FixedBytes {
                        element_size,
                        element_align,
                        ..
                    } => Some(crate::wasm::memory::align_up(
                        element_size.max(1),
                        element_align.max(1),
                    )),
                    crate::wasm::memory::WasmTypeLayoutKind::Empty
                    | crate::wasm::memory::WasmTypeLayoutKind::Scalar(_)
                    | crate::wasm::memory::WasmTypeLayoutKind::PointerSized
                    | crate::wasm::memory::WasmTypeLayoutKind::FatDescriptor
                    | crate::wasm::memory::WasmTypeLayoutKind::Reference(_)
                    | crate::wasm::memory::WasmTypeLayoutKind::Record { .. }
                    | crate::wasm::memory::WasmTypeLayoutKind::Sum { .. } => None,
                })
                .unwrap_or(context.layouts.pointer_size);
            for (element_index, elem_arg) in elements.iter().enumerate() {
                context.record_place_ptr(result.place, out);
                let off_bytes = (element_index as u64) * elem_stride;
                if off_bytes > 0 {
                    emit_addr_const(off_bytes, context.is_memory64, out);
                    emit_addr_add(context.is_memory64, out);
                }
                let (soff, _, _) =
                    context.resolve_projection_addr(elem_arg.place, &elem_arg.path, out);
                if soff > 0 {
                    emit_addr_const(soff, context.is_memory64, out);
                    emit_addr_add(context.is_memory64, out);
                }
                emit_memory_copy_const_len(elem_stride, context.is_memory64, out);
            }
        }
        AbstractOperation::StructuralLeafCopy {
            result,
            source,
            path,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let byte_size = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            context.record_place_ptr(result.place, out);
            match path {
                abstract_operations::StructuralCopyPath::Ordinary(segs) => {
                    let (field_offset, _, _) = context.resolve_projection_addr(*source, segs, out);
                    if field_offset > 0 {
                        emit_addr_const(field_offset, context.is_memory64, out);
                        emit_addr_add(context.is_memory64, out);
                    }
                }
                abstract_operations::StructuralCopyPath::Case(segs) => {
                    let (field_offset, _) =
                        context.resolve_canonical_projection_addr(*source, segs, out);
                    if field_offset > 0 {
                        emit_addr_const(field_offset, context.is_memory64, out);
                        emit_addr_add(context.is_memory64, out);
                    }
                }
            }
            emit_memory_copy_const_len(byte_size, context.is_memory64, out);
        }
        AbstractOperation::MoveStructuralField {
            result,
            source,
            path,
            field,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let byte_size = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            context.record_place_ptr(result.place, out);
            let (base_off, cur_ty, _) = context.resolve_projection_addr(source.place(), path, out);
            let f_off = field
                .and_then(|fid| {
                    cur_ty.and_then(|tid| resolve_field_in_layout(context.layouts, tid, None, fid))
                })
                .map_or(0, |(offset, _, _)| offset);
            let total_off = base_off + f_off;
            if total_off > 0 {
                emit_addr_const(total_off, context.is_memory64, out);
                emit_addr_add(context.is_memory64, out);
            }
            emit_memory_copy_const_len(byte_size, context.is_memory64, out);
        }
        AbstractOperation::StoreStructuralField {
            destination,
            path,
            field,
            value,
            ..
        } => {
            let byte_size = context
                .place_types
                .get(&value.place)
                .and_then(|tid| context.layouts.get(*tid))
                .map_or(context.layouts.pointer_size, |layout| layout.size);
            let dest_place = destination.place();
            let (base_off, cur_ty, _) = context.resolve_projection_addr(dest_place, path, out);
            let f_off = field
                .and_then(|fid| {
                    cur_ty.and_then(|tid| resolve_field_in_layout(context.layouts, tid, None, fid))
                })
                .map_or(0, |(offset, _, _)| offset);
            let total_off = base_off + f_off;
            if total_off > 0 {
                emit_addr_const(total_off, context.is_memory64, out);
                emit_addr_add(context.is_memory64, out);
            }
            let (soff, _, _) = context.resolve_projection_addr(value.place, &value.path, out);
            if soff > 0 {
                emit_addr_const(soff, context.is_memory64, out);
                emit_addr_add(context.is_memory64, out);
            }
            emit_memory_copy_const_len(byte_size, context.is_memory64, out);
        }
        AbstractOperation::StructuralCaseMembership {
            result,
            source,
            path,
            case,
            ..
        } => {
            let destination = context.bind_value(result.value, ValType::I32);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            let (field_offset, cur_ty, _) = context.resolve_projection_addr(*source, path, out);
            if field_offset > 0 {
                emit_addr_const(field_offset, context.is_memory64, out);
                emit_addr_add(context.is_memory64, out);
            }
            out.push(Instruction::LocalSet(context.tmp_addr_a));
            if let Some(tid) = cur_ty {
                if let Some(tag_cases) =
                    emit_read_sum_tag_i32(context.layouts, tid, context.tmp_addr_a, out)
                {
                    let expected_tag = tag_cases
                        .iter()
                        .find(|case_layout| case_layout.id == *case)
                        .map(|case_layout| case_layout.tag_value as i32)
                        .unwrap_or(-1);
                    out.push(Instruction::I32Const(expected_tag));
                    out.push(Instruction::I32Eq);
                } else {
                    out.push(Instruction::I32Const(0));
                }
            } else {
                out.push(Instruction::I32Const(0));
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::EstablishElementView {
            result,
            destination,
            source,
            element,
            region,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let elem_stride = context
                .layouts
                .get(*element)
                .map_or(context.layouts.pointer_size, |layout| {
                    crate::wasm::memory::align_up(layout.size, layout.align.max(1))
                });
            let (backing_path, fixed_range) = match source.path.split_last() {
                Some((StructuralPathSegment::FixedRange { start, end }, backing)) => {
                    (backing, Some((*start, *end)))
                }
                _ => (source.path.as_slice(), None),
            };
            let (mut soff, cur_ty, _) =
                context.resolve_projection_addr(source.place, backing_path, out);
            if soff > 0 {
                emit_addr_const(soff, context.is_memory64, out);
                emit_addr_add(context.is_memory64, out);
                soff = 0;
            }
            out.push(Instruction::LocalSet(context.tmp_addr_a));

            let mut decl_shape = cur_ty.and_then(|tid| {
                terminal_psi::find_structural_type(&context.body_plan.structural_types, tid)
                    .map(|decl| &decl.shape)
            });
            if let Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) = decl_shape
            {
                let referent_id = *referent;
                out.push(Instruction::LocalGet(context.tmp_addr_a));
                emit_addr_load(0, context.is_memory64, out);
                out.push(Instruction::LocalSet(context.tmp_addr_a));
                decl_shape = terminal_psi::find_structural_type(
                    &context.body_plan.structural_types,
                    referent_id,
                )
                .map(|decl| &decl.shape);
            }

            let fixed_len = match decl_shape {
                Some(terminal_psi::StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(n),
                    ..
                }) => Some(*n),
                _ => None,
            };
            let is_bounded_owned = matches!(
                decl_shape,
                Some(terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                ))
            );
            let is_view_descriptor = matches!(
                decl_shape,
                Some(terminal_psi::StructuralTypeShape::ElementView { .. })
            ) || matches!(
                decl_shape,
                Some(terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                ))
            );

            if is_view_descriptor {
                out.push(Instruction::LocalGet(context.tmp_addr_a));
                emit_addr_load(soff, context.is_memory64, out);
                out.push(Instruction::LocalSet(context.tmp_addr_b)); // ptr
            } else if is_bounded_owned {
                out.push(Instruction::LocalGet(context.tmp_addr_a));
                emit_addr_const(
                    soff + context.layouts.pointer_size,
                    context.is_memory64,
                    out,
                );
                emit_addr_add(context.is_memory64, out);
                out.push(Instruction::LocalSet(context.tmp_addr_b));
            } else {
                out.push(Instruction::LocalGet(context.tmp_addr_a));
                out.push(Instruction::LocalSet(context.tmp_addr_b)); // ptr is storage address directly
            }

            let len_tmp = context.alloc_local(context.addr_ty);
            match (region, fixed_range) {
                (ElementViewRegion::WholeCollection, Some((start, end))) => {
                    if start > end {
                        out.push(Instruction::Unreachable);
                        emit_addr_const(0, context.is_memory64, out);
                        out.push(Instruction::LocalSet(len_tmp));
                    } else {
                        if let Some(arr_len) = fixed_len {
                            if end > arr_len {
                                out.push(Instruction::Unreachable);
                            }
                        } else if is_view_descriptor {
                            out.push(Instruction::LocalGet(context.tmp_addr_a));
                            emit_addr_load(
                                soff + context.layouts.pointer_size,
                                context.is_memory64,
                                out,
                            );
                            if !context.is_memory64 {
                                out.push(Instruction::I64ExtendI32U);
                            }
                            out.push(Instruction::I64Const(end as i64));
                            out.push(Instruction::I64LtU);
                            emit_trap_if_true(out);
                        } else if is_bounded_owned {
                            out.push(Instruction::LocalGet(context.tmp_addr_a));
                            emit_addr_load(soff, context.is_memory64, out);
                            if !context.is_memory64 {
                                out.push(Instruction::I64ExtendI32U);
                            }
                            out.push(Instruction::I64Const(end as i64));
                            out.push(Instruction::I64LtU);
                            emit_trap_if_true(out);
                        }
                        if start > 0 {
                            out.push(Instruction::LocalGet(context.tmp_addr_b));
                            emit_addr_const(
                                start.saturating_mul(elem_stride),
                                context.is_memory64,
                                out,
                            );
                            emit_addr_add(context.is_memory64, out);
                            out.push(Instruction::LocalSet(context.tmp_addr_b));
                        }
                        emit_addr_const(end - start, context.is_memory64, out);
                        out.push(Instruction::LocalSet(len_tmp));
                    }
                }
                (ElementViewRegion::WholeCollection, None) => {
                    if let Some(arr_len) = fixed_len {
                        emit_addr_const(arr_len, context.is_memory64, out);
                    } else if is_bounded_owned {
                        out.push(Instruction::LocalGet(context.tmp_addr_a));
                        emit_addr_load(soff, context.is_memory64, out);
                    } else {
                        out.push(Instruction::LocalGet(context.tmp_addr_a));
                        emit_addr_load(
                            soff + context.layouts.pointer_size,
                            context.is_memory64,
                            out,
                        );
                    }
                    out.push(Instruction::LocalSet(len_tmp));
                }
                (ElementViewRegion::WholeRepresentation { source_length, .. }, _) => {
                    context.push_value_as_addr(*source_length, out);
                    emit_stride_div_u(elem_stride.max(1), context.is_memory64, out);
                    out.push(Instruction::LocalSet(len_tmp));
                }
                (ElementViewRegion::RepresentationBytes { start, end, .. }, _) => {
                    out.push(Instruction::LocalGet(context.tmp_addr_b));
                    context.push_value_as_addr(*start, out);
                    emit_addr_add(context.is_memory64, out);
                    out.push(Instruction::LocalSet(context.tmp_addr_b));

                    context.push_value_as_i64(*end, out);
                    context.push_value_as_i64(*start, out);
                    out.push(Instruction::I64Sub);
                    crate::wasm::memory64::emit_checked_u64_to_addr(
                        context.is_memory64,
                        context.tmp_i64_b,
                        out,
                    );
                    emit_stride_div_u(elem_stride.max(1), context.is_memory64, out);
                    out.push(Instruction::LocalSet(len_tmp));
                }
            }
            context.record_place_ptr(*destination, out);
            out.push(Instruction::LocalGet(context.tmp_addr_b));
            emit_addr_store(0, context.is_memory64, out);
            context.record_place_ptr(*destination, out);
            out.push(Instruction::LocalGet(len_tmp));
            emit_addr_store(context.layouts.pointer_size, context.is_memory64, out);
        }
        AbstractOperation::ElementViewLength { result, source, .. } => {
            let dst_vt = scalar_to_val_type(result.scalar_type, context.is_memory64);
            let destination = context.bind_value(result.value, dst_vt);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            emit_addr_load(
                field_offset + context.layouts.pointer_size,
                context.is_memory64,
                out,
            );
            if !context.is_memory64 && dst_vt == ValType::I64 {
                out.push(Instruction::I64ExtendI32U);
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::ElementViewRead {
            result,
            source,
            index,
            length,
            path,
            ..
        } => {
            let vt = scalar_to_val_type(result.scalar_type, context.is_memory64);
            let destination = context.bind_value(result.value, vt);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            context.push_value_as_i64(*index, out);
            context.push_value_as_i64(*length, out);
            out.push(Instruction::I64GeU);
            emit_trap_if_true(out);

            let (field_offset, view_ty, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            emit_addr_load(field_offset, context.is_memory64, out);
            let (elem_stride, elem_ty, elem_scalar) =
                context.resolve_element_indexing(view_ty).map_or_else(
                    || {
                        let (elem_sz, _) = context.layouts.scalar_size_align(result.scalar_type);
                        (elem_sz.max(1), None, Some(result.scalar_type))
                    },
                    |(stride, ety, esc, _, _)| (stride.max(1), ety, esc),
                );
            context.push_value_as_addr(*index, out);
            emit_stride_mul(elem_stride, context.is_memory64, out);
            emit_addr_add(context.is_memory64, out);
            let (field_off, _, _) = context.resolve_path_from(elem_ty, elem_scalar, path, out);
            emit_scalar_load(result.scalar_type, field_off, context.is_memory64, out);
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::ElementViewWrite {
            destination,
            index,
            value,
            length,
            path,
            ..
        } => {
            let sc = context
                .value_scalars
                .get(value)
                .copied()
                .unwrap_or(ScalarType::Boolean);
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let vloc = context.get_value_local(*value, vt);
            context.push_value_as_i64(*index, out);
            context.push_value_as_i64(*length, out);
            out.push(Instruction::I64GeU);
            emit_trap_if_true(out);

            let (field_offset, view_ty, _) =
                context.resolve_projection_addr(destination.place, &destination.path, out);
            emit_addr_load(field_offset, context.is_memory64, out);
            let (elem_stride, elem_ty, elem_scalar) =
                context.resolve_element_indexing(view_ty).map_or_else(
                    || {
                        let (elem_sz, _) = context.layouts.scalar_size_align(sc);
                        (elem_sz.max(1), None, Some(sc))
                    },
                    |(stride, ety, esc, _, _)| (stride.max(1), ety, esc),
                );
            context.push_value_as_addr(*index, out);
            emit_stride_mul(elem_stride, context.is_memory64, out);
            emit_addr_add(context.is_memory64, out);
            let (field_off, _, _) = context.resolve_path_from(elem_ty, elem_scalar, path, out);
            out.push(Instruction::LocalGet(vloc));
            emit_scalar_store(sc, field_off, context.is_memory64, out);
        }
        AbstractOperation::ByteSequenceWrite {
            destination,
            index,
            value,
            length,
            ..
        } => {
            let val_loc = context.get_value_local(*value, ValType::I32);
            context.push_value_as_i64(*index, out);
            context.push_value_as_i64(*length, out);
            out.push(Instruction::I64GeU);
            emit_trap_if_true(out);

            let (field_offset, _, _) =
                context.resolve_projection_addr(destination.place, &destination.path, out);
            emit_addr_load(field_offset, context.is_memory64, out);
            context.push_value_as_addr(*index, out);
            emit_addr_add(context.is_memory64, out);
            out.push(Instruction::LocalGet(val_loc));
            out.push(Instruction::I32Store8(MemArg {
                align: 0,
                offset: 0,
            }));
        }
        AbstractOperation::ByteSequenceSubslice {
            result,
            source,
            start,
            end,
            length,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            context.push_value_as_i64(*end, out);
            context.push_value_as_i64(*length, out);
            out.push(Instruction::I64GtU);
            context.push_value_as_i64(*start, out);
            context.push_value_as_i64(*end, out);
            out.push(Instruction::I64GtU);
            out.push(Instruction::I32Or);
            emit_trap_if_true(out);

            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            emit_addr_load(field_offset, context.is_memory64, out);
            context.push_value_as_addr(*start, out);
            emit_addr_add(context.is_memory64, out);
            out.push(Instruction::LocalSet(context.tmp_addr_a));

            context.push_value_as_i64(*end, out);
            context.push_value_as_i64(*start, out);
            out.push(Instruction::I64Sub);
            crate::wasm::memory64::emit_checked_u64_to_addr(
                context.is_memory64,
                context.tmp_i64_b,
                out,
            );
            out.push(Instruction::LocalSet(context.tmp_addr_b));

            context.record_place_ptr(result.place, out);
            out.push(Instruction::LocalGet(context.tmp_addr_a));
            emit_addr_store(0, context.is_memory64, out);
            context.record_place_ptr(result.place, out);
            out.push(Instruction::LocalGet(context.tmp_addr_b));
            emit_addr_store(context.layouts.pointer_size, context.is_memory64, out);
        }
        AbstractOperation::ElementViewSubslice {
            result,
            source,
            start,
            end,
            length,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let stride = context
                .resolve_element_indexing(Some(result.structural_type))
                .map_or(context.layouts.pointer_size, |(stride, _, _, _, _)| {
                    stride.max(1)
                });

            context.push_value_as_i64(*end, out);
            context.push_value_as_i64(*length, out);
            out.push(Instruction::I64GtU);
            context.push_value_as_i64(*start, out);
            context.push_value_as_i64(*end, out);
            out.push(Instruction::I64GtU);
            out.push(Instruction::I32Or);
            emit_trap_if_true(out);

            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            emit_addr_load(field_offset, context.is_memory64, out);
            context.push_value_as_addr(*start, out);
            emit_stride_mul(stride, context.is_memory64, out);
            emit_addr_add(context.is_memory64, out);
            out.push(Instruction::LocalSet(context.tmp_addr_a));

            context.push_value_as_i64(*end, out);
            context.push_value_as_i64(*start, out);
            out.push(Instruction::I64Sub);
            crate::wasm::memory64::emit_checked_u64_to_addr(
                context.is_memory64,
                context.tmp_i64_b,
                out,
            );
            out.push(Instruction::LocalSet(context.tmp_addr_b));

            context.record_place_ptr(result.place, out);
            out.push(Instruction::LocalGet(context.tmp_addr_a));
            emit_addr_store(0, context.is_memory64, out);
            context.record_place_ptr(result.place, out);
            out.push(Instruction::LocalGet(context.tmp_addr_b));
            emit_addr_store(context.layouts.pointer_size, context.is_memory64, out);
        }
        AbstractOperation::ScalarRepresentationView {
            result,
            source_type,
            target_type,
            operand,
            ..
        } => {
            let src_vt = scalar_to_val_type(*source_type, context.is_memory64);
            let dst_vt = scalar_to_val_type(*target_type, context.is_memory64);
            let source_local = context.get_value_local(*operand, src_vt);
            let destination = context.bind_value(*result, dst_vt);
            context.value_scalars.insert(*result, *target_type);
            out.push(Instruction::LocalGet(source_local));
            match (src_vt, dst_vt) {
                (ValType::I32, ValType::F32) => out.push(Instruction::F32ReinterpretI32),
                (ValType::F32, ValType::I32) => out.push(Instruction::I32ReinterpretF32),
                (ValType::I64, ValType::F64) => out.push(Instruction::F64ReinterpretI64),
                (ValType::F64, ValType::I64) => out.push(Instruction::I64ReinterpretF64),
                (ValType::I32, ValType::I64) => out.push(Instruction::I64ExtendI32U),
                (ValType::I64, ValType::I32) => out.push(Instruction::I32WrapI64),
                _ => {}
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
            result,
            format,
            left,
            right,
            addend,
            ..
        } => {
            let sc = ScalarType::IeeeFloat(*format);
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let left_local = context.get_value_local(*left, vt);
            let right_local = context.get_value_local(*right, vt);
            let addend_local = context.get_value_local(*addend, vt);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);
            // `AbstractOperation::NearestIeeeFloatFusedMultiplyAdd` lowers as unfused `mul` + `add`
            // on Wasm because core Wasm has no scalar FMA instruction.
            out.push(Instruction::LocalGet(left_local));
            out.push(Instruction::LocalGet(right_local));
            if *format == IeeeFloatFormat::Binary32 {
                out.push(Instruction::F32Mul);
                out.push(Instruction::LocalGet(addend_local));
                out.push(Instruction::F32Add);
            } else {
                out.push(Instruction::F64Mul);
                out.push(Instruction::LocalGet(addend_local));
                out.push(Instruction::F64Add);
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::BorrowAt {
            result,
            address,
            element_count,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            if let Some(count) = element_count {
                context.push_value_as_i64(*address, out);
                crate::wasm::memory64::emit_checked_u64_to_addr(
                    context.is_memory64,
                    context.tmp_i64_b,
                    out,
                );
                out.push(Instruction::LocalSet(context.tmp_addr_a));
                context.push_value_as_i64(*count, out);
                crate::wasm::memory64::emit_checked_u64_to_addr(
                    context.is_memory64,
                    context.tmp_i64_b,
                    out,
                );
                out.push(Instruction::LocalSet(context.tmp_addr_b));

                context.record_place_ptr(result.place, out);
                out.push(Instruction::LocalGet(context.tmp_addr_a));
                emit_addr_store(0, context.is_memory64, out);
                context.record_place_ptr(result.place, out);
                out.push(Instruction::LocalGet(context.tmp_addr_b));
                emit_addr_store(context.layouts.pointer_size, context.is_memory64, out);
                return Ok(());
            }
            let addr_loc = context.ensure_value_as_type(*address, context.addr_ty, out);
            context.record_place_ptr(result.place, out);
            out.push(Instruction::LocalGet(addr_loc));
            emit_addr_store(
                u64::from(context.layouts.reference_layout.address_byte_offset),
                context.is_memory64,
                out,
            );
        }
        AbstractOperation::UpgradeMutability { result, source, .. }
        | AbstractOperation::EstablishAccessReference { result, source, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            context.record_place_ptr(result.place, out);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            if field_offset > 0 {
                emit_addr_const(field_offset, context.is_memory64, out);
                emit_addr_add(context.is_memory64, out);
            }
            emit_memory_copy_const_len(
                context.layouts.reference_layout.byte_size as u64,
                context.is_memory64,
                out,
            );
        }
        AbstractOperation::EstablishReference { result, source, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            context.record_place_ptr(result.place, out);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            if field_offset > 0 {
                emit_addr_const(field_offset, context.is_memory64, out);
                emit_addr_add(context.is_memory64, out);
            }
            emit_addr_store(
                u64::from(context.layouts.reference_layout.address_byte_offset),
                context.is_memory64,
                out,
            );
        }
        AbstractOperation::ObserveStorageLocation {
            query,
            result,
            source,
            path,
            ..
        } => match query {
            StorageLocationQuery::Address => {
                let destination = context.bind_value(result.value, context.addr_ty);
                context
                    .value_scalars
                    .insert(result.value, result.scalar_type);
                let (field_offset, _, _) = context.resolve_projection_addr(*source, path, out);
                if field_offset > 0 {
                    emit_addr_const(field_offset, context.is_memory64, out);
                    emit_addr_add(context.is_memory64, out);
                }
                out.push(Instruction::LocalSet(destination));
            }
            StorageLocationQuery::Alignment => {
                let destination = context.bind_value(result.value, ValType::I64);
                context
                    .value_scalars
                    .insert(result.value, result.scalar_type);
                let align = context
                    .place_types
                    .get(source)
                    .and_then(|tid| context.layouts.get(*tid))
                    .map_or(context.layouts.pointer_align, |layout| layout.align.max(1));
                out.push(Instruction::I64Const(align as i64));
                out.push(Instruction::LocalSet(destination));
            }
        },
        AbstractOperation::ByteSequenceLength { result, source, .. } => {
            let dst_vt = scalar_to_val_type(result.scalar_type, context.is_memory64);
            let destination = context.bind_value(result.value, dst_vt);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            emit_addr_load(
                field_offset + context.layouts.pointer_size,
                context.is_memory64,
                out,
            );
            if !context.is_memory64 && dst_vt == ValType::I64 {
                out.push(Instruction::I64ExtendI32U);
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::ByteSequenceRead {
            result,
            source,
            index,
            length,
            ..
        } => {
            let destination = context.bind_value(result.value, ValType::I32);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            context.push_value_as_i64(*index, out);
            context.push_value_as_i64(*length, out);
            out.push(Instruction::I64GeU);
            emit_trap_if_true(out);

            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            emit_addr_load(field_offset, context.is_memory64, out);
            context.push_value_as_addr(*index, out);
            emit_addr_add(context.is_memory64, out);
            out.push(Instruction::I32Load8U(MemArg {
                align: 0,
                offset: 0,
            }));
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::Call {
            callee,
            arguments,
            result,
            scalar_type,
            ..
        } => {
            let fn_metas = context.fn_metas;
            if let Some(callee_meta) = fn_metas.get(callee) {
                for (arg_index, &arg_v) in arguments.iter().enumerate() {
                    let arg_vt = callee_meta
                        .sig
                        .params
                        .get(arg_index)
                        .copied()
                        .unwrap_or(ValType::I32);
                    context.push_arg_as_type(arg_v, arg_vt, out);
                }
                out.push(Instruction::Call(callee_meta.wasm_func_idx));
                let res_vt = scalar_to_val_type(*scalar_type, context.is_memory64);
                let destination = context.bind_value(*result, res_vt);
                context.value_scalars.insert(*result, *scalar_type);
                out.push(Instruction::LocalSet(destination));
            }
        }
        AbstractOperation::CallStructural {
            callee,
            arguments,
            structural_arguments,
            result,
            ..
        } => match callee {
            AbstractCallTarget::Machine(mid) => {
                let fn_metas = context.fn_metas;
                if let Some(callee_meta) = fn_metas.get(mid) {
                    for (arg_index, &arg_v) in arguments.iter().enumerate() {
                        let vt = callee_meta
                            .sig
                            .params
                            .get(arg_index)
                            .copied()
                            .unwrap_or(ValType::I32);
                        context.push_arg_as_type(arg_v, vt, out);
                    }
                    for sa in structural_arguments {
                        let (field_offset, _, _) =
                            context.resolve_projection_addr(sa.place, &sa.path, out);
                        if field_offset > 0 {
                            emit_addr_const(field_offset, context.is_memory64, out);
                            emit_addr_add(context.is_memory64, out);
                        }
                    }
                    if callee_meta.sret_size.is_some()
                        && let AbstractStructuralCallResult::Structural { result: sret, .. } =
                            result
                    {
                        context.place_types.insert(sret.place, sret.structural_type);
                        context.record_place_ptr(sret.place, out);
                    }
                    out.push(Instruction::Call(callee_meta.wasm_func_idx));
                    if let AbstractStructuralCallResult::Scalar(scalar_result) = result {
                        let vt = scalar_to_val_type(scalar_result.scalar_type, context.is_memory64);
                        let destination = context.bind_value(scalar_result.value, vt);
                        context
                            .value_scalars
                            .insert(scalar_result.value, scalar_result.scalar_type);
                        out.push(Instruction::LocalSet(destination));
                    } else {
                        for _ in 0..callee_meta.sig.results.len() {
                            out.push(Instruction::Drop);
                        }
                    }
                }
            }
            AbstractCallTarget::Callable {
                callee: desc_val, ..
            } => {
                let desc_loc = context.get_value_local(*desc_val, ValType::I32);
                let has_structural_result =
                    matches!(result, AbstractStructuralCallResult::Structural { .. });
                let mut p_types: Vec<ValType> = Vec::with_capacity(
                    arguments.len()
                        + structural_arguments.len()
                        + usize::from(has_structural_result),
                );
                for arg_value in arguments {
                    p_types.push(
                        context
                            .value_scalars
                            .get(arg_value)
                            .map_or(ValType::I32, |scalar| {
                                scalar_to_val_type(*scalar, context.is_memory64)
                            }),
                    );
                }
                for _ in structural_arguments {
                    p_types.push(context.addr_ty);
                }
                if has_structural_result {
                    p_types.push(context.addr_ty);
                }
                let scalar_result_vt = match result {
                    AbstractStructuralCallResult::Scalar(s) => {
                        Some(scalar_to_val_type(s.scalar_type, context.is_memory64))
                    }
                    AbstractStructuralCallResult::Unit
                    | AbstractStructuralCallResult::Structural { .. } => None,
                };
                for (arg_index, &arg_v) in arguments.iter().enumerate() {
                    out.push(Instruction::LocalGet(
                        context.get_value_local(arg_v, p_types[arg_index]),
                    ));
                }
                let type_idx = intern_type_vec(
                    context.types,
                    FuncType {
                        params: p_types,
                        results: scalar_result_vt.into_iter().collect(),
                    },
                );
                for sa in structural_arguments {
                    let (field_offset, _, _) =
                        context.resolve_projection_addr(sa.place, &sa.path, out);
                    if field_offset > 0 {
                        emit_addr_const(field_offset, context.is_memory64, out);
                        emit_addr_add(context.is_memory64, out);
                    }
                }
                if let AbstractStructuralCallResult::Structural { result: sret, .. } = result {
                    context.place_types.insert(sret.place, sret.structural_type);
                    context.record_place_ptr(sret.place, out);
                }
                out.push(Instruction::LocalGet(desc_loc));
                out.push(Instruction::I32Eqz);
                emit_trap_if_true(out);
                out.push(Instruction::LocalGet(desc_loc));
                out.push(Instruction::CallIndirect {
                    type_idx,
                    table_idx: 0,
                });
                if let (AbstractStructuralCallResult::Scalar(scalar_result), Some(result_vt)) =
                    (result, scalar_result_vt)
                {
                    let destination = context.bind_value(scalar_result.value, result_vt);
                    context
                        .value_scalars
                        .insert(scalar_result.value, scalar_result.scalar_type);
                    out.push(Instruction::LocalSet(destination));
                }
            }
        },
        AbstractOperation::SelectMachine {
            result, descriptor, ..
        } => {
            let slot = machine_for_descriptor(context.body_plan, *descriptor)
                .and_then(|mid| context.table_slots.get(&mid).copied())
                .unwrap_or(0);
            let destination = context.bind_value(result.value, ValType::I32);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            out.push(Instruction::I32Const(slot as i32));
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::MachineAddress {
            result, machine, ..
        } => {
            let slot = context.table_slots.get(machine).copied().unwrap_or(0);
            let destination = context.bind_value(result.value, context.addr_ty);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            emit_addr_const(u64::from(slot), context.is_memory64, out);
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::BoundaryCall {
            psi_operation,
            boundary,
            arguments,
            structural_arguments,
            result,
            ..
        } => {
            crate::wasm::lower::ops_ext::lower_boundary_call_inner(
                *boundary,
                Some((*psi_operation).into()),
                arguments,
                structural_arguments,
                Some(result),
                context,
                out,
            )?;
        }
        AbstractOperation::PrimitiveLocalStore {
            destination, value, ..
        } => {
            let vt = scalar_to_val_type(value.scalar_type, context.is_memory64);
            let vloc = context.get_value_local(value.value, vt);
            context
                .place_scalars
                .insert(*destination, value.scalar_type);
            context.record_place_ptr(*destination, out);
            out.push(Instruction::LocalGet(vloc));
            emit_scalar_store(value.scalar_type, 0, context.is_memory64, out);
        }
        AbstractOperation::WriteOnlyPrimitiveStore {
            destination,
            path,
            value,
            ..
        } => {
            let vt = scalar_to_val_type(value.scalar_type, context.is_memory64);
            let vloc = context.get_value_local(value.value, vt);
            let dest_place = destination.place();
            let (field_offset, _, _) = context.resolve_projection_addr(dest_place, path, out);
            out.push(Instruction::LocalGet(vloc));
            emit_scalar_store(value.scalar_type, field_offset, context.is_memory64, out);
        }
        AbstractOperation::StructuralByteViewFieldStore {
            destination,
            path,
            field,
            source,
            ..
        } => {
            let (mut current_offset, cur_ty, _) =
                context.resolve_projection_addr(*destination, path, out);
            if let Some(fid) = field
                && let Some(tid) = cur_ty
                && let Some((foff, _, _)) =
                    resolve_field_in_layout(context.layouts, tid, None, *fid)
            {
                current_offset += foff;
            }
            if current_offset > 0 {
                emit_addr_const(current_offset, context.is_memory64, out);
                emit_addr_add(context.is_memory64, out);
            }
            context.record_place_ptr(*source, out);
            emit_memory_copy_const_len(context.layouts.pointer_size * 2, context.is_memory64, out);
        }
        AbstractOperation::StructuralByteSequenceFieldLength {
            result,
            source,
            path,
            field,
            ..
        } => {
            let dst_vt = scalar_to_val_type(result.scalar_type, context.is_memory64);
            let destination = context.bind_value(result.value, dst_vt);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            let (mut current_offset, cur_ty, _) =
                context.resolve_projection_addr(*source, path, out);
            if let Some(tid) = cur_ty
                && let Some((foff, _, _)) =
                    resolve_field_in_layout(context.layouts, tid, None, *field)
            {
                current_offset += foff;
            }
            emit_addr_load(
                current_offset + context.layouts.pointer_size,
                context.is_memory64,
                out,
            );
            if !context.is_memory64 && dst_vt == ValType::I64 {
                out.push(Instruction::I64ExtendI32U);
            }
            out.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::ElementViewFixedArray {
            result,
            source,
            length,
            extent,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            context.push_value_as_i64(*length, out);
            out.push(Instruction::I64Const(*extent as i64));
            out.push(Instruction::I64Ne);
            emit_trap_if_true(out);

            context.record_place_ptr(result.place, out);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            emit_addr_load(field_offset, context.is_memory64, out);
            emit_addr_store(
                u64::from(context.layouts.reference_layout.address_byte_offset),
                context.is_memory64,
                out,
            );
        }
        AbstractOperation::PackedIntegerUnary {
            result,
            operation,
            source,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let src_ptr = context.resolve_structural_arg_ptr(source.place, &source.path, out);
            context.record_place_ptr(result.place, out);
            let dst_ptr = context.alloc_local(context.addr_ty);
            out.push(Instruction::LocalSet(dst_ptr));
            crate::wasm::simd::emit_packed_integer_unary(
                context, *operation, src_ptr, dst_ptr, out,
            );
        }
        AbstractOperation::PackedIntegerBinary {
            result,
            operation,
            left,
            right,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let left_ptr = context.resolve_structural_arg_ptr(left.place, &left.path, out);
            let right_ptr = context.resolve_structural_arg_ptr(right.place, &right.path, out);
            context.record_place_ptr(result.place, out);
            let dst_ptr = context.alloc_local(context.addr_ty);
            out.push(Instruction::LocalSet(dst_ptr));
            crate::wasm::simd::emit_packed_integer_binary(
                context, *operation, left_ptr, right_ptr, dst_ptr, out,
            );
        }
        AbstractOperation::PackedFloatUnary {
            result,
            operation,
            source,
            ..
        } => {
            if matches!(
                operation,
                semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x4ToF32x4
                    | semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToF16x4
                    | semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x8ToF32x8
                    | semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToF16x8
            ) {
                return Err(vec![Diagnostic::error(
                    "packed binary16 conversions are unsupported on Wasm targets",
                )]);
            }
            context
                .place_types
                .insert(result.place, result.structural_type);
            let src_ptr = context.resolve_structural_arg_ptr(source.place, &source.path, out);
            context.record_place_ptr(result.place, out);
            let dst_ptr = context.alloc_local(context.addr_ty);
            out.push(Instruction::LocalSet(dst_ptr));
            crate::wasm::simd::emit_packed_float_unary(context, *operation, src_ptr, dst_ptr, out);
        }
        AbstractOperation::PackedFloatBinary {
            result,
            operation,
            left,
            right,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let left_ptr = context.resolve_structural_arg_ptr(left.place, &left.path, out);
            let right_ptr = context.resolve_structural_arg_ptr(right.place, &right.path, out);
            context.record_place_ptr(result.place, out);
            let dst_ptr = context.alloc_local(context.addr_ty);
            out.push(Instruction::LocalSet(dst_ptr));
            crate::wasm::simd::emit_packed_float_binary(
                context, *operation, left_ptr, right_ptr, dst_ptr, out,
            );
        }
        AbstractOperation::PackedIntegerTernary {
            result,
            operation,
            a,
            b,
            c,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let a_ptr = context.resolve_structural_arg_ptr(a.place, &a.path, out);
            let b_ptr = context.resolve_structural_arg_ptr(b.place, &b.path, out);
            let c_ptr = context.resolve_structural_arg_ptr(c.place, &c.path, out);
            context.record_place_ptr(result.place, out);
            let dst_ptr = context.alloc_local(context.addr_ty);
            out.push(Instruction::LocalSet(dst_ptr));
            crate::wasm::simd::emit_packed_integer_ternary(
                context, *operation, a_ptr, b_ptr, c_ptr, dst_ptr, out,
            );
        }
        AbstractOperation::PackedFloatTernary {
            result,
            operation,
            a,
            b,
            c,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let a_ptr = context.resolve_structural_arg_ptr(a.place, &a.path, out);
            let b_ptr = context.resolve_structural_arg_ptr(b.place, &b.path, out);
            let c_ptr = context.resolve_structural_arg_ptr(c.place, &c.path, out);
            context.record_place_ptr(result.place, out);
            let dst_ptr = context.alloc_local(context.addr_ty);
            out.push(Instruction::LocalSet(dst_ptr));
            crate::wasm::simd::emit_packed_float_ternary(
                context, *operation, a_ptr, b_ptr, c_ptr, dst_ptr, out,
            );
        }
        AbstractOperation::AtomicEvent { event, .. } => {
            crate::wasm::lower::ops_ext::lower_atomic_event(event, context, out)?;
        }
        AbstractOperation::EstablishActivationClaim {
            result,
            bound,
            committed,
            established_case,
            rejected_case,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let req_i64 = context.alloc_local(ValType::I64);
            context.push_value_as_i64(*committed, out);
            out.push(Instruction::LocalSet(req_i64));
            let sret_ptr = context.alloc_local(context.addr_ty);
            context.record_place_ptr(result.place, out);
            out.push(Instruction::LocalSet(sret_ptr));
            let sret_sz = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            emit_zero_struct(sret_ptr, sret_sz, context.is_memory64, out);
            // If `committed > bound` (in full 64-bit unsigned arithmetic), write Rejected directly without dead zero stores or a second branch.
            out.push(Instruction::LocalGet(req_i64));
            out.push(Instruction::I64Const(*bound as i64));
            out.push(Instruction::I64GtU);
            out.push(Instruction::If(BlockType::Empty));
            {
                emit_write_sum_tag(
                    context.layouts,
                    result.structural_type,
                    *rejected_case,
                    sret_ptr,
                    out,
                );
            }
            out.push(Instruction::Else);
            {
                let req_loc = if context.is_memory64 {
                    req_i64
                } else {
                    let loc = context.alloc_local(ValType::I32);
                    out.push(Instruction::LocalGet(req_i64));
                    crate::wasm::memory64::emit_checked_u64_to_addr(false, context.tmp_i64_b, out);
                    out.push(Instruction::LocalSet(loc));
                    loc
                };
                let ok_loc = context.alloc_local(ValType::I32);
                emit_establish_activation_claim_unchecked(
                    req_loc,
                    context.tmp_addr_a,
                    context.tmp_addr_b,
                    ok_loc,
                    context.is_memory64,
                    out,
                );
                out.push(Instruction::LocalGet(ok_loc));
                out.push(Instruction::If(BlockType::Empty));
                {
                    emit_write_sum_tag(
                        context.layouts,
                        result.structural_type,
                        *established_case,
                        sret_ptr,
                        out,
                    );
                    let claim_off = crate::wasm::lower::ops_ext::sum_case_field_offset(
                        context.layouts,
                        result.structural_type,
                        *established_case,
                        0,
                    )
                    .unwrap_or(context.layouts.pointer_align);
                    emit_store_slice_field(
                        sret_ptr,
                        claim_off,
                        context.tmp_addr_a,
                        context.tmp_addr_b,
                        context.is_memory64,
                        out,
                    );
                }
                out.push(Instruction::Else);
                {
                    emit_write_sum_tag(
                        context.layouts,
                        result.structural_type,
                        *rejected_case,
                        sret_ptr,
                        out,
                    );
                }
                out.push(Instruction::End);
            }
            out.push(Instruction::End);
        }
        AbstractOperation::SplitActivationClaim {
            result,
            source,
            bound_at,
            committed_at,
            covered_case,
            rejected_case,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let split_i64 = context.alloc_local(ValType::I64);
            context.push_value_as_i64(*committed_at, out);
            out.push(Instruction::LocalSet(split_i64));
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, out);
            let src_slot = context.alloc_local(context.addr_ty);
            out.push(Instruction::LocalTee(src_slot));
            emit_addr_load(field_offset, context.is_memory64, out);
            out.push(Instruction::LocalSet(context.tmp_addr_a));
            out.push(Instruction::LocalGet(src_slot));
            emit_addr_load(
                field_offset + context.layouts.pointer_size,
                context.is_memory64,
                out,
            );
            out.push(Instruction::LocalSet(context.tmp_addr_b));
            let sret_ptr = context.alloc_local(context.addr_ty);
            context.record_place_ptr(result.place, out);
            out.push(Instruction::LocalSet(sret_ptr));
            let sret_sz = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            emit_zero_struct(sret_ptr, sret_sz, context.is_memory64, out);

            out.push(Instruction::LocalGet(split_i64));
            out.push(Instruction::I64Const(*bound_at as i64));
            out.push(Instruction::I64LeU);
            out.push(Instruction::LocalGet(split_i64));
            out.push(Instruction::LocalGet(context.tmp_addr_b));
            if !context.is_memory64 {
                out.push(Instruction::I64ExtendI32U);
            }
            out.push(Instruction::I64LeU);
            out.push(Instruction::I32And);
            out.push(Instruction::If(BlockType::Empty));
            {
                let split_loc = if context.is_memory64 {
                    split_i64
                } else {
                    let loc = context.alloc_local(ValType::I32);
                    out.push(Instruction::LocalGet(split_i64));
                    out.push(Instruction::I32WrapI64);
                    out.push(Instruction::LocalSet(loc));
                    loc
                };
                emit_write_sum_tag(
                    context.layouts,
                    result.structural_type,
                    *covered_case,
                    sret_ptr,
                    out,
                );
                let f0 = crate::wasm::lower::ops_ext::sum_case_field_offset(
                    context.layouts,
                    result.structural_type,
                    *covered_case,
                    0,
                )
                .unwrap_or(context.layouts.pointer_align);
                let f1 = crate::wasm::lower::ops_ext::sum_case_field_offset(
                    context.layouts,
                    result.structural_type,
                    *covered_case,
                    1,
                )
                .unwrap_or(f0 + context.layouts.pointer_size * 2);
                emit_store_split_claim_slices(
                    sret_ptr,
                    (f0, f1),
                    crate::wasm::lower::activation::SliceLocals {
                        ptr: context.tmp_addr_a,
                        len: context.tmp_addr_b,
                    },
                    split_loc,
                    context.is_memory64,
                    out,
                );
            }
            out.push(Instruction::Else);
            {
                emit_write_sum_tag(
                    context.layouts,
                    result.structural_type,
                    *rejected_case,
                    sret_ptr,
                    out,
                );
                let f0 = crate::wasm::lower::ops_ext::sum_case_field_offset(
                    context.layouts,
                    result.structural_type,
                    *rejected_case,
                    0,
                )
                .unwrap_or(context.layouts.pointer_align);
                emit_store_slice_field(
                    sret_ptr,
                    f0,
                    context.tmp_addr_a,
                    context.tmp_addr_b,
                    context.is_memory64,
                    out,
                );
            }
            out.push(Instruction::End);
        }
        AbstractOperation::MergeActivationClaim {
            result,
            lower,
            upper,
            covered_case,
            rejected_case,
            ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let lp = context.alloc_local(context.addr_ty);
            let ll = context.alloc_local(context.addr_ty);
            let rp = context.alloc_local(context.addr_ty);
            let rl = context.alloc_local(context.addr_ty);
            let (loff, _, _) = context.resolve_projection_addr(lower.place, &lower.path, out);
            out.push(Instruction::LocalTee(context.tmp_addr_a));
            emit_addr_load(loff, context.is_memory64, out);
            out.push(Instruction::LocalSet(lp));
            out.push(Instruction::LocalGet(context.tmp_addr_a));
            emit_addr_load(
                loff + context.layouts.pointer_size,
                context.is_memory64,
                out,
            );
            out.push(Instruction::LocalSet(ll));
            let (uoff, _, _) = context.resolve_projection_addr(upper.place, &upper.path, out);
            out.push(Instruction::LocalTee(context.tmp_addr_a));
            emit_addr_load(uoff, context.is_memory64, out);
            out.push(Instruction::LocalSet(rp));
            out.push(Instruction::LocalGet(context.tmp_addr_a));
            emit_addr_load(
                uoff + context.layouts.pointer_size,
                context.is_memory64,
                out,
            );
            out.push(Instruction::LocalSet(rl));

            let sret_ptr = context.alloc_local(context.addr_ty);
            context.record_place_ptr(result.place, out);
            out.push(Instruction::LocalSet(sret_ptr));
            let sret_sz = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            emit_zero_struct(sret_ptr, sret_sz, context.is_memory64, out);

            out.push(Instruction::LocalGet(lp));
            out.push(Instruction::LocalGet(ll));
            emit_addr_add(context.is_memory64, out);
            out.push(Instruction::LocalGet(rp));
            out.push(if context.is_memory64 {
                Instruction::I64Eq
            } else {
                Instruction::I32Eq
            });
            out.push(Instruction::If(BlockType::Empty));
            {
                emit_write_sum_tag(
                    context.layouts,
                    result.structural_type,
                    *covered_case,
                    sret_ptr,
                    out,
                );
                let f0 = crate::wasm::lower::ops_ext::sum_case_field_offset(
                    context.layouts,
                    result.structural_type,
                    *covered_case,
                    0,
                )
                .unwrap_or(context.layouts.pointer_align);
                emit_store_merged_claim_slice(sret_ptr, f0, lp, ll, rl, context.is_memory64, out);
            }
            out.push(Instruction::Else);
            {
                emit_write_sum_tag(
                    context.layouts,
                    result.structural_type,
                    *rejected_case,
                    sret_ptr,
                    out,
                );
                let f0 = crate::wasm::lower::ops_ext::sum_case_field_offset(
                    context.layouts,
                    result.structural_type,
                    *rejected_case,
                    0,
                )
                .unwrap_or(context.layouts.pointer_align);
                let f1 = crate::wasm::lower::ops_ext::sum_case_field_offset(
                    context.layouts,
                    result.structural_type,
                    *rejected_case,
                    1,
                )
                .unwrap_or(f0 + context.layouts.pointer_size * 2);
                emit_store_slice_field(sret_ptr, f0, lp, ll, context.is_memory64, out);
                emit_store_slice_field(sret_ptr, f1, rp, rl, context.is_memory64, out);
            }
            out.push(Instruction::End);
        }
        AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::DecomposeStructuralValue { .. } => {}
        AbstractOperation::PortWrite { .. }
        | AbstractOperation::ActivateTaskRegister { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::ReloadSegmentDescriptors { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::RegisterAccess { .. }
        | AbstractOperation::PrivilegeExit { .. } => {
            return Err(vec![Diagnostic::error(
                "hardware privilege / port / register operations are unsupported on Wasm targets",
            )]);
        }
        AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::ByteSequencePredicate { .. }
        | AbstractOperation::ByteSequenceEqual { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { .. } => {
            return Err(vec![Diagnostic::error(format!(
                "abstract operation `{abstract_operation:?}` is unsupported on Wasm targets"
            ))]);
        }
        AbstractOperation::Jump { .. }
        | AbstractOperation::Conditional { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::Return { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::EliminateEmpty { .. } => {
            return Err(vec![Diagnostic::error(
                "unexpected CFG terminator inside Wasm basic-block lowering",
            )]);
        }
    }
    Ok(())
}

/// Scale an address-typed element index on the stack by `stride` bytes,
/// eliding unit strides and using shifts for power-of-two strides.
/// Stores the left `(src_ptr, split_loc)` and right `(src_ptr + split_loc, src_len - split_loc)`
/// split-claim slices directly to `[sret_ptr + f0]` and `[sret_ptr + f1]` on the stack without
/// materializing four intermediate locals.
fn emit_store_split_claim_slices(
    sret_ptr: u32,
    offsets: (u64, u64),
    src: crate::wasm::lower::activation::SliceLocals,
    split_loc: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    let (f0, f1) = offsets;
    let ptr_sz = if is_memory64 { 8 } else { 4 };
    emit_store_slice_field(sret_ptr, f0, src.ptr, split_loc, is_memory64, out);
    out.push(Instruction::LocalGet(sret_ptr));
    out.push(Instruction::LocalGet(src.ptr));
    out.push(Instruction::LocalGet(split_loc));
    emit_addr_add(is_memory64, out);
    emit_addr_store(f1, is_memory64, out);
    out.push(Instruction::LocalGet(sret_ptr));
    out.push(Instruction::LocalGet(src.len));
    out.push(Instruction::LocalGet(split_loc));
    emit_addr_sub(is_memory64, out);
    emit_addr_store(f1 + ptr_sz, is_memory64, out);
}

/// Stores the merged `(lp, ll + rl)` claim slice directly to `[sret_ptr + f0]` on the stack
/// without round-tripping through `tmp_addr_a`/`tmp_addr_b`.
fn emit_store_merged_claim_slice(
    sret_ptr: u32,
    f0: u64,
    lp: u32,
    ll: u32,
    rl: u32,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    let ptr_sz = if is_memory64 { 8 } else { 4 };
    out.push(Instruction::LocalGet(sret_ptr));
    out.push(Instruction::LocalGet(lp));
    emit_addr_store(f0, is_memory64, out);
    out.push(Instruction::LocalGet(sret_ptr));
    out.push(Instruction::LocalGet(ll));
    out.push(Instruction::LocalGet(rl));
    emit_addr_add(is_memory64, out);
    emit_addr_store(f0 + ptr_sz, is_memory64, out);
}

pub(in crate::wasm::lower) fn emit_stride_mul(
    stride: u64,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    if stride <= 1 {
        return;
    }
    if stride.is_power_of_two() {
        let shift = u64::from(stride.trailing_zeros());
        emit_addr_const(shift, is_memory64, out);
        out.push(if is_memory64 {
            Instruction::I64Shl
        } else {
            Instruction::I32Shl
        });
    } else {
        emit_addr_const(stride, is_memory64, out);
        out.push(if is_memory64 {
            Instruction::I64Mul
        } else {
            Instruction::I32Mul
        });
    }
}

/// Divide an unsigned address-typed byte length on the stack by `stride`,
/// eliding unit strides and using unsigned right shifts for power-of-two strides.
fn emit_stride_div_u(stride: u64, is_memory64: bool, out: &mut Vec<Instruction>) {
    if stride <= 1 {
        return;
    }
    if stride.is_power_of_two() {
        let shift = u64::from(stride.trailing_zeros());
        emit_addr_const(shift, is_memory64, out);
        out.push(if is_memory64 {
            Instruction::I64ShrU
        } else {
            Instruction::I32ShrU
        });
    } else {
        emit_addr_const(stride, is_memory64, out);
        out.push(if is_memory64 {
            Instruction::I64DivU
        } else {
            Instruction::I32DivU
        });
    }
}

/// Emit `((x & 0x00FF_00FF) rotr 8) | ((x & 0xFF00_FF00) rotl 8)` (11 Wasm ops vs 19).
fn emit_bswap32(scratch_local: u32, out: &mut Vec<Instruction>) {
    out.extend([
        Instruction::LocalTee(scratch_local),
        Instruction::I32Const(0x00FF_00FFu32 as i32),
        Instruction::I32And,
        Instruction::I32Const(8),
        Instruction::I32Rotr,
        Instruction::LocalGet(scratch_local),
        Instruction::I32Const(0xFF00_FF00u32 as i32),
        Instruction::I32And,
        Instruction::I32Const(8),
        Instruction::I32Rotl,
        Instruction::I32Or,
    ]);
}

/// Emit 3-step logarithmic 64-bit byte swap using `i64.rotr 32` (24 Wasm ops vs 45).
fn emit_bswap64(scratch_local: u32, out: &mut Vec<Instruction>) {
    out.extend([
        Instruction::LocalTee(scratch_local),
        Instruction::I64Const(0x00FF_00FF_00FF_00FFu64 as i64),
        Instruction::I64And,
        Instruction::I64Const(8),
        Instruction::I64Shl,
        Instruction::LocalGet(scratch_local),
        Instruction::I64Const(8),
        Instruction::I64ShrU,
        Instruction::I64Const(0x00FF_00FF_00FF_00FFu64 as i64),
        Instruction::I64And,
        Instruction::I64Or,
        Instruction::LocalTee(scratch_local),
        Instruction::I64Const(0x0000_FFFF_0000_FFFFu64 as i64),
        Instruction::I64And,
        Instruction::I64Const(16),
        Instruction::I64Shl,
        Instruction::LocalGet(scratch_local),
        Instruction::I64Const(16),
        Instruction::I64ShrU,
        Instruction::I64Const(0x0000_FFFF_0000_FFFFu64 as i64),
        Instruction::I64And,
        Instruction::I64Or,
        Instruction::I64Const(32),
        Instruction::I64Rotr,
    ]);
}

#[cfg(test)]
mod tests {
    use super::{
        emit_bswap32, emit_bswap64, emit_store_merged_claim_slice, emit_store_split_claim_slices,
        emit_stride_div_u, emit_stride_mul,
    };
    use crate::wasm::codec::{
        DefinedFunction, Export, ExportKind, FuncType, Instruction, MemArg, ValType, WasmModule,
    };
    use crate::wasm::validate::{ValidationContract, validate_wasm_binary};

    fn eval_i32_ops(input: u32, ops: &[Instruction]) -> u32 {
        let mut stack: Vec<u32> = vec![input];
        let mut locals = [0u32; 4];
        for op in ops {
            match op {
                Instruction::LocalTee(idx) => {
                    let v = *stack.last().expect("stack underflow");
                    locals[*idx as usize] = v;
                }
                Instruction::LocalGet(idx) => stack.push(locals[*idx as usize]),
                Instruction::I32Const(v) => stack.push(*v as u32),
                Instruction::I32And => {
                    let b = stack.pop().unwrap();
                    let a = stack.pop().unwrap();
                    stack.push(a & b);
                }
                Instruction::I32Or => {
                    let b = stack.pop().unwrap();
                    let a = stack.pop().unwrap();
                    stack.push(a | b);
                }
                Instruction::I32Rotl => {
                    let b = stack.pop().unwrap();
                    let a = stack.pop().unwrap();
                    stack.push(a.rotate_left(b & 31));
                }
                Instruction::I32Rotr => {
                    let b = stack.pop().unwrap();
                    let a = stack.pop().unwrap();
                    stack.push(a.rotate_right(b & 31));
                }
                other @ Instruction::Unreachable
                | other @ Instruction::Nop
                | other @ Instruction::Block(_)
                | other @ Instruction::Loop(_)
                | other @ Instruction::If(_)
                | other @ Instruction::Else
                | other @ Instruction::End
                | other @ Instruction::Br(_)
                | other @ Instruction::BrIf(_)
                | other @ Instruction::BrTable { .. }
                | other @ Instruction::Return
                | other @ Instruction::Call(_)
                | other @ Instruction::CallIndirect { .. }
                | other @ Instruction::ReturnCall(_)
                | other @ Instruction::ReturnCallIndirect { .. }
                | other @ Instruction::Drop
                | other @ Instruction::Select
                | other @ Instruction::TypedSelect(_)
                | other @ Instruction::LocalSet(_)
                | other @ Instruction::GlobalGet(_)
                | other @ Instruction::GlobalSet(_)
                | other @ Instruction::I32Load(_)
                | other @ Instruction::I64Load(_)
                | other @ Instruction::F32Load(_)
                | other @ Instruction::F64Load(_)
                | other @ Instruction::I32Load8S(_)
                | other @ Instruction::I32Load8U(_)
                | other @ Instruction::I32Load16S(_)
                | other @ Instruction::I32Load16U(_)
                | other @ Instruction::I64Load8S(_)
                | other @ Instruction::I64Load8U(_)
                | other @ Instruction::I64Load16S(_)
                | other @ Instruction::I64Load16U(_)
                | other @ Instruction::I64Load32S(_)
                | other @ Instruction::I64Load32U(_)
                | other @ Instruction::I32Store(_)
                | other @ Instruction::I64Store(_)
                | other @ Instruction::F32Store(_)
                | other @ Instruction::F64Store(_)
                | other @ Instruction::I32Store8(_)
                | other @ Instruction::I32Store16(_)
                | other @ Instruction::I64Store8(_)
                | other @ Instruction::I64Store16(_)
                | other @ Instruction::I64Store32(_)
                | other @ Instruction::MemorySize(_)
                | other @ Instruction::MemoryGrow(_)
                | other @ Instruction::I64Const(_)
                | other @ Instruction::F32Const(_)
                | other @ Instruction::F64Const(_)
                | other @ Instruction::I32Eqz
                | other @ Instruction::I32Eq
                | other @ Instruction::I32Ne
                | other @ Instruction::I32LtS
                | other @ Instruction::I32LtU
                | other @ Instruction::I32GtS
                | other @ Instruction::I32GtU
                | other @ Instruction::I32LeS
                | other @ Instruction::I32LeU
                | other @ Instruction::I32GeS
                | other @ Instruction::I32GeU
                | other @ Instruction::I64Eqz
                | other @ Instruction::I64Eq
                | other @ Instruction::I64Ne
                | other @ Instruction::I64LtS
                | other @ Instruction::I64LtU
                | other @ Instruction::I64GtS
                | other @ Instruction::I64GtU
                | other @ Instruction::I64LeS
                | other @ Instruction::I64LeU
                | other @ Instruction::I64GeS
                | other @ Instruction::I64GeU
                | other @ Instruction::F32Eq
                | other @ Instruction::F32Ne
                | other @ Instruction::F32Lt
                | other @ Instruction::F32Gt
                | other @ Instruction::F32Le
                | other @ Instruction::F32Ge
                | other @ Instruction::F64Eq
                | other @ Instruction::F64Ne
                | other @ Instruction::F64Lt
                | other @ Instruction::F64Gt
                | other @ Instruction::F64Le
                | other @ Instruction::F64Ge
                | other @ Instruction::I32Clz
                | other @ Instruction::I32Ctz
                | other @ Instruction::I32Popcnt
                | other @ Instruction::I32Add
                | other @ Instruction::I32Sub
                | other @ Instruction::I32Mul
                | other @ Instruction::I32DivS
                | other @ Instruction::I32DivU
                | other @ Instruction::I32RemS
                | other @ Instruction::I32RemU
                | other @ Instruction::I32Xor
                | other @ Instruction::I32Shl
                | other @ Instruction::I32ShrS
                | other @ Instruction::I32ShrU
                | other @ Instruction::I64Clz
                | other @ Instruction::I64Ctz
                | other @ Instruction::I64Popcnt
                | other @ Instruction::I64Add
                | other @ Instruction::I64Sub
                | other @ Instruction::I64Mul
                | other @ Instruction::I64DivS
                | other @ Instruction::I64DivU
                | other @ Instruction::I64RemS
                | other @ Instruction::I64RemU
                | other @ Instruction::I64And
                | other @ Instruction::I64Or
                | other @ Instruction::I64Xor
                | other @ Instruction::I64Shl
                | other @ Instruction::I64ShrS
                | other @ Instruction::I64ShrU
                | other @ Instruction::I64Rotl
                | other @ Instruction::I64Rotr
                | other @ Instruction::F32Abs
                | other @ Instruction::F32Neg
                | other @ Instruction::F32Ceil
                | other @ Instruction::F32Floor
                | other @ Instruction::F32Trunc
                | other @ Instruction::F32Nearest
                | other @ Instruction::F32Sqrt
                | other @ Instruction::F32Add
                | other @ Instruction::F32Sub
                | other @ Instruction::F32Mul
                | other @ Instruction::F32Div
                | other @ Instruction::F32Min
                | other @ Instruction::F32Max
                | other @ Instruction::F32Copysign
                | other @ Instruction::F64Abs
                | other @ Instruction::F64Neg
                | other @ Instruction::F64Ceil
                | other @ Instruction::F64Floor
                | other @ Instruction::F64Trunc
                | other @ Instruction::F64Nearest
                | other @ Instruction::F64Sqrt
                | other @ Instruction::F64Add
                | other @ Instruction::F64Sub
                | other @ Instruction::F64Mul
                | other @ Instruction::F64Div
                | other @ Instruction::F64Min
                | other @ Instruction::F64Max
                | other @ Instruction::F64Copysign
                | other @ Instruction::I32WrapI64
                | other @ Instruction::I32TruncF32S
                | other @ Instruction::I32TruncF32U
                | other @ Instruction::I32TruncF64S
                | other @ Instruction::I32TruncF64U
                | other @ Instruction::I64ExtendI32S
                | other @ Instruction::I64ExtendI32U
                | other @ Instruction::I64TruncF32S
                | other @ Instruction::I64TruncF32U
                | other @ Instruction::I64TruncF64S
                | other @ Instruction::I64TruncF64U
                | other @ Instruction::F32ConvertI32S
                | other @ Instruction::F32ConvertI32U
                | other @ Instruction::F32ConvertI64S
                | other @ Instruction::F32ConvertI64U
                | other @ Instruction::F32DemoteF64
                | other @ Instruction::F64ConvertI32S
                | other @ Instruction::F64ConvertI32U
                | other @ Instruction::F64ConvertI64S
                | other @ Instruction::F64ConvertI64U
                | other @ Instruction::F64PromoteF32
                | other @ Instruction::I32ReinterpretF32
                | other @ Instruction::I64ReinterpretF64
                | other @ Instruction::F32ReinterpretI32
                | other @ Instruction::F64ReinterpretI64
                | other @ Instruction::I32Extend8S
                | other @ Instruction::I32Extend16S
                | other @ Instruction::I64Extend8S
                | other @ Instruction::I64Extend16S
                | other @ Instruction::I64Extend32S
                | other @ Instruction::I32TruncSatF32S
                | other @ Instruction::I32TruncSatF32U
                | other @ Instruction::I32TruncSatF64S
                | other @ Instruction::I32TruncSatF64U
                | other @ Instruction::I64TruncSatF32S
                | other @ Instruction::I64TruncSatF32U
                | other @ Instruction::I64TruncSatF64S
                | other @ Instruction::I64TruncSatF64U
                | other @ Instruction::MemoryInit { .. }
                | other @ Instruction::DataDrop(_)
                | other @ Instruction::MemoryCopy { .. }
                | other @ Instruction::MemoryFill(_)
                | other @ Instruction::Prefixed { .. } => {
                    panic!("unexpected i32 op in bswap32: {other:?}")
                }
            }
        }
        assert_eq!(stack.len(), 1);
        stack[0]
    }

    fn eval_i64_ops(input: u64, ops: &[Instruction]) -> u64 {
        let mut stack: Vec<u64> = vec![input];
        let mut locals = [0u64; 4];
        for op in ops {
            match op {
                Instruction::LocalTee(idx) => {
                    let v = *stack.last().expect("stack underflow");
                    locals[*idx as usize] = v;
                }
                Instruction::LocalGet(idx) => stack.push(locals[*idx as usize]),
                Instruction::I64Const(v) => stack.push(*v as u64),
                Instruction::I64And => {
                    let b = stack.pop().unwrap();
                    let a = stack.pop().unwrap();
                    stack.push(a & b);
                }
                Instruction::I64Or => {
                    let b = stack.pop().unwrap();
                    let a = stack.pop().unwrap();
                    stack.push(a | b);
                }
                Instruction::I64Shl => {
                    let b = stack.pop().unwrap();
                    let a = stack.pop().unwrap();
                    stack.push(a.wrapping_shl((b & 63) as u32));
                }
                Instruction::I64ShrU => {
                    let b = stack.pop().unwrap();
                    let a = stack.pop().unwrap();
                    stack.push(a.wrapping_shr((b & 63) as u32));
                }
                Instruction::I64Rotr => {
                    let b = stack.pop().unwrap();
                    let a = stack.pop().unwrap();
                    stack.push(a.rotate_right((b & 63) as u32));
                }
                other @ Instruction::Unreachable
                | other @ Instruction::Nop
                | other @ Instruction::Block(_)
                | other @ Instruction::Loop(_)
                | other @ Instruction::If(_)
                | other @ Instruction::Else
                | other @ Instruction::End
                | other @ Instruction::Br(_)
                | other @ Instruction::BrIf(_)
                | other @ Instruction::BrTable { .. }
                | other @ Instruction::Return
                | other @ Instruction::Call(_)
                | other @ Instruction::CallIndirect { .. }
                | other @ Instruction::ReturnCall(_)
                | other @ Instruction::ReturnCallIndirect { .. }
                | other @ Instruction::Drop
                | other @ Instruction::Select
                | other @ Instruction::TypedSelect(_)
                | other @ Instruction::LocalSet(_)
                | other @ Instruction::GlobalGet(_)
                | other @ Instruction::GlobalSet(_)
                | other @ Instruction::I32Load(_)
                | other @ Instruction::I64Load(_)
                | other @ Instruction::F32Load(_)
                | other @ Instruction::F64Load(_)
                | other @ Instruction::I32Load8S(_)
                | other @ Instruction::I32Load8U(_)
                | other @ Instruction::I32Load16S(_)
                | other @ Instruction::I32Load16U(_)
                | other @ Instruction::I64Load8S(_)
                | other @ Instruction::I64Load8U(_)
                | other @ Instruction::I64Load16S(_)
                | other @ Instruction::I64Load16U(_)
                | other @ Instruction::I64Load32S(_)
                | other @ Instruction::I64Load32U(_)
                | other @ Instruction::I32Store(_)
                | other @ Instruction::I64Store(_)
                | other @ Instruction::F32Store(_)
                | other @ Instruction::F64Store(_)
                | other @ Instruction::I32Store8(_)
                | other @ Instruction::I32Store16(_)
                | other @ Instruction::I64Store8(_)
                | other @ Instruction::I64Store16(_)
                | other @ Instruction::I64Store32(_)
                | other @ Instruction::MemorySize(_)
                | other @ Instruction::MemoryGrow(_)
                | other @ Instruction::I32Const(_)
                | other @ Instruction::F32Const(_)
                | other @ Instruction::F64Const(_)
                | other @ Instruction::I32Eqz
                | other @ Instruction::I32Eq
                | other @ Instruction::I32Ne
                | other @ Instruction::I32LtS
                | other @ Instruction::I32LtU
                | other @ Instruction::I32GtS
                | other @ Instruction::I32GtU
                | other @ Instruction::I32LeS
                | other @ Instruction::I32LeU
                | other @ Instruction::I32GeS
                | other @ Instruction::I32GeU
                | other @ Instruction::I64Eqz
                | other @ Instruction::I64Eq
                | other @ Instruction::I64Ne
                | other @ Instruction::I64LtS
                | other @ Instruction::I64LtU
                | other @ Instruction::I64GtS
                | other @ Instruction::I64GtU
                | other @ Instruction::I64LeS
                | other @ Instruction::I64LeU
                | other @ Instruction::I64GeS
                | other @ Instruction::I64GeU
                | other @ Instruction::F32Eq
                | other @ Instruction::F32Ne
                | other @ Instruction::F32Lt
                | other @ Instruction::F32Gt
                | other @ Instruction::F32Le
                | other @ Instruction::F32Ge
                | other @ Instruction::F64Eq
                | other @ Instruction::F64Ne
                | other @ Instruction::F64Lt
                | other @ Instruction::F64Gt
                | other @ Instruction::F64Le
                | other @ Instruction::F64Ge
                | other @ Instruction::I32Clz
                | other @ Instruction::I32Ctz
                | other @ Instruction::I32Popcnt
                | other @ Instruction::I32Add
                | other @ Instruction::I32Sub
                | other @ Instruction::I32Mul
                | other @ Instruction::I32DivS
                | other @ Instruction::I32DivU
                | other @ Instruction::I32RemS
                | other @ Instruction::I32RemU
                | other @ Instruction::I32And
                | other @ Instruction::I32Or
                | other @ Instruction::I32Xor
                | other @ Instruction::I32Shl
                | other @ Instruction::I32ShrS
                | other @ Instruction::I32ShrU
                | other @ Instruction::I32Rotl
                | other @ Instruction::I32Rotr
                | other @ Instruction::I64Clz
                | other @ Instruction::I64Ctz
                | other @ Instruction::I64Popcnt
                | other @ Instruction::I64Add
                | other @ Instruction::I64Sub
                | other @ Instruction::I64Mul
                | other @ Instruction::I64DivS
                | other @ Instruction::I64DivU
                | other @ Instruction::I64RemS
                | other @ Instruction::I64RemU
                | other @ Instruction::I64Xor
                | other @ Instruction::I64ShrS
                | other @ Instruction::I64Rotl
                | other @ Instruction::F32Abs
                | other @ Instruction::F32Neg
                | other @ Instruction::F32Ceil
                | other @ Instruction::F32Floor
                | other @ Instruction::F32Trunc
                | other @ Instruction::F32Nearest
                | other @ Instruction::F32Sqrt
                | other @ Instruction::F32Add
                | other @ Instruction::F32Sub
                | other @ Instruction::F32Mul
                | other @ Instruction::F32Div
                | other @ Instruction::F32Min
                | other @ Instruction::F32Max
                | other @ Instruction::F32Copysign
                | other @ Instruction::F64Abs
                | other @ Instruction::F64Neg
                | other @ Instruction::F64Ceil
                | other @ Instruction::F64Floor
                | other @ Instruction::F64Trunc
                | other @ Instruction::F64Nearest
                | other @ Instruction::F64Sqrt
                | other @ Instruction::F64Add
                | other @ Instruction::F64Sub
                | other @ Instruction::F64Mul
                | other @ Instruction::F64Div
                | other @ Instruction::F64Min
                | other @ Instruction::F64Max
                | other @ Instruction::F64Copysign
                | other @ Instruction::I32WrapI64
                | other @ Instruction::I32TruncF32S
                | other @ Instruction::I32TruncF32U
                | other @ Instruction::I32TruncF64S
                | other @ Instruction::I32TruncF64U
                | other @ Instruction::I64ExtendI32S
                | other @ Instruction::I64ExtendI32U
                | other @ Instruction::I64TruncF32S
                | other @ Instruction::I64TruncF32U
                | other @ Instruction::I64TruncF64S
                | other @ Instruction::I64TruncF64U
                | other @ Instruction::F32ConvertI32S
                | other @ Instruction::F32ConvertI32U
                | other @ Instruction::F32ConvertI64S
                | other @ Instruction::F32ConvertI64U
                | other @ Instruction::F32DemoteF64
                | other @ Instruction::F64ConvertI32S
                | other @ Instruction::F64ConvertI32U
                | other @ Instruction::F64ConvertI64S
                | other @ Instruction::F64ConvertI64U
                | other @ Instruction::F64PromoteF32
                | other @ Instruction::I32ReinterpretF32
                | other @ Instruction::I64ReinterpretF64
                | other @ Instruction::F32ReinterpretI32
                | other @ Instruction::F64ReinterpretI64
                | other @ Instruction::I32Extend8S
                | other @ Instruction::I32Extend16S
                | other @ Instruction::I64Extend8S
                | other @ Instruction::I64Extend16S
                | other @ Instruction::I64Extend32S
                | other @ Instruction::I32TruncSatF32S
                | other @ Instruction::I32TruncSatF32U
                | other @ Instruction::I32TruncSatF64S
                | other @ Instruction::I32TruncSatF64U
                | other @ Instruction::I64TruncSatF32S
                | other @ Instruction::I64TruncSatF32U
                | other @ Instruction::I64TruncSatF64S
                | other @ Instruction::I64TruncSatF64U
                | other @ Instruction::MemoryInit { .. }
                | other @ Instruction::DataDrop(_)
                | other @ Instruction::MemoryCopy { .. }
                | other @ Instruction::MemoryFill(_)
                | other @ Instruction::Prefixed { .. } => {
                    panic!("unexpected i64 op in bswap64: {other:?}")
                }
            }
        }
        assert_eq!(stack.len(), 1);
        stack[0]
    }

    #[test]
    fn compact_wasm_bswap32_and_bswap64_validate_and_match_swap_bytes() {
        let mut ops32 = Vec::new();
        emit_bswap32(1, &mut ops32);
        assert_eq!(ops32.len(), 11);
        assert!(ops32.contains(&Instruction::I32Rotr));
        assert!(ops32.contains(&Instruction::I32Rotl));
        for x in [
            0u32,
            1,
            0x0000_00FF,
            0xFF00_0000,
            0x1234_5678,
            0xDEAD_BEEF,
            0x8000_0001,
            u32::MAX,
        ] {
            assert_eq!(eval_i32_ops(x, &ops32), x.swap_bytes(), "bswap32({x:#x})");
        }

        let mut ops64 = Vec::new();
        emit_bswap64(1, &mut ops64);
        assert_eq!(ops64.len(), 24);
        assert!(ops64.contains(&Instruction::I64Rotr));
        for x in [
            0u64,
            1,
            0x0000_0000_0000_00FF,
            0xFF00_0000_0000_0000,
            0x0123_4567_89AB_CDEF,
            0xFEDC_BA98_7654_3210,
            0x8000_0000_0000_0001,
            u64::MAX,
        ] {
            assert_eq!(eval_i64_ops(x, &ops64), x.swap_bytes(), "bswap64({x:#x})");
        }

        let mut body32 = vec![Instruction::LocalGet(0)];
        body32.extend(ops32);
        let mut body64 = vec![Instruction::LocalGet(0)];
        body64.extend(ops64);

        let module = WasmModule {
            types: vec![
                FuncType {
                    params: vec![ValType::I32],
                    results: vec![ValType::I32],
                },
                FuncType {
                    params: vec![ValType::I64],
                    results: vec![ValType::I64],
                },
            ],
            functions: vec![
                DefinedFunction {
                    type_idx: 0,
                    name: Some("bswap32".into()),
                    locals: vec![ValType::I32],
                    body: body32,
                },
                DefinedFunction {
                    type_idx: 1,
                    name: Some("bswap64".into()),
                    locals: vec![ValType::I64],
                    body: body64,
                },
            ],
            exports: vec![
                Export {
                    name: "bswap32".into(),
                    kind: ExportKind::Func,
                    index: 0,
                },
                Export {
                    name: "bswap64".into(),
                    kind: ExportKind::Func,
                    index: 1,
                },
            ],
            ..Default::default()
        };
        let bytes = module.encode();
        validate_wasm_binary(
            &bytes,
            &ValidationContract {
                expect_memory64: false,
                expected_imports: Vec::new(),
            },
        )
        .expect("compact bswap32/bswap64 Wasm module validates cleanly");
    }

    #[test]
    fn stride_mul_and_div_elide_unit_and_shift_powers_of_two() {
        let mut ops = Vec::new();
        emit_stride_mul(1, false, &mut ops);
        emit_stride_div_u(1, true, &mut ops);
        assert!(ops.is_empty());

        emit_stride_mul(8, false, &mut ops);
        assert_eq!(ops, vec![Instruction::I32Const(3), Instruction::I32Shl]);

        ops.clear();
        emit_stride_div_u(16, true, &mut ops);
        assert_eq!(ops, vec![Instruction::I64Const(4), Instruction::I64ShrU]);

        ops.clear();
        emit_stride_mul(12, false, &mut ops);
        assert_eq!(ops, vec![Instruction::I32Const(12), Instruction::I32Mul]);

        ops.clear();
        emit_stride_div_u(12, true, &mut ops);
        assert_eq!(ops, vec![Instruction::I64Const(12), Instruction::I64DivU]);
    }

    #[test]
    fn direct_split_and_merge_claim_stores_avoid_temp_locals() {
        let mut split_ops = Vec::new();
        emit_store_split_claim_slices(
            0,
            (8, 24),
            crate::wasm::lower::activation::SliceLocals { ptr: 1, len: 2 },
            3,
            true,
            &mut split_ops,
        );
        assert_eq!(split_ops.len(), 16);
        assert!(
            !split_ops
                .iter()
                .any(|i| matches!(i, Instruction::LocalSet(_)))
        );
        assert!(matches!(
            split_ops[10],
            Instruction::I64Store(MemArg { offset: 24, .. })
        ));
        assert!(matches!(
            split_ops[15],
            Instruction::I64Store(MemArg { offset: 32, .. })
        ));

        let mut merge_ops = Vec::new();
        emit_store_merged_claim_slice(0, 4, 1, 2, 3, false, &mut merge_ops);
        assert_eq!(merge_ops.len(), 8);
        assert!(
            !merge_ops
                .iter()
                .any(|i| matches!(i, Instruction::LocalSet(_)))
        );
        assert!(matches!(
            merge_ops[2],
            Instruction::I32Store(MemArg { offset: 4, .. })
        ));
        assert!(matches!(merge_ops[6], Instruction::I32Add));
        assert!(matches!(
            merge_ops[7],
            Instruction::I32Store(MemArg { offset: 8, .. })
        ));
    }
}
