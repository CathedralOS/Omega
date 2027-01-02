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

use crate::wasm::codec::{BlockType, FuncType, Instruction, ValType};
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
    output_instructions: &mut Vec<Instruction>,
) -> IntegerLocal {
    let vt = scalar_to_val_type(ScalarType::Integer(ty), context.is_memory64);
    IntegerLocal {
        ty,
        index: context.ensure_value_as_type(value, vt, output_instructions),
    }
}

fn emit_byte_access_address(
    context: &mut FnLowerCtx<'_>,
    view: &terminal_psi::StructuralArgument,
    index: semantic_vocabulary::ValueId,
    length: semantic_vocabulary::ValueId,
    scalar: ScalarType,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let bits = if let ScalarType::Integer(integer) = scalar
        && integer.sign() == IntegerSign::Unsigned
        && let Some(bits @ (8 | 32 | 64)) = integer.bits()
    {
        bits
    } else {
        return Err(vec![Diagnostic::error(
            "Wasm byte sequence access requires a u8, u32 or u64 scalar",
        )]);
    };

    // Check the whole view before narrowing the byte index to an address.
    // Comparing the remaining extent avoids overflowing index + width.
    context.push_value_as_i64(index, output_instructions);
    context.push_value_as_i64(length, output_instructions);
    output_instructions.push(Instruction::I64GeU);
    if bits > 8 {
        context.push_value_as_i64(length, output_instructions);
        context.push_value_as_i64(index, output_instructions);
        output_instructions.push(Instruction::I64Sub);
        output_instructions.push(Instruction::I64Const(i64::from(bits / 8)));
        output_instructions.push(Instruction::I64LtU);
        output_instructions.push(Instruction::I32Or);
    }
    emit_trap_if_true(output_instructions);

    let (field_offset, _, _) =
        context.resolve_projection_addr(view.place, &view.path, output_instructions);
    emit_addr_load(field_offset, context.is_memory64, output_instructions);
    context.push_value_as_addr(index, output_instructions);
    emit_addr_add(context.is_memory64, output_instructions);
    Ok(())
}

fn emit_static_place_lowering(
    place: semantic_vocabulary::PlaceId,
    lowering: crate::wasm::lower::const_data::StaticPlaceLowering,
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) {
    match lowering {
        crate::wasm::lower::const_data::StaticPlaceLowering::Elided => {}
        crate::wasm::lower::const_data::StaticPlaceLowering::ZeroFill { byte_length } => {
            context.record_place_ptr(place, output_instructions);
            emit_memory_zero_const_len(byte_length, context.is_memory64, output_instructions);
        }
        crate::wasm::lower::const_data::StaticPlaceLowering::CopyFromStatic {
            static_address,
            byte_length,
        } => {
            context.record_place_ptr(place, output_instructions);
            emit_addr_const(static_address, context.is_memory64, output_instructions);
            emit_memory_copy_const_len(byte_length, context.is_memory64, output_instructions);
        }
    }
}

pub(in crate::wasm::lower) fn lower_operation(
    abstract_operation: &AbstractOperation,
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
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
                output_instructions.push(Instruction::I32Const(raw as i32));
            } else {
                output_instructions.push(Instruction::I64Const(raw as i64));
            }
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::WideIntegerConstant { scalar_type, .. } => {
            return Err(vec![Diagnostic::error(format!(
                "wide integer constant ({scalar_type:?}) >128-bit is not supported on Wasm target"
            ))]);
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
            context.push_arg_as_type(*operand, vt, output_instructions);
            match (bits, *operation) {
                (32, ScalarBitOperation::TrailingZeros) => {
                    output_instructions.push(Instruction::I32Ctz)
                }
                (32, ScalarBitOperation::LeadingZeros) => {
                    output_instructions.push(Instruction::I32Clz)
                }
                (32, ScalarBitOperation::CountOnes) => {
                    output_instructions.push(Instruction::I32Popcnt)
                }
                (32, ScalarBitOperation::SwapBytes) => {
                    emit_bswap32(context.tmp_i32_a, output_instructions);
                }
                (64, ScalarBitOperation::TrailingZeros) => {
                    output_instructions.push(Instruction::I64Ctz)
                }
                (64, ScalarBitOperation::LeadingZeros) => {
                    output_instructions.push(Instruction::I64Clz)
                }
                (64, ScalarBitOperation::CountOnes) => {
                    output_instructions.push(Instruction::I64Popcnt)
                }
                (64, ScalarBitOperation::SwapBytes) => {
                    emit_bswap64(context.tmp_i64_a, output_instructions);
                }
                _ => {
                    return Err(vec![Diagnostic::error(format!(
                        "unsupported IntegerBitOp bit width {bits} on Wasm target"
                    ))]);
                }
            }
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::BooleanConstant {
            result,
            result_type,
            value,
            ..
        } => {
            let destination = context.bind_value(*result, ValType::I32);
            context.value_scalars.insert(*result, *result_type);
            output_instructions.push(Instruction::I32Const(i32::from(*value)));
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IeeeFloatConstant { result, value, .. } => {
            let sc = ScalarType::IeeeFloat(value.format());
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);
            match *value {
                IeeeFloatValue::Binary32(bits) => {
                    output_instructions.push(Instruction::F32Const(bits))
                }
                IeeeFloatValue::Binary64(bits) => {
                    output_instructions.push(Instruction::F64Const(bits))
                }
            }
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::EstablishByteSequenceLiteral { place, bytes, .. } => {
            let static_pointer = context.arena.intern_static(bytes, 1);
            let len = bytes.len() as u64;
            context.record_place_ptr(place.id, output_instructions);
            output_instructions.push(Instruction::LocalTee(context.tmp_addr_a));
            emit_addr_const(static_pointer, context.is_memory64, output_instructions);
            emit_addr_store(0, context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
            emit_addr_const(len, context.is_memory64, output_instructions);
            emit_addr_store(
                context.layouts.pointer_size,
                context.is_memory64,
                output_instructions,
            );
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
                let lhs = context.ensure_value_as_type(left, vt, output_instructions);
                let right_operand = context.ensure_value_as_type(right, vt, output_instructions);
                emit_trapping_arithmetic(
                    operator,
                    *scalar_type,
                    context.is_memory64,
                    lhs,
                    right_operand,
                    output_instructions,
                )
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
                    let value = integer_local(context, value, *scalar_type, output_instructions);
                    let count = integer_local(context, count, *operand_type, output_instructions);
                    emit_integer_shift(
                        value,
                        count,
                        direction,
                        false,
                        context.is_memory64,
                        output_instructions,
                    )?;
                }
                Trap::Convert { operand } => {
                    let value = integer_local(context, operand, *operand_type, output_instructions);
                    emit_checked_int_conversion(
                        value,
                        *scalar_type,
                        context.is_memory64,
                        output_instructions,
                    )?;
                }
            }
            output_instructions.push(Instruction::LocalSet(destination));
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
            let left_local = context.ensure_value_as_type(*left, vt, output_instructions);
            let right_local = context.ensure_value_as_type(*right, vt, output_instructions);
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
            .emit(policy, output_instructions);
            if policy == IntegerOverflowPolicy::Wrapping {
                emit_integer_carrier(*scalar_type, context.is_memory64, output_instructions);
            }
            output_instructions.push(Instruction::LocalSet(destination));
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
            output_instructions.push(Instruction::LocalGet(source_local));
            if vt == ValType::I32 {
                output_instructions.push(Instruction::I32Const(-1));
                output_instructions.push(Instruction::I32Xor);
            } else {
                output_instructions.push(Instruction::I64Const(-1));
                output_instructions.push(Instruction::I64Xor);
            }
            emit_integer_carrier(*scalar_type, context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalSet(destination));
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
            let left_local = context.ensure_value_as_type(*left, vt, output_instructions);
            let right_local = context.ensure_value_as_type(*right, vt, output_instructions);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);
            output_instructions.push(Instruction::LocalGet(left_local));
            output_instructions.push(Instruction::LocalGet(right_local));
            let instruction = match (abstract_operation, vt) {
                (AbstractOperation::IntegerBitwiseAnd { .. }, ValType::I32) => Instruction::I32And,
                (AbstractOperation::IntegerBitwiseAnd { .. }, _) => Instruction::I64And,
                (AbstractOperation::IntegerBitwiseOr { .. }, ValType::I32) => Instruction::I32Or,
                (AbstractOperation::IntegerBitwiseOr { .. }, _) => Instruction::I64Or,
                (AbstractOperation::IntegerBitwiseXor { .. }, ValType::I32) => Instruction::I32Xor,
                _ => Instruction::I64Xor,
            };
            output_instructions.push(instruction);
            output_instructions.push(Instruction::LocalSet(destination));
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
            let value = integer_local(context, *value, *value_type, output_instructions);
            let count = integer_local(context, *count, *count_type, output_instructions);
            let destination = context.bind_value(*result, vt);
            context.value_scalars.insert(*result, sc);
            match *policy {
                IntegerShiftPolicy::Exact { .. } => {
                    emit_exact_integer_shift(
                        value,
                        count,
                        *direction,
                        context.is_memory64,
                        output_instructions,
                    )?;
                }
                IntegerShiftPolicy::Wrapping => {
                    emit_integer_shift(
                        value,
                        count,
                        *direction,
                        true,
                        context.is_memory64,
                        output_instructions,
                    )?;
                }
            }
            output_instructions.push(Instruction::LocalSet(destination));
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
            let source_local = context.ensure_value_as_type(*operand, src_vt, output_instructions);
            let destination = context.bind_value(*result, dst_vt);
            context.value_scalars.insert(*result, dst_sc);
            output_instructions.push(Instruction::LocalGet(source_local));
            if src_vt == ValType::I32 && dst_vt == ValType::I64 {
                output_instructions.push(if source_type.sign() == IntegerSign::Signed {
                    Instruction::I64ExtendI32S
                } else {
                    Instruction::I64ExtendI32U
                });
            }
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::IntegerExactCast {
            result,
            source_type,
            target_type,
            operand,
            ..
        } => {
            let source = integer_local(context, *operand, *source_type, output_instructions);
            let dst_sc = ScalarType::Integer(*target_type);
            let destination =
                context.bind_value(*result, scalar_to_val_type(dst_sc, context.is_memory64));
            context.value_scalars.insert(*result, dst_sc);
            emit_exact_int_conversion(
                source,
                *target_type,
                context.is_memory64,
                output_instructions,
            )?;
            output_instructions.push(Instruction::LocalSet(destination));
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
            let (Some(&ScalarType::Integer(lhs)), Some(&ScalarType::Integer(right_operand))) = (
                context.value_scalars.get(left),
                context.value_scalars.get(right),
            ) else {
                return Err(vec![Diagnostic::error(
                    "Wasm integer comparison requires both operand types",
                )]);
            };
            let left_signed = lhs.sign() == IntegerSign::Signed;
            let right_signed = right_operand.sign() == IntegerSign::Signed;
            let signed = left_signed && right_signed;
            let op_vt = if [lhs, right_operand]
                .into_iter()
                .any(|ty| integer_bit_width(ty, context.is_memory64) > 32)
            {
                ValType::I64
            } else {
                ValType::I32
            };
            context.push_arg_as_type(*left, op_vt, output_instructions);
            context.push_arg_as_type(*right, op_vt, output_instructions);
            let instruction = match (abstract_operation, op_vt, signed) {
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
            output_instructions.push(instruction);
            // An unsigned comparison covers the nonnegative domain. A negative
            // signed operand only wins an ordering test from the left.
            if left_signed != right_signed {
                let operand = if left_signed { *left } else { *right };
                context.push_arg_as_type(operand, op_vt, output_instructions);
                if op_vt == ValType::I32 {
                    output_instructions.extend([Instruction::I32Const(0), Instruction::I32LtS]);
                } else {
                    output_instructions.extend([Instruction::I64Const(0), Instruction::I64LtS]);
                }
                if left_signed
                    && !matches!(abstract_operation, AbstractOperation::IntegerEqual { .. })
                {
                    output_instructions.push(Instruction::I32Or);
                } else {
                    output_instructions.extend([Instruction::I32Eqz, Instruction::I32And]);
                }
            }
            let destination = context.bind_value(*result, ValType::I32);
            context.value_scalars.insert(*result, *result_type);
            output_instructions.push(Instruction::LocalSet(destination));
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
            output_instructions.push(Instruction::LocalGet(op_loc));
            output_instructions.push(Instruction::I32Eqz);
            output_instructions.push(Instruction::LocalSet(destination));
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
            output_instructions.push(Instruction::LocalGet(left_local));
            output_instructions.push(Instruction::LocalGet(right_local));
            output_instructions.push(Instruction::I32Eq);
            output_instructions.push(Instruction::LocalSet(destination));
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
            output_instructions.push(Instruction::LocalGet(left_local));
            output_instructions.push(Instruction::LocalGet(right_local));
            let instruction = match (vt, comparison) {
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
            output_instructions.push(instruction);
            output_instructions.push(Instruction::LocalSet(destination));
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
                output_instructions.push(Instruction::LocalGet(elig_loc));
                output_instructions.push(Instruction::I32Eqz);
                emit_trap_if_true(output_instructions);
            }
            output_instructions.push(Instruction::LocalGet(raw_loc));
            output_instructions.push(Instruction::LocalSet(destination));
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
            context.record_place_ptr(result.place, output_instructions);
            output_instructions.push(Instruction::LocalGet(vloc));
            emit_scalar_store(
                value.scalar_type,
                0,
                context.is_memory64,
                output_instructions,
            );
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
            let (offset, _, _) =
                context.resolve_projection_addr(*source, path, output_instructions);
            emit_scalar_load(
                result.scalar_type,
                offset,
                context.is_memory64,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(destination));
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
            let (base_off, projected_type) =
                context.resolve_canonical_projection_addr(*source, path, output_instructions);
            let f_off = projected_type
                .and_then(|tid| resolve_field_in_layout(context.layouts, tid, None, *field))
                .map_or(0, |(offset, _, _)| offset);
            emit_scalar_load(
                result.scalar_type,
                base_off + f_off,
                context.is_memory64,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(destination));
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
            let (base_off, projected_type, _) =
                context.resolve_projection_addr(dest_place, path, output_instructions);
            let f_off = projected_type
                .and_then(|tid| resolve_field_in_layout(context.layouts, tid, None, *field))
                .map_or(0, |(offset, _, _)| offset);
            output_instructions.push(Instruction::LocalGet(vloc));
            emit_scalar_store(
                value.scalar_type,
                base_off + f_off,
                context.is_memory64,
                output_instructions,
            );
        }
        AbstractOperation::EstablishZeroedStructural { result, .. }
        | AbstractOperation::EstablishStructuralLocal { result, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            if matches!(
                context.static_constants.action_for_place(result.place),
                Some(crate::wasm::lower::const_data::StaticPlaceLowering::Elided)
            ) {
                return Ok(());
            }
            let byte_size = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            context.record_place_ptr(result.place, output_instructions);
            emit_memory_zero_const_len(byte_size, context.is_memory64, output_instructions);
        }
        AbstractOperation::MoveStructuralValue { result, source, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            let byte_size = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            context.record_place_ptr(result.place, output_instructions);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, output_instructions);
            if field_offset > 0 {
                emit_addr_const(field_offset, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
            emit_memory_copy_const_len(byte_size, context.is_memory64, output_instructions);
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
            if let Some(lowering) = context.static_constants.action_for_place(result.place) {
                emit_static_place_lowering(result.place, lowering, context, output_instructions);
                return Ok(());
            }
            context.record_place_ptr(result.place, output_instructions);
            output_instructions.push(Instruction::LocalSet(context.tmp_addr_a));
            emit_write_sum_tag(
                context.layouts,
                result.structural_type,
                *result_case,
                context.tmp_addr_a,
                output_instructions,
            );
            crate::wasm::lower::ops_ext::emit_record_field_inits(
                result.place,
                result.structural_type,
                Some(*result_case),
                fields,
                context,
                output_instructions,
            );
        }
        AbstractOperation::EstablishRecord { result, fields, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            if let Some(lowering) = context.static_constants.action_for_place(result.place) {
                emit_static_place_lowering(result.place, lowering, context, output_instructions);
                return Ok(());
            }
            let byte_size = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            context.record_place_ptr(result.place, output_instructions);
            emit_memory_zero_const_len(byte_size, context.is_memory64, output_instructions);
            crate::wasm::lower::ops_ext::emit_record_field_inits(
                result.place,
                result.structural_type,
                None,
                fields,
                context,
                output_instructions,
            );
        }
        AbstractOperation::EstablishScalarArray {
            result, elements, ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            if let Some(lowering) = context.static_constants.action_for_place(result.place) {
                emit_static_place_lowering(result.place, lowering, context, output_instructions);
                return Ok(());
            }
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
                    .ok_or_else(|| {
                        vec![Diagnostic::error(
                            "scalar array element missing scalar type",
                        )]
                    })?;
                let vt = scalar_to_val_type(sc, context.is_memory64);
                let vloc = context.get_value_local(element_value, vt);
                context.record_place_ptr(result.place, output_instructions);
                output_instructions.push(Instruction::LocalGet(vloc));
                emit_scalar_store(
                    sc,
                    (element_index as u64) * elem_stride,
                    context.is_memory64,
                    output_instructions,
                );
            }
        }
        AbstractOperation::EstablishStructuralArray {
            result, elements, ..
        } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            if let Some(lowering) = context.static_constants.action_for_place(result.place) {
                emit_static_place_lowering(result.place, lowering, context, output_instructions);
                return Ok(());
            }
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
            for (element_index, element_argument) in elements.iter().enumerate() {
                context.record_place_ptr(result.place, output_instructions);
                let off_bytes = (element_index as u64) * elem_stride;
                if off_bytes > 0 {
                    emit_addr_const(off_bytes, context.is_memory64, output_instructions);
                    emit_addr_add(context.is_memory64, output_instructions);
                }
                let (soff, _, _) = context.resolve_projection_addr(
                    element_argument.place,
                    &element_argument.path,
                    output_instructions,
                );
                if soff > 0 {
                    emit_addr_const(soff, context.is_memory64, output_instructions);
                    emit_addr_add(context.is_memory64, output_instructions);
                }
                emit_memory_copy_const_len(elem_stride, context.is_memory64, output_instructions);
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
            context.record_place_ptr(result.place, output_instructions);
            match path {
                abstract_operations::StructuralCopyPath::Ordinary(segs) => {
                    let (field_offset, _, _) =
                        context.resolve_projection_addr(*source, segs, output_instructions);
                    if field_offset > 0 {
                        emit_addr_const(field_offset, context.is_memory64, output_instructions);
                        emit_addr_add(context.is_memory64, output_instructions);
                    }
                }
                abstract_operations::StructuralCopyPath::Case(segs) => {
                    let (field_offset, _) = context.resolve_canonical_projection_addr(
                        *source,
                        segs,
                        output_instructions,
                    );
                    if field_offset > 0 {
                        emit_addr_const(field_offset, context.is_memory64, output_instructions);
                        emit_addr_add(context.is_memory64, output_instructions);
                    }
                }
            }
            emit_memory_copy_const_len(byte_size, context.is_memory64, output_instructions);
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
            context.record_place_ptr(result.place, output_instructions);
            let (base_off, projected_type, _) =
                context.resolve_projection_addr(source.place(), path, output_instructions);
            let f_off = field
                .and_then(|fid| {
                    projected_type
                        .and_then(|tid| resolve_field_in_layout(context.layouts, tid, None, fid))
                })
                .map_or(0, |(offset, _, _)| offset);
            let total_off = base_off + f_off;
            if total_off > 0 {
                emit_addr_const(total_off, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
            emit_memory_copy_const_len(byte_size, context.is_memory64, output_instructions);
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
            let (base_off, projected_type, _) =
                context.resolve_projection_addr(dest_place, path, output_instructions);
            let f_off = field
                .and_then(|fid| {
                    projected_type
                        .and_then(|tid| resolve_field_in_layout(context.layouts, tid, None, fid))
                })
                .map_or(0, |(offset, _, _)| offset);
            let total_off = base_off + f_off;
            if total_off > 0 {
                emit_addr_const(total_off, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
            let (soff, _, _) =
                context.resolve_projection_addr(value.place, &value.path, output_instructions);
            if soff > 0 {
                emit_addr_const(soff, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
            emit_memory_copy_const_len(byte_size, context.is_memory64, output_instructions);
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
            let (field_offset, projected_type, _) =
                context.resolve_projection_addr(*source, path, output_instructions);
            if field_offset > 0 {
                emit_addr_const(field_offset, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
            output_instructions.push(Instruction::LocalSet(context.tmp_addr_a));
            if let Some(tid) = projected_type {
                if let Some(tag_cases) = emit_read_sum_tag_i32(
                    context.layouts,
                    tid,
                    context.tmp_addr_a,
                    output_instructions,
                ) {
                    let expected_tag = tag_cases
                        .iter()
                        .find(|case_layout| case_layout.id == *case)
                        .map(|case_layout| case_layout.tag_value as i32)
                        .unwrap_or(-1);
                    output_instructions.push(Instruction::I32Const(expected_tag));
                    output_instructions.push(Instruction::I32Eq);
                } else {
                    output_instructions.push(Instruction::I32Const(0));
                }
            } else {
                output_instructions.push(Instruction::I32Const(0));
            }
            output_instructions.push(Instruction::LocalSet(destination));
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
            let (mut soff, projected_type, _) =
                context.resolve_projection_addr(source.place, backing_path, output_instructions);
            if soff > 0 {
                emit_addr_const(soff, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
                soff = 0;
            }
            output_instructions.push(Instruction::LocalSet(context.tmp_addr_a));

            let mut declaration_shape = projected_type.and_then(|tid| {
                terminal_psi::find_structural_type(&context.body_plan.structural_types, tid)
                    .map(|decl| &decl.shape)
            });
            if let Some(terminal_psi::StructuralTypeShape::Reference { referent, .. }) =
                declaration_shape
            {
                let referent_id = *referent;
                output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
                emit_addr_load(0, context.is_memory64, output_instructions);
                output_instructions.push(Instruction::LocalSet(context.tmp_addr_a));
                declaration_shape = terminal_psi::find_structural_type(
                    &context.body_plan.structural_types,
                    referent_id,
                )
                .map(|decl| &decl.shape);
            }

            let fixed_len = match declaration_shape {
                Some(terminal_psi::StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(n),
                    ..
                }) => Some(*n),
                _ => None,
            };
            let is_bounded_owned = matches!(
                declaration_shape,
                Some(terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
                ))
            );
            let is_view_descriptor = matches!(
                declaration_shape,
                Some(terminal_psi::StructuralTypeShape::ElementView { .. })
            ) || matches!(
                declaration_shape,
                Some(terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                ))
            );

            if is_view_descriptor {
                output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
                emit_addr_load(soff, context.is_memory64, output_instructions);
                output_instructions.push(Instruction::LocalSet(context.tmp_addr_b)); // ptr
            } else if is_bounded_owned {
                output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
                emit_addr_const(
                    soff + context.layouts.pointer_size,
                    context.is_memory64,
                    output_instructions,
                );
                emit_addr_add(context.is_memory64, output_instructions);
                output_instructions.push(Instruction::LocalSet(context.tmp_addr_b));
            } else {
                output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
                output_instructions.push(Instruction::LocalSet(context.tmp_addr_b)); // ptr is storage address directly
            }

            let len_tmp = context.alloc_local(context.addr_ty);
            match (region, fixed_range) {
                (ElementViewRegion::WholeCollection, Some((start, end))) => {
                    if start > end {
                        output_instructions.push(Instruction::Unreachable);
                        emit_addr_const(0, context.is_memory64, output_instructions);
                        output_instructions.push(Instruction::LocalSet(len_tmp));
                    } else {
                        if let Some(arr_len) = fixed_len {
                            if end > arr_len {
                                output_instructions.push(Instruction::Unreachable);
                            }
                        } else if is_view_descriptor {
                            output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
                            emit_addr_load(
                                soff + context.layouts.pointer_size,
                                context.is_memory64,
                                output_instructions,
                            );
                            if !context.is_memory64 {
                                output_instructions.push(Instruction::I64ExtendI32U);
                            }
                            output_instructions.push(Instruction::I64Const(end as i64));
                            output_instructions.push(Instruction::I64LtU);
                            emit_trap_if_true(output_instructions);
                        } else if is_bounded_owned {
                            output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
                            emit_addr_load(soff, context.is_memory64, output_instructions);
                            if !context.is_memory64 {
                                output_instructions.push(Instruction::I64ExtendI32U);
                            }
                            output_instructions.push(Instruction::I64Const(end as i64));
                            output_instructions.push(Instruction::I64LtU);
                            emit_trap_if_true(output_instructions);
                        }
                        if start > 0 {
                            output_instructions.push(Instruction::LocalGet(context.tmp_addr_b));
                            emit_addr_const(
                                start.saturating_mul(elem_stride),
                                context.is_memory64,
                                output_instructions,
                            );
                            emit_addr_add(context.is_memory64, output_instructions);
                            output_instructions.push(Instruction::LocalSet(context.tmp_addr_b));
                        }
                        emit_addr_const(end - start, context.is_memory64, output_instructions);
                        output_instructions.push(Instruction::LocalSet(len_tmp));
                    }
                }
                (ElementViewRegion::WholeCollection, None) => {
                    if let Some(arr_len) = fixed_len {
                        emit_addr_const(arr_len, context.is_memory64, output_instructions);
                    } else if is_bounded_owned {
                        output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
                        emit_addr_load(soff, context.is_memory64, output_instructions);
                    } else {
                        output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
                        emit_addr_load(
                            soff + context.layouts.pointer_size,
                            context.is_memory64,
                            output_instructions,
                        );
                    }
                    output_instructions.push(Instruction::LocalSet(len_tmp));
                }
                (ElementViewRegion::WholeRepresentation { source_length, .. }, _) => {
                    context.push_value_as_addr(*source_length, output_instructions);
                    emit_stride_div_u(elem_stride.max(1), context.is_memory64, output_instructions);
                    output_instructions.push(Instruction::LocalSet(len_tmp));
                }
                (ElementViewRegion::RepresentationBytes { start, end, .. }, _) => {
                    output_instructions.push(Instruction::LocalGet(context.tmp_addr_b));
                    context.push_value_as_addr(*start, output_instructions);
                    emit_addr_add(context.is_memory64, output_instructions);
                    output_instructions.push(Instruction::LocalSet(context.tmp_addr_b));

                    context.push_value_as_i64(*end, output_instructions);
                    context.push_value_as_i64(*start, output_instructions);
                    output_instructions.push(Instruction::I64Sub);
                    crate::wasm::memory64::emit_checked_u64_to_addr(
                        context.is_memory64,
                        context.tmp_i64_b,
                        output_instructions,
                    );
                    emit_stride_div_u(elem_stride.max(1), context.is_memory64, output_instructions);
                    output_instructions.push(Instruction::LocalSet(len_tmp));
                }
            }
            context.record_place_ptr(*destination, output_instructions);
            output_instructions.push(Instruction::LocalGet(context.tmp_addr_b));
            emit_addr_store(0, context.is_memory64, output_instructions);
            context.record_place_ptr(*destination, output_instructions);
            output_instructions.push(Instruction::LocalGet(len_tmp));
            emit_addr_store(
                context.layouts.pointer_size,
                context.is_memory64,
                output_instructions,
            );
        }
        AbstractOperation::ElementViewLength { result, source, .. } => {
            let dst_vt = scalar_to_val_type(result.scalar_type, context.is_memory64);
            let destination = context.bind_value(result.value, dst_vt);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, output_instructions);
            emit_addr_load(
                field_offset + context.layouts.pointer_size,
                context.is_memory64,
                output_instructions,
            );
            if !context.is_memory64 && dst_vt == ValType::I64 {
                output_instructions.push(Instruction::I64ExtendI32U);
            }
            output_instructions.push(Instruction::LocalSet(destination));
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
            context.push_value_as_i64(*index, output_instructions);
            context.push_value_as_i64(*length, output_instructions);
            output_instructions.push(Instruction::I64GeU);
            emit_trap_if_true(output_instructions);

            let (field_offset, view_ty, _) =
                context.resolve_projection_addr(source.place, &source.path, output_instructions);
            emit_addr_load(field_offset, context.is_memory64, output_instructions);
            let (elem_stride, elem_ty, elem_scalar) =
                context.resolve_element_indexing(view_ty).map_or_else(
                    || {
                        let (elem_sz, _) = context.layouts.scalar_size_align(result.scalar_type);
                        (elem_sz.max(1), None, Some(result.scalar_type))
                    },
                    |(stride, ety, esc, _, _)| (stride.max(1), ety, esc),
                );
            context.push_value_as_addr(*index, output_instructions);
            emit_stride_mul(elem_stride, context.is_memory64, output_instructions);
            emit_addr_add(context.is_memory64, output_instructions);
            let (field_off, _, _) =
                context.resolve_path_from(elem_ty, elem_scalar, path, output_instructions);
            emit_scalar_load(
                result.scalar_type,
                field_off,
                context.is_memory64,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(destination));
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
                .ok_or_else(|| vec![Diagnostic::error("indexed write missing scalar type")])?;
            let vt = scalar_to_val_type(sc, context.is_memory64);
            let vloc = context.get_value_local(*value, vt);
            context.push_value_as_i64(*index, output_instructions);
            context.push_value_as_i64(*length, output_instructions);
            output_instructions.push(Instruction::I64GeU);
            emit_trap_if_true(output_instructions);

            let (field_offset, view_ty, _) = context.resolve_projection_addr(
                destination.place,
                &destination.path,
                output_instructions,
            );
            emit_addr_load(field_offset, context.is_memory64, output_instructions);
            let (elem_stride, elem_ty, elem_scalar) =
                context.resolve_element_indexing(view_ty).map_or_else(
                    || {
                        let (elem_sz, _) = context.layouts.scalar_size_align(sc);
                        (elem_sz.max(1), None, Some(sc))
                    },
                    |(stride, ety, esc, _, _)| (stride.max(1), ety, esc),
                );
            context.push_value_as_addr(*index, output_instructions);
            emit_stride_mul(elem_stride, context.is_memory64, output_instructions);
            emit_addr_add(context.is_memory64, output_instructions);
            let (field_off, _, _) =
                context.resolve_path_from(elem_ty, elem_scalar, path, output_instructions);
            output_instructions.push(Instruction::LocalGet(vloc));
            emit_scalar_store(sc, field_off, context.is_memory64, output_instructions);
        }
        AbstractOperation::ByteSequenceWrite {
            destination,
            index,
            value,
            length,
            ..
        } => {
            let Some(&scalar) = context.value_scalars.get(value) else {
                return Err(vec![Diagnostic::error(
                    "Wasm byte sequence write requires a known value type",
                )]);
            };
            emit_byte_access_address(
                context,
                destination,
                *index,
                *length,
                scalar,
                output_instructions,
            )?;
            let value_type = scalar_to_val_type(scalar, context.is_memory64);
            let local = context.get_value_local(*value, value_type);
            output_instructions.push(Instruction::LocalGet(local));
            emit_scalar_store(scalar, 0, context.is_memory64, output_instructions);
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
            context.push_value_as_i64(*end, output_instructions);
            context.push_value_as_i64(*length, output_instructions);
            output_instructions.push(Instruction::I64GtU);
            context.push_value_as_i64(*start, output_instructions);
            context.push_value_as_i64(*end, output_instructions);
            output_instructions.push(Instruction::I64GtU);
            output_instructions.push(Instruction::I32Or);
            emit_trap_if_true(output_instructions);

            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, output_instructions);
            emit_addr_load(field_offset, context.is_memory64, output_instructions);
            context.push_value_as_addr(*start, output_instructions);
            emit_addr_add(context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalSet(context.tmp_addr_a));

            context.push_value_as_i64(*end, output_instructions);
            context.push_value_as_i64(*start, output_instructions);
            output_instructions.push(Instruction::I64Sub);
            crate::wasm::memory64::emit_checked_u64_to_addr(
                context.is_memory64,
                context.tmp_i64_b,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(context.tmp_addr_b));

            context.record_place_ptr(result.place, output_instructions);
            output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
            emit_addr_store(0, context.is_memory64, output_instructions);
            context.record_place_ptr(result.place, output_instructions);
            output_instructions.push(Instruction::LocalGet(context.tmp_addr_b));
            emit_addr_store(
                context.layouts.pointer_size,
                context.is_memory64,
                output_instructions,
            );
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

            context.push_value_as_i64(*end, output_instructions);
            context.push_value_as_i64(*length, output_instructions);
            output_instructions.push(Instruction::I64GtU);
            context.push_value_as_i64(*start, output_instructions);
            context.push_value_as_i64(*end, output_instructions);
            output_instructions.push(Instruction::I64GtU);
            output_instructions.push(Instruction::I32Or);
            emit_trap_if_true(output_instructions);

            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, output_instructions);
            emit_addr_load(field_offset, context.is_memory64, output_instructions);
            context.push_value_as_addr(*start, output_instructions);
            emit_stride_mul(stride, context.is_memory64, output_instructions);
            emit_addr_add(context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalSet(context.tmp_addr_a));

            context.push_value_as_i64(*end, output_instructions);
            context.push_value_as_i64(*start, output_instructions);
            output_instructions.push(Instruction::I64Sub);
            crate::wasm::memory64::emit_checked_u64_to_addr(
                context.is_memory64,
                context.tmp_i64_b,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(context.tmp_addr_b));

            context.record_place_ptr(result.place, output_instructions);
            output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
            emit_addr_store(0, context.is_memory64, output_instructions);
            context.record_place_ptr(result.place, output_instructions);
            output_instructions.push(Instruction::LocalGet(context.tmp_addr_b));
            emit_addr_store(
                context.layouts.pointer_size,
                context.is_memory64,
                output_instructions,
            );
        }
        AbstractOperation::ScalarSelect { .. }
        | AbstractOperation::ScalarClassify { .. }
        | AbstractOperation::ScalarDeclassify { .. } => {
            unreachable!("WebAssembly target fails closed before lowering secret operations");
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
            output_instructions.push(Instruction::LocalGet(source_local));
            match (src_vt, dst_vt) {
                (ValType::I32, ValType::F32) => {
                    output_instructions.push(Instruction::F32ReinterpretI32)
                }
                (ValType::F32, ValType::I32) => {
                    output_instructions.push(Instruction::I32ReinterpretF32)
                }
                (ValType::I64, ValType::F64) => {
                    output_instructions.push(Instruction::F64ReinterpretI64)
                }
                (ValType::F64, ValType::I64) => {
                    output_instructions.push(Instruction::I64ReinterpretF64)
                }
                (ValType::I32, ValType::I64) => {
                    output_instructions.push(Instruction::I64ExtendI32U)
                }
                (ValType::I64, ValType::I32) => output_instructions.push(Instruction::I32WrapI64),
                (
                    ValType::I32
                    | ValType::I64
                    | ValType::F32
                    | ValType::F64
                    | ValType::V128
                    | ValType::FuncRef
                    | ValType::ExternRef,
                    ValType::I32
                    | ValType::I64
                    | ValType::F32
                    | ValType::F64
                    | ValType::V128
                    | ValType::FuncRef
                    | ValType::ExternRef,
                ) => {}
            }
            output_instructions.push(Instruction::LocalSet(destination));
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
            output_instructions.push(Instruction::LocalGet(left_local));
            output_instructions.push(Instruction::LocalGet(right_local));
            if *format == IeeeFloatFormat::Binary32 {
                output_instructions.push(Instruction::F32Mul);
                output_instructions.push(Instruction::LocalGet(addend_local));
                output_instructions.push(Instruction::F32Add);
            } else {
                output_instructions.push(Instruction::F64Mul);
                output_instructions.push(Instruction::LocalGet(addend_local));
                output_instructions.push(Instruction::F64Add);
            }
            output_instructions.push(Instruction::LocalSet(destination));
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
                context.push_value_as_i64(*address, output_instructions);
                crate::wasm::memory64::emit_checked_u64_to_addr(
                    context.is_memory64,
                    context.tmp_i64_b,
                    output_instructions,
                );
                output_instructions.push(Instruction::LocalSet(context.tmp_addr_a));
                context.push_value_as_i64(*count, output_instructions);
                crate::wasm::memory64::emit_checked_u64_to_addr(
                    context.is_memory64,
                    context.tmp_i64_b,
                    output_instructions,
                );
                output_instructions.push(Instruction::LocalSet(context.tmp_addr_b));

                context.record_place_ptr(result.place, output_instructions);
                output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
                emit_addr_store(0, context.is_memory64, output_instructions);
                context.record_place_ptr(result.place, output_instructions);
                output_instructions.push(Instruction::LocalGet(context.tmp_addr_b));
                emit_addr_store(
                    context.layouts.pointer_size,
                    context.is_memory64,
                    output_instructions,
                );
                return Ok(());
            }
            let address_location =
                context.ensure_value_as_type(*address, context.addr_ty, output_instructions);
            context.record_place_ptr(result.place, output_instructions);
            output_instructions.push(Instruction::LocalGet(address_location));
            emit_addr_store(
                u64::from(context.layouts.reference_layout.address_byte_offset),
                context.is_memory64,
                output_instructions,
            );
        }
        AbstractOperation::UpgradeMutability { result, source, .. }
        | AbstractOperation::EstablishAccessReference { result, source, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            context.record_place_ptr(result.place, output_instructions);
            let (field_offset, resolved_type, _) =
                context.resolve_projection_addr(source.place, &source.path, output_instructions);
            if field_offset > 0 {
                emit_addr_const(field_offset, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
            let source_is_reference = resolved_type.is_some_and(|type_id| {
                terminal_psi::find_structural_type(&context.body_plan.structural_types, type_id)
                    .is_some_and(|decl| {
                        matches!(
                            decl.shape,
                            terminal_psi::StructuralTypeShape::Reference { .. }
                        )
                    })
            });
            if source_is_reference {
                emit_memory_copy_const_len(
                    context.layouts.reference_layout.byte_size as u64,
                    context.is_memory64,
                    output_instructions,
                );
            } else {
                emit_addr_store(
                    u64::from(context.layouts.reference_layout.address_byte_offset),
                    context.is_memory64,
                    output_instructions,
                );
            }
        }
        AbstractOperation::EstablishReference { result, source, .. } => {
            context
                .place_types
                .insert(result.place, result.structural_type);
            context.record_place_ptr(result.place, output_instructions);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, output_instructions);
            if field_offset > 0 {
                emit_addr_const(field_offset, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
            emit_addr_store(
                u64::from(context.layouts.reference_layout.address_byte_offset),
                context.is_memory64,
                output_instructions,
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
                let (field_offset, _, _) =
                    context.resolve_projection_addr(*source, path, output_instructions);
                if field_offset > 0 {
                    emit_addr_const(field_offset, context.is_memory64, output_instructions);
                    emit_addr_add(context.is_memory64, output_instructions);
                }
                output_instructions.push(Instruction::LocalSet(destination));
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
                output_instructions.push(Instruction::I64Const(align as i64));
                output_instructions.push(Instruction::LocalSet(destination));
            }
        },
        AbstractOperation::ByteSequencePredicate {
            result,
            operand,
            predicate,
            ..
        } => {
            let destination = context.bind_value(result.value, ValType::I32);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            super::byte_predicate::emit(
                context,
                operand,
                *predicate,
                destination,
                output_instructions,
            )?;
        }
        AbstractOperation::ByteSequenceLength { result, source, .. } => {
            let dst_vt = scalar_to_val_type(result.scalar_type, context.is_memory64);
            let destination = context.bind_value(result.value, dst_vt);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, output_instructions);
            emit_addr_load(
                field_offset + context.layouts.pointer_size,
                context.is_memory64,
                output_instructions,
            );
            if !context.is_memory64 && dst_vt == ValType::I64 {
                output_instructions.push(Instruction::I64ExtendI32U);
            }
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::ByteSequenceRead {
            result,
            source,
            index,
            length,
            ..
        } => {
            let scalar = result.scalar_type;
            let value_type = scalar_to_val_type(scalar, context.is_memory64);
            let destination = context.bind_value(result.value, value_type);
            context.value_scalars.insert(result.value, scalar);
            emit_byte_access_address(
                context,
                source,
                *index,
                *length,
                scalar,
                output_instructions,
            )?;
            emit_scalar_load(scalar, 0, context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalSet(destination));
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
                        context.push_arg_as_type(arg_v, vt, output_instructions);
                    }
                    for sa in structural_arguments {
                        let (field_offset, _, _) = context.resolve_projection_addr(
                            sa.place,
                            &sa.path,
                            output_instructions,
                        );
                        if field_offset > 0 {
                            emit_addr_const(field_offset, context.is_memory64, output_instructions);
                            emit_addr_add(context.is_memory64, output_instructions);
                        }
                    }
                    if callee_meta.sret_size.is_some()
                        && let AbstractStructuralCallResult::Structural { result: sret, .. } =
                            result
                    {
                        context.place_types.insert(sret.place, sret.structural_type);
                        context.record_place_ptr(sret.place, output_instructions);
                    }
                    output_instructions.push(Instruction::Call(callee_meta.wasm_func_idx));
                    if let AbstractStructuralCallResult::Scalar(scalar_result) = result {
                        let vt = scalar_to_val_type(scalar_result.scalar_type, context.is_memory64);
                        let destination = context.bind_value(scalar_result.value, vt);
                        context
                            .value_scalars
                            .insert(scalar_result.value, scalar_result.scalar_type);
                        output_instructions.push(Instruction::LocalSet(destination));
                    } else {
                        for _ in 0..callee_meta.sig.results.len() {
                            output_instructions.push(Instruction::Drop);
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
                for argument_value in arguments {
                    p_types.push(
                        context
                            .value_scalars
                            .get(argument_value)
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
                    output_instructions.push(Instruction::LocalGet(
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
                        context.resolve_projection_addr(sa.place, &sa.path, output_instructions);
                    if field_offset > 0 {
                        emit_addr_const(field_offset, context.is_memory64, output_instructions);
                        emit_addr_add(context.is_memory64, output_instructions);
                    }
                }
                if let AbstractStructuralCallResult::Structural { result: sret, .. } = result {
                    context.place_types.insert(sret.place, sret.structural_type);
                    context.record_place_ptr(sret.place, output_instructions);
                }
                output_instructions.push(Instruction::LocalGet(desc_loc));
                output_instructions.push(Instruction::I32Eqz);
                emit_trap_if_true(output_instructions);
                output_instructions.push(Instruction::LocalGet(desc_loc));
                output_instructions.push(Instruction::CallIndirect {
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
                    output_instructions.push(Instruction::LocalSet(destination));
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
            output_instructions.push(Instruction::I32Const(slot as i32));
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractOperation::MachineAddress {
            result, machine, ..
        } => {
            let slot = context.table_slots.get(machine).copied().unwrap_or(0);
            let destination = context.bind_value(result.value, context.addr_ty);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            emit_addr_const(u64::from(slot), context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalSet(destination));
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
                output_instructions,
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
            context.record_place_ptr(*destination, output_instructions);
            output_instructions.push(Instruction::LocalGet(vloc));
            emit_scalar_store(
                value.scalar_type,
                0,
                context.is_memory64,
                output_instructions,
            );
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
            let (field_offset, _, _) =
                context.resolve_projection_addr(dest_place, path, output_instructions);
            output_instructions.push(Instruction::LocalGet(vloc));
            emit_scalar_store(
                value.scalar_type,
                field_offset,
                context.is_memory64,
                output_instructions,
            );
        }
        AbstractOperation::StructuralByteViewFieldStore {
            destination,
            path,
            field,
            source,
            ..
        } => {
            let (mut current_offset, projected_type, _) =
                context.resolve_projection_addr(*destination, path, output_instructions);
            if let Some(fid) = field
                && let Some(tid) = projected_type
                && let Some((foff, _, _)) =
                    resolve_field_in_layout(context.layouts, tid, None, *fid)
            {
                current_offset += foff;
            }
            if current_offset > 0 {
                emit_addr_const(current_offset, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
            context.record_place_ptr(*source, output_instructions);
            emit_memory_copy_const_len(
                context.layouts.pointer_size * 2,
                context.is_memory64,
                output_instructions,
            );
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
            let (mut current_offset, projected_type, _) =
                context.resolve_projection_addr(*source, path, output_instructions);
            if let Some(tid) = projected_type
                && let Some((foff, _, _)) =
                    resolve_field_in_layout(context.layouts, tid, None, *field)
            {
                current_offset += foff;
            }
            emit_addr_load(
                current_offset + context.layouts.pointer_size,
                context.is_memory64,
                output_instructions,
            );
            if !context.is_memory64 && dst_vt == ValType::I64 {
                output_instructions.push(Instruction::I64ExtendI32U);
            }
            output_instructions.push(Instruction::LocalSet(destination));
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
            context.push_value_as_i64(*length, output_instructions);
            output_instructions.push(Instruction::I64Const(*extent as i64));
            output_instructions.push(Instruction::I64Ne);
            emit_trap_if_true(output_instructions);

            context.record_place_ptr(result.place, output_instructions);
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, output_instructions);
            emit_addr_load(field_offset, context.is_memory64, output_instructions);
            emit_addr_store(
                u64::from(context.layouts.reference_layout.address_byte_offset),
                context.is_memory64,
                output_instructions,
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
            let source_pointer =
                context.resolve_structural_arg_ptr(source.place, &source.path, output_instructions);
            context.record_place_ptr(result.place, output_instructions);
            let destination_pointer = context.alloc_local(context.addr_ty);
            output_instructions.push(Instruction::LocalSet(destination_pointer));
            crate::wasm::simd::emit_packed_integer_unary(
                context,
                *operation,
                source_pointer,
                destination_pointer,
                output_instructions,
            )
            .map_err(|reason| vec![Diagnostic::error(reason)])?;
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
            let left_pointer =
                context.resolve_structural_arg_ptr(left.place, &left.path, output_instructions);
            let right_pointer =
                context.resolve_structural_arg_ptr(right.place, &right.path, output_instructions);
            context.record_place_ptr(result.place, output_instructions);
            let destination_pointer = context.alloc_local(context.addr_ty);
            output_instructions.push(Instruction::LocalSet(destination_pointer));
            crate::wasm::simd::emit_packed_integer_binary(
                context,
                *operation,
                left_pointer,
                right_pointer,
                destination_pointer,
                output_instructions,
            )
            .map_err(|reason| vec![Diagnostic::error(reason)])?;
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
            let source_pointer =
                context.resolve_structural_arg_ptr(source.place, &source.path, output_instructions);
            context.record_place_ptr(result.place, output_instructions);
            let destination_pointer = context.alloc_local(context.addr_ty);
            output_instructions.push(Instruction::LocalSet(destination_pointer));
            crate::wasm::simd::emit_packed_float_unary(
                context,
                *operation,
                source_pointer,
                destination_pointer,
                output_instructions,
            );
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
            let left_pointer =
                context.resolve_structural_arg_ptr(left.place, &left.path, output_instructions);
            let right_pointer =
                context.resolve_structural_arg_ptr(right.place, &right.path, output_instructions);
            context.record_place_ptr(result.place, output_instructions);
            let destination_pointer = context.alloc_local(context.addr_ty);
            output_instructions.push(Instruction::LocalSet(destination_pointer));
            crate::wasm::simd::emit_packed_float_binary(
                context,
                *operation,
                left_pointer,
                right_pointer,
                destination_pointer,
                output_instructions,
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
            let a_ptr = context.resolve_structural_arg_ptr(a.place, &a.path, output_instructions);
            let b_ptr = context.resolve_structural_arg_ptr(b.place, &b.path, output_instructions);
            let c_ptr = context.resolve_structural_arg_ptr(c.place, &c.path, output_instructions);
            context.record_place_ptr(result.place, output_instructions);
            let destination_pointer = context.alloc_local(context.addr_ty);
            output_instructions.push(Instruction::LocalSet(destination_pointer));
            crate::wasm::simd::emit_packed_integer_ternary(
                context,
                *operation,
                a_ptr,
                b_ptr,
                c_ptr,
                destination_pointer,
                output_instructions,
            )
            .map_err(|reason| vec![Diagnostic::error(reason)])?;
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
            let a_ptr = context.resolve_structural_arg_ptr(a.place, &a.path, output_instructions);
            let b_ptr = context.resolve_structural_arg_ptr(b.place, &b.path, output_instructions);
            let c_ptr = context.resolve_structural_arg_ptr(c.place, &c.path, output_instructions);
            context.record_place_ptr(result.place, output_instructions);
            let destination_pointer = context.alloc_local(context.addr_ty);
            output_instructions.push(Instruction::LocalSet(destination_pointer));
            crate::wasm::simd::emit_packed_float_ternary(
                context,
                *operation,
                a_ptr,
                b_ptr,
                c_ptr,
                destination_pointer,
                output_instructions,
            );
        }
        AbstractOperation::AtomicEvent { event, .. } => {
            crate::wasm::lower::ops_ext::lower_atomic_event(event, context, output_instructions)?;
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
            context.push_value_as_i64(*committed, output_instructions);
            output_instructions.push(Instruction::LocalSet(req_i64));
            let sret_pointer = context.alloc_local(context.addr_ty);
            context.record_place_ptr(result.place, output_instructions);
            output_instructions.push(Instruction::LocalSet(sret_pointer));
            let sret_sz = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            emit_zero_struct(
                sret_pointer,
                sret_sz,
                context.is_memory64,
                output_instructions,
            );
            // If `committed > bound` (in full 64-bit unsigned arithmetic), write Rejected directly without dead zero stores or a second branch.
            output_instructions.push(Instruction::LocalGet(req_i64));
            output_instructions.push(Instruction::I64Const(*bound as i64));
            output_instructions.push(Instruction::I64GtU);
            output_instructions.push(Instruction::If(BlockType::Empty));
            {
                emit_write_sum_tag(
                    context.layouts,
                    result.structural_type,
                    *rejected_case,
                    sret_pointer,
                    output_instructions,
                );
            }
            output_instructions.push(Instruction::Else);
            {
                let req_loc = if context.is_memory64 {
                    req_i64
                } else {
                    let loc = context.alloc_local(ValType::I32);
                    output_instructions.push(Instruction::LocalGet(req_i64));
                    crate::wasm::memory64::emit_checked_u64_to_addr(
                        false,
                        context.tmp_i64_b,
                        output_instructions,
                    );
                    output_instructions.push(Instruction::LocalSet(loc));
                    loc
                };
                let ok_loc = context.alloc_local(ValType::I32);
                emit_establish_activation_claim_unchecked(
                    req_loc,
                    context.tmp_addr_a,
                    context.tmp_addr_b,
                    ok_loc,
                    context.is_memory64,
                    output_instructions,
                );
                output_instructions.push(Instruction::LocalGet(ok_loc));
                output_instructions.push(Instruction::If(BlockType::Empty));
                {
                    emit_write_sum_tag(
                        context.layouts,
                        result.structural_type,
                        *established_case,
                        sret_pointer,
                        output_instructions,
                    );
                    let claim_off = crate::wasm::lower::ops_ext::sum_case_field_offset(
                        context.layouts,
                        result.structural_type,
                        *established_case,
                        0,
                    )
                    .unwrap_or(context.layouts.pointer_align);
                    emit_store_slice_field(
                        sret_pointer,
                        claim_off,
                        context.tmp_addr_a,
                        context.tmp_addr_b,
                        context.is_memory64,
                        output_instructions,
                    );
                }
                output_instructions.push(Instruction::Else);
                {
                    emit_write_sum_tag(
                        context.layouts,
                        result.structural_type,
                        *rejected_case,
                        sret_pointer,
                        output_instructions,
                    );
                }
                output_instructions.push(Instruction::End);
            }
            output_instructions.push(Instruction::End);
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
            context.push_value_as_i64(*committed_at, output_instructions);
            output_instructions.push(Instruction::LocalSet(split_i64));
            let (field_offset, _, _) =
                context.resolve_projection_addr(source.place, &source.path, output_instructions);
            let source_slot = context.alloc_local(context.addr_ty);
            output_instructions.push(Instruction::LocalTee(source_slot));
            emit_addr_load(field_offset, context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalSet(context.tmp_addr_a));
            output_instructions.push(Instruction::LocalGet(source_slot));
            emit_addr_load(
                field_offset + context.layouts.pointer_size,
                context.is_memory64,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(context.tmp_addr_b));
            let sret_pointer = context.alloc_local(context.addr_ty);
            context.record_place_ptr(result.place, output_instructions);
            output_instructions.push(Instruction::LocalSet(sret_pointer));
            let sret_sz = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            emit_zero_struct(
                sret_pointer,
                sret_sz,
                context.is_memory64,
                output_instructions,
            );

            output_instructions.push(Instruction::LocalGet(split_i64));
            output_instructions.push(Instruction::I64Const(*bound_at as i64));
            output_instructions.push(Instruction::I64LeU);
            output_instructions.push(Instruction::LocalGet(split_i64));
            output_instructions.push(Instruction::LocalGet(context.tmp_addr_b));
            if !context.is_memory64 {
                output_instructions.push(Instruction::I64ExtendI32U);
            }
            output_instructions.push(Instruction::I64LeU);
            output_instructions.push(Instruction::I32And);
            output_instructions.push(Instruction::If(BlockType::Empty));
            {
                let split_loc = if context.is_memory64 {
                    split_i64
                } else {
                    let loc = context.alloc_local(ValType::I32);
                    output_instructions.push(Instruction::LocalGet(split_i64));
                    output_instructions.push(Instruction::I32WrapI64);
                    output_instructions.push(Instruction::LocalSet(loc));
                    loc
                };
                emit_write_sum_tag(
                    context.layouts,
                    result.structural_type,
                    *covered_case,
                    sret_pointer,
                    output_instructions,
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
                    sret_pointer,
                    (f0, f1),
                    crate::wasm::lower::activation::SliceLocals {
                        ptr: context.tmp_addr_a,
                        len: context.tmp_addr_b,
                    },
                    split_loc,
                    context.is_memory64,
                    output_instructions,
                );
            }
            output_instructions.push(Instruction::Else);
            {
                emit_write_sum_tag(
                    context.layouts,
                    result.structural_type,
                    *rejected_case,
                    sret_pointer,
                    output_instructions,
                );
                let f0 = crate::wasm::lower::ops_ext::sum_case_field_offset(
                    context.layouts,
                    result.structural_type,
                    *rejected_case,
                    0,
                )
                .unwrap_or(context.layouts.pointer_align);
                emit_store_slice_field(
                    sret_pointer,
                    f0,
                    context.tmp_addr_a,
                    context.tmp_addr_b,
                    context.is_memory64,
                    output_instructions,
                );
            }
            output_instructions.push(Instruction::End);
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
            let (loff, _, _) =
                context.resolve_projection_addr(lower.place, &lower.path, output_instructions);
            output_instructions.push(Instruction::LocalTee(context.tmp_addr_a));
            emit_addr_load(loff, context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalSet(lp));
            output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
            emit_addr_load(
                loff + context.layouts.pointer_size,
                context.is_memory64,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(ll));
            let (uoff, _, _) =
                context.resolve_projection_addr(upper.place, &upper.path, output_instructions);
            output_instructions.push(Instruction::LocalTee(context.tmp_addr_a));
            emit_addr_load(uoff, context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalSet(rp));
            output_instructions.push(Instruction::LocalGet(context.tmp_addr_a));
            emit_addr_load(
                uoff + context.layouts.pointer_size,
                context.is_memory64,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(rl));

            let sret_pointer = context.alloc_local(context.addr_ty);
            context.record_place_ptr(result.place, output_instructions);
            output_instructions.push(Instruction::LocalSet(sret_pointer));
            let sret_sz = context
                .layouts
                .get(result.structural_type)
                .map_or(0, |layout| layout.size);
            emit_zero_struct(
                sret_pointer,
                sret_sz,
                context.is_memory64,
                output_instructions,
            );

            output_instructions.push(Instruction::LocalGet(lp));
            output_instructions.push(Instruction::LocalGet(ll));
            emit_addr_add(context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalGet(rp));
            output_instructions.push(if context.is_memory64 {
                Instruction::I64Eq
            } else {
                Instruction::I32Eq
            });
            output_instructions.push(Instruction::If(BlockType::Empty));
            {
                emit_write_sum_tag(
                    context.layouts,
                    result.structural_type,
                    *covered_case,
                    sret_pointer,
                    output_instructions,
                );
                let f0 = crate::wasm::lower::ops_ext::sum_case_field_offset(
                    context.layouts,
                    result.structural_type,
                    *covered_case,
                    0,
                )
                .unwrap_or(context.layouts.pointer_align);
                emit_store_merged_claim_slice(
                    sret_pointer,
                    f0,
                    lp,
                    ll,
                    rl,
                    context.is_memory64,
                    output_instructions,
                );
            }
            output_instructions.push(Instruction::Else);
            {
                emit_write_sum_tag(
                    context.layouts,
                    result.structural_type,
                    *rejected_case,
                    sret_pointer,
                    output_instructions,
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
                emit_store_slice_field(
                    sret_pointer,
                    f0,
                    lp,
                    ll,
                    context.is_memory64,
                    output_instructions,
                );
                emit_store_slice_field(
                    sret_pointer,
                    f1,
                    rp,
                    rl,
                    context.is_memory64,
                    output_instructions,
                );
            }
            output_instructions.push(Instruction::End);
        }
        AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::DecomposeStructuralValue { .. } => {}
        AbstractOperation::RegisterAccess {
            service,
            event,
            result,
            ..
        } => {
            if service.is_some() {
                return Err(vec![Diagnostic::error(
                    "hardware privilege / port / register operations are unsupported on Wasm targets",
                )]);
            }
            match event {
                terminal_psi::RegisterAccessEvent::PrefetchRead { .. }
                | terminal_psi::RegisterAccessEvent::CpuPause
                | terminal_psi::RegisterAccessEvent::CpuNop => {}
                terminal_psi::RegisterAccessEvent::CpuFeatureProbe(_) => {
                    let Some(abstract_result) = result else {
                        return Err(vec![Diagnostic::error(
                            "Wasm CPU feature probe requires a scalar boolean result",
                        )]);
                    };
                    let destination = context.bind_value(abstract_result.value, ValType::I32);
                    context
                        .value_scalars
                        .insert(abstract_result.value, abstract_result.scalar_type);
                    output_instructions.push(Instruction::I32Const(0));
                    output_instructions.push(Instruction::LocalSet(destination));
                }
                terminal_psi::RegisterAccessEvent::ProcessorHalt
                | terminal_psi::RegisterAccessEvent::Aarch64ReadDit
                | terminal_psi::RegisterAccessEvent::Aarch64EnableDit
                | terminal_psi::RegisterAccessEvent::Aarch64RestoreDit { .. }
                | terminal_psi::RegisterAccessEvent::Aarch64SpeculationBarrier
                | terminal_psi::RegisterAccessEvent::SwapGsBase
                | terminal_psi::RegisterAccessEvent::SoftwareInterrupt { .. }
                | terminal_psi::RegisterAccessEvent::MemoryFence { .. }
                | terminal_psi::RegisterAccessEvent::InterruptControl { .. }
                | terminal_psi::RegisterAccessEvent::Read { .. }
                | terminal_psi::RegisterAccessEvent::Write { .. }
                | terminal_psi::RegisterAccessEvent::PortRead { .. }
                | terminal_psi::RegisterAccessEvent::PortWrite { .. }
                | terminal_psi::RegisterAccessEvent::PortRead16 { .. }
                | terminal_psi::RegisterAccessEvent::PortWrite16 { .. }
                | terminal_psi::RegisterAccessEvent::PortRead32 { .. }
                | terminal_psi::RegisterAccessEvent::PortWrite32 { .. }
                | terminal_psi::RegisterAccessEvent::ModelSpecificRead { .. }
                | terminal_psi::RegisterAccessEvent::ModelSpecificWrite { .. }
                | terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite { .. }
                | terminal_psi::RegisterAccessEvent::TimeStampCounterRead => {
                    return Err(vec![Diagnostic::error(
                        "hardware privilege / port / register operations are unsupported on Wasm targets",
                    )]);
                }
            }
        }
        AbstractOperation::PortWrite { .. }
        | AbstractOperation::ActivateTaskRegister { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::ReloadSegmentDescriptors { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::PrivilegeExit { .. } => {
            return Err(vec![Diagnostic::error(
                "hardware privilege / port / register operations are unsupported on Wasm targets",
            )]);
        }
        AbstractOperation::EstablishNativeCodeLayout { .. }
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
    sret_pointer: u32,
    offsets: (u64, u64),
    source: crate::wasm::lower::activation::SliceLocals,
    split_loc: u32,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    let (f0, f1) = offsets;
    let ptr_sz = if is_memory64 { 8 } else { 4 };
    emit_store_slice_field(
        sret_pointer,
        f0,
        source.ptr,
        split_loc,
        is_memory64,
        output_instructions,
    );
    output_instructions.push(Instruction::LocalGet(sret_pointer));
    output_instructions.push(Instruction::LocalGet(source.ptr));
    output_instructions.push(Instruction::LocalGet(split_loc));
    emit_addr_add(is_memory64, output_instructions);
    emit_addr_store(f1, is_memory64, output_instructions);
    output_instructions.push(Instruction::LocalGet(sret_pointer));
    output_instructions.push(Instruction::LocalGet(source.len));
    output_instructions.push(Instruction::LocalGet(split_loc));
    emit_addr_sub(is_memory64, output_instructions);
    emit_addr_store(f1 + ptr_sz, is_memory64, output_instructions);
}

/// Stores the merged `(lp, ll + rl)` claim slice directly to `[sret_ptr + f0]` on the stack
/// without round-tripping through `tmp_addr_a`/`tmp_addr_b`.
fn emit_store_merged_claim_slice(
    sret_pointer: u32,
    f0: u64,
    lp: u32,
    ll: u32,
    rl: u32,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    let ptr_sz = if is_memory64 { 8 } else { 4 };
    output_instructions.push(Instruction::LocalGet(sret_pointer));
    output_instructions.push(Instruction::LocalGet(lp));
    emit_addr_store(f0, is_memory64, output_instructions);
    output_instructions.push(Instruction::LocalGet(sret_pointer));
    output_instructions.push(Instruction::LocalGet(ll));
    output_instructions.push(Instruction::LocalGet(rl));
    emit_addr_add(is_memory64, output_instructions);
    emit_addr_store(f0 + ptr_sz, is_memory64, output_instructions);
}

pub(in crate::wasm::lower) fn emit_stride_mul(
    stride: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    if stride <= 1 {
        return;
    }
    if stride.is_power_of_two() {
        let shift = u64::from(stride.trailing_zeros());
        emit_addr_const(shift, is_memory64, output_instructions);
        output_instructions.push(if is_memory64 {
            Instruction::I64Shl
        } else {
            Instruction::I32Shl
        });
    } else {
        emit_addr_const(stride, is_memory64, output_instructions);
        output_instructions.push(if is_memory64 {
            Instruction::I64Mul
        } else {
            Instruction::I32Mul
        });
    }
}

/// Divide an unsigned address-typed byte length on the stack by `stride`,
/// eliding unit strides and using unsigned right shifts for power-of-two strides.
fn emit_stride_div_u(stride: u64, is_memory64: bool, output_instructions: &mut Vec<Instruction>) {
    if stride <= 1 {
        return;
    }
    if stride.is_power_of_two() {
        let shift = u64::from(stride.trailing_zeros());
        emit_addr_const(shift, is_memory64, output_instructions);
        output_instructions.push(if is_memory64 {
            Instruction::I64ShrU
        } else {
            Instruction::I32ShrU
        });
    } else {
        emit_addr_const(stride, is_memory64, output_instructions);
        output_instructions.push(if is_memory64 {
            Instruction::I64DivU
        } else {
            Instruction::I32DivU
        });
    }
}

/// Emit `((x & 0x00FF_00FF) rotr 8) | ((x & 0xFF00_FF00) rotl 8)` (11 Wasm ops vs 19).
fn emit_bswap32(scratch_local: u32, output_instructions: &mut Vec<Instruction>) {
    output_instructions.extend([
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
fn emit_bswap64(scratch_local: u32, output_instructions: &mut Vec<Instruction>) {
    output_instructions.extend([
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

    macro_rules! common_unhandled_ops {
        () => {
            Instruction::Unreachable
                | Instruction::Nop
                | Instruction::Block(_)
                | Instruction::Loop(_)
                | Instruction::If(_)
                | Instruction::Else
                | Instruction::End
                | Instruction::Br(_)
                | Instruction::BrIf(_)
                | Instruction::BrTable { .. }
                | Instruction::Return
                | Instruction::Call(_)
                | Instruction::CallIndirect { .. }
                | Instruction::ReturnCall(_)
                | Instruction::ReturnCallIndirect { .. }
                | Instruction::Drop
                | Instruction::Select
                | Instruction::TypedSelect(_)
                | Instruction::LocalSet(_)
                | Instruction::GlobalGet(_)
                | Instruction::GlobalSet(_)
                | Instruction::I32Load(_)
                | Instruction::I64Load(_)
                | Instruction::F32Load(_)
                | Instruction::F64Load(_)
                | Instruction::I32Load8S(_)
                | Instruction::I32Load8U(_)
                | Instruction::I32Load16S(_)
                | Instruction::I32Load16U(_)
                | Instruction::I64Load8S(_)
                | Instruction::I64Load8U(_)
                | Instruction::I64Load16S(_)
                | Instruction::I64Load16U(_)
                | Instruction::I64Load32S(_)
                | Instruction::I64Load32U(_)
                | Instruction::I32Store(_)
                | Instruction::I64Store(_)
                | Instruction::F32Store(_)
                | Instruction::F64Store(_)
                | Instruction::I32Store8(_)
                | Instruction::I32Store16(_)
                | Instruction::I64Store8(_)
                | Instruction::I64Store16(_)
                | Instruction::I64Store32(_)
                | Instruction::MemorySize(_)
                | Instruction::MemoryGrow(_)
                | Instruction::F32Const(_)
                | Instruction::F64Const(_)
                | Instruction::I32Eqz
                | Instruction::I32Eq
                | Instruction::I32Ne
                | Instruction::I32LtS
                | Instruction::I32LtU
                | Instruction::I32GtS
                | Instruction::I32GtU
                | Instruction::I32LeS
                | Instruction::I32LeU
                | Instruction::I32GeS
                | Instruction::I32GeU
                | Instruction::I64Eqz
                | Instruction::I64Eq
                | Instruction::I64Ne
                | Instruction::I64LtS
                | Instruction::I64LtU
                | Instruction::I64GtS
                | Instruction::I64GtU
                | Instruction::I64LeS
                | Instruction::I64LeU
                | Instruction::I64GeS
                | Instruction::I64GeU
                | Instruction::F32Eq
                | Instruction::F32Ne
                | Instruction::F32Lt
                | Instruction::F32Gt
                | Instruction::F32Le
                | Instruction::F32Ge
                | Instruction::F64Eq
                | Instruction::F64Ne
                | Instruction::F64Lt
                | Instruction::F64Gt
                | Instruction::F64Le
                | Instruction::F64Ge
                | Instruction::I32Clz
                | Instruction::I32Ctz
                | Instruction::I32Popcnt
                | Instruction::I32Add
                | Instruction::I32Sub
                | Instruction::I32Mul
                | Instruction::I32DivS
                | Instruction::I32DivU
                | Instruction::I32RemS
                | Instruction::I32RemU
                | Instruction::I32Xor
                | Instruction::I32Shl
                | Instruction::I32ShrS
                | Instruction::I32ShrU
                | Instruction::I64Clz
                | Instruction::I64Ctz
                | Instruction::I64Popcnt
                | Instruction::I64Add
                | Instruction::I64Sub
                | Instruction::I64Mul
                | Instruction::I64DivS
                | Instruction::I64DivU
                | Instruction::I64RemS
                | Instruction::I64RemU
                | Instruction::I64Xor
                | Instruction::I64ShrS
                | Instruction::I64Rotl
                | Instruction::F32Abs
                | Instruction::F32Neg
                | Instruction::F32Ceil
                | Instruction::F32Floor
                | Instruction::F32Trunc
                | Instruction::F32Nearest
                | Instruction::F32Sqrt
                | Instruction::F32Add
                | Instruction::F32Sub
                | Instruction::F32Mul
                | Instruction::F32Div
                | Instruction::F32Min
                | Instruction::F32Max
                | Instruction::F32Copysign
                | Instruction::F64Abs
                | Instruction::F64Neg
                | Instruction::F64Ceil
                | Instruction::F64Floor
                | Instruction::F64Trunc
                | Instruction::F64Nearest
                | Instruction::F64Sqrt
                | Instruction::F64Add
                | Instruction::F64Sub
                | Instruction::F64Mul
                | Instruction::F64Div
                | Instruction::F64Min
                | Instruction::F64Max
                | Instruction::F64Copysign
                | Instruction::I32WrapI64
                | Instruction::I32TruncF32S
                | Instruction::I32TruncF32U
                | Instruction::I32TruncF64S
                | Instruction::I32TruncF64U
                | Instruction::I64ExtendI32S
                | Instruction::I64ExtendI32U
                | Instruction::I64TruncF32S
                | Instruction::I64TruncF32U
                | Instruction::I64TruncF64S
                | Instruction::I64TruncF64U
                | Instruction::F32ConvertI32S
                | Instruction::F32ConvertI32U
                | Instruction::F32ConvertI64S
                | Instruction::F32ConvertI64U
                | Instruction::F32DemoteF64
                | Instruction::F64ConvertI32S
                | Instruction::F64ConvertI32U
                | Instruction::F64ConvertI64S
                | Instruction::F64ConvertI64U
                | Instruction::F64PromoteF32
                | Instruction::I32ReinterpretF32
                | Instruction::I64ReinterpretF64
                | Instruction::F32ReinterpretI32
                | Instruction::F64ReinterpretI64
                | Instruction::I32Extend8S
                | Instruction::I32Extend16S
                | Instruction::I64Extend8S
                | Instruction::I64Extend16S
                | Instruction::I64Extend32S
                | Instruction::I32TruncSatF32S
                | Instruction::I32TruncSatF32U
                | Instruction::I32TruncSatF64S
                | Instruction::I32TruncSatF64U
                | Instruction::I64TruncSatF32S
                | Instruction::I64TruncSatF32U
                | Instruction::I64TruncSatF64S
                | Instruction::I64TruncSatF64U
                | Instruction::MemoryInit { .. }
                | Instruction::DataDrop(_)
                | Instruction::MemoryCopy { .. }
                | Instruction::MemoryFill(_)
                | Instruction::Prefixed { .. }
        };
    }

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
                other @ common_unhandled_ops!()
                | other @ Instruction::I64Const(_)
                | other @ Instruction::I64And
                | other @ Instruction::I64Or
                | other @ Instruction::I64Shl
                | other @ Instruction::I64ShrU
                | other @ Instruction::I64Rotr => panic!("unexpected i32 op in bswap32: {other:?}"),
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
                other @ common_unhandled_ops!()
                | other @ Instruction::I32Const(_)
                | other @ Instruction::I32And
                | other @ Instruction::I32Or
                | other @ Instruction::I32Rotl
                | other @ Instruction::I32Rotr => panic!("unexpected i64 op in bswap64: {other:?}"),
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
