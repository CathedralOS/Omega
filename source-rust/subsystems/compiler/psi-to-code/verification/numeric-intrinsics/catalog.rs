// Maps a `CompilerIntrinsicExecutionIdentity` and optional boundary float
// format into a closed `NearestIeeeFloatArithmeticRealization` catalog entry.

use language_core::BuiltinFunction;
use native_intrinsics::CompilerIntrinsicExecutionIdentity;
use target_vocabulary::NearestIeeeFloatArithmeticRealization;
const fn nearest_directed_square_root(
    rounding: target_vocabulary::IeeeFloatRoundingDirection,
    format: semantic_vocabulary::IeeeFloatFormat,
) -> NearestIeeeFloatArithmeticRealization {
    nearest_arithmetic(
        target_vocabulary::IeeeFloatArithmeticOperation::DirectedSquareRoot { rounding },
        format,
    )
}

const fn nearest_directed_binary(
    operation: target_vocabulary::IeeeFloatBinaryOperation,
    rounding: target_vocabulary::IeeeFloatRoundingDirection,
    format: semantic_vocabulary::IeeeFloatFormat,
) -> NearestIeeeFloatArithmeticRealization {
    nearest_arithmetic(
        target_vocabulary::IeeeFloatArithmeticOperation::DirectedBinary {
            operation,
            rounding,
        },
        format,
    )
}

const fn nearest_arithmetic(
    operation: target_vocabulary::IeeeFloatArithmeticOperation,
    format: semantic_vocabulary::IeeeFloatFormat,
) -> NearestIeeeFloatArithmeticRealization {
    NearestIeeeFloatArithmeticRealization {
        operation,
        format,
        x86_scalar_fma: None,
    }
}

const fn nearest_directed_fma(
    rounding: target_vocabulary::IeeeFloatRoundingDirection,
    format: semantic_vocabulary::IeeeFloatFormat,
) -> NearestIeeeFloatArithmeticRealization {
    nearest_arithmetic(
        target_vocabulary::IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd { rounding },
        format,
    )
}

const fn format_bearing_builtin(
    function: BuiltinFunction,
) -> Option<NearestIeeeFloatArithmeticRealization> {
    use language_core::BuiltinFunction as Function;
    use semantic_vocabulary::IeeeFloatFormat::{Binary32, Binary64};
    use target_vocabulary::IeeeFloatArithmeticOperation as Arithmetic;
    use target_vocabulary::IeeeFloatBinaryOperation as Binary;
    use target_vocabulary::IeeeFloatRoundingDirection as Rounding;

    Some(match function {
        Function::FloatClassifyF32 => nearest_arithmetic(Arithmetic::Classify, Binary32),
        Function::FloatClassifyF64 => nearest_arithmetic(Arithmetic::Classify, Binary64),
        Function::FloatAddTowardZeroF32 => {
            nearest_directed_binary(Binary::Add, Rounding::TowardZero, Binary32)
        }
        Function::FloatAddTowardZeroF64 => {
            nearest_directed_binary(Binary::Add, Rounding::TowardZero, Binary64)
        }
        Function::FloatAddTowardPositiveF32 => {
            nearest_directed_binary(Binary::Add, Rounding::TowardPositive, Binary32)
        }
        Function::FloatAddTowardPositiveF64 => {
            nearest_directed_binary(Binary::Add, Rounding::TowardPositive, Binary64)
        }
        Function::FloatAddTowardNegativeF32 => {
            nearest_directed_binary(Binary::Add, Rounding::TowardNegative, Binary32)
        }
        Function::FloatAddTowardNegativeF64 => {
            nearest_directed_binary(Binary::Add, Rounding::TowardNegative, Binary64)
        }
        Function::FloatSubtractTowardZeroF32 => {
            nearest_directed_binary(Binary::Subtract, Rounding::TowardZero, Binary32)
        }
        Function::FloatSubtractTowardZeroF64 => {
            nearest_directed_binary(Binary::Subtract, Rounding::TowardZero, Binary64)
        }
        Function::FloatSubtractTowardPositiveF32 => {
            nearest_directed_binary(Binary::Subtract, Rounding::TowardPositive, Binary32)
        }
        Function::FloatSubtractTowardPositiveF64 => {
            nearest_directed_binary(Binary::Subtract, Rounding::TowardPositive, Binary64)
        }
        Function::FloatSubtractTowardNegativeF32 => {
            nearest_directed_binary(Binary::Subtract, Rounding::TowardNegative, Binary32)
        }
        Function::FloatSubtractTowardNegativeF64 => {
            nearest_directed_binary(Binary::Subtract, Rounding::TowardNegative, Binary64)
        }
        Function::FloatMultiplyTowardZeroF32 => {
            nearest_directed_binary(Binary::Multiply, Rounding::TowardZero, Binary32)
        }
        Function::FloatMultiplyTowardZeroF64 => {
            nearest_directed_binary(Binary::Multiply, Rounding::TowardZero, Binary64)
        }
        Function::FloatMultiplyTowardPositiveF32 => {
            nearest_directed_binary(Binary::Multiply, Rounding::TowardPositive, Binary32)
        }
        Function::FloatMultiplyTowardPositiveF64 => {
            nearest_directed_binary(Binary::Multiply, Rounding::TowardPositive, Binary64)
        }
        Function::FloatMultiplyTowardNegativeF32 => {
            nearest_directed_binary(Binary::Multiply, Rounding::TowardNegative, Binary32)
        }
        Function::FloatMultiplyTowardNegativeF64 => {
            nearest_directed_binary(Binary::Multiply, Rounding::TowardNegative, Binary64)
        }
        Function::FloatDivideTowardZeroF32 => {
            nearest_directed_binary(Binary::Divide, Rounding::TowardZero, Binary32)
        }
        Function::FloatDivideTowardZeroF64 => {
            nearest_directed_binary(Binary::Divide, Rounding::TowardZero, Binary64)
        }
        Function::FloatDivideTowardPositiveF32 => {
            nearest_directed_binary(Binary::Divide, Rounding::TowardPositive, Binary32)
        }
        Function::FloatDivideTowardPositiveF64 => {
            nearest_directed_binary(Binary::Divide, Rounding::TowardPositive, Binary64)
        }
        Function::FloatDivideTowardNegativeF32 => {
            nearest_directed_binary(Binary::Divide, Rounding::TowardNegative, Binary32)
        }
        Function::FloatDivideTowardNegativeF64 => {
            nearest_directed_binary(Binary::Divide, Rounding::TowardNegative, Binary64)
        }
        Function::FloatSqrtTowardZeroF32 => {
            nearest_directed_square_root(Rounding::TowardZero, Binary32)
        }
        Function::FloatSqrtTowardZeroF64 => {
            nearest_directed_square_root(Rounding::TowardZero, Binary64)
        }
        Function::FloatSqrtTowardPositiveF32 => {
            nearest_directed_square_root(Rounding::TowardPositive, Binary32)
        }
        Function::FloatSqrtTowardPositiveF64 => {
            nearest_directed_square_root(Rounding::TowardPositive, Binary64)
        }
        Function::FloatSqrtTowardNegativeF32 => {
            nearest_directed_square_root(Rounding::TowardNegative, Binary32)
        }
        Function::FloatSqrtTowardNegativeF64 => {
            nearest_directed_square_root(Rounding::TowardNegative, Binary64)
        }
        Function::FloatFusedMultiplyAddTowardZeroF32 => {
            nearest_directed_fma(Rounding::TowardZero, Binary32)
        }
        Function::FloatFusedMultiplyAddTowardZeroF64 => {
            nearest_directed_fma(Rounding::TowardZero, Binary64)
        }
        Function::FloatFusedMultiplyAddTowardPositiveF32 => {
            nearest_directed_fma(Rounding::TowardPositive, Binary32)
        }
        Function::FloatFusedMultiplyAddTowardPositiveF64 => {
            nearest_directed_fma(Rounding::TowardPositive, Binary64)
        }
        Function::FloatFusedMultiplyAddTowardNegativeF32 => {
            nearest_directed_fma(Rounding::TowardNegative, Binary32)
        }
        Function::FloatFusedMultiplyAddTowardNegativeF64 => {
            nearest_directed_fma(Rounding::TowardNegative, Binary64)
        }
        Function::FloatFusedMultiplyAddF32 => {
            nearest_arithmetic(Arithmetic::FusedMultiplyAdd, Binary32)
        }
        Function::FloatFusedMultiplyAddF64 => {
            nearest_arithmetic(Arithmetic::FusedMultiplyAdd, Binary64)
        }
        Function::FloatMultiplyThenAddF32 => {
            nearest_arithmetic(Arithmetic::MultiplyThenAdd, Binary32)
        }
        Function::FloatMultiplyThenAddF64 => {
            nearest_arithmetic(Arithmetic::MultiplyThenAdd, Binary64)
        }
        _ => return None,
    })
}

const fn ieee_format(
    format: numeric_literals::FloatFormat,
) -> semantic_vocabulary::IeeeFloatFormat {
    match format {
        numeric_literals::FloatFormat::F32 => semantic_vocabulary::IeeeFloatFormat::Binary32,
        numeric_literals::FloatFormat::F64 => semantic_vocabulary::IeeeFloatFormat::Binary64,
    }
}

const fn numeric_float_format(
    numeric: native_intrinsics::CompilerNumericType,
) -> Option<semantic_vocabulary::IeeeFloatFormat> {
    match numeric {
        native_intrinsics::CompilerNumericType::F32 => {
            Some(semantic_vocabulary::IeeeFloatFormat::Binary32)
        }
        native_intrinsics::CompilerNumericType::F64 => {
            Some(semantic_vocabulary::IeeeFloatFormat::Binary64)
        }
        _ => None,
    }
}

const fn exact_integer_carrier(
    numeric: native_intrinsics::CompilerNumericType,
) -> Option<target_vocabulary::IeeeFloatIntegerCarrier> {
    use target_vocabulary::IeeeFloatIntegerCarrier as Carrier;
    let native_intrinsics::CompilerNumericType::Integer(integer) = numeric else {
        return None;
    };
    // Execution admits only an exact carrier in the target operation catalog.
    match (integer.is_signed(), integer.width()) {
        (true, 8) => Some(Carrier::I8),
        (true, 16) => Some(Carrier::I16),
        (true, 32) => Some(Carrier::I32),
        (true, 64) => Some(Carrier::I64),
        (false, 8) => Some(Carrier::U8),
        (false, 16) => Some(Carrier::U16),
        (false, 32) => Some(Carrier::U32),
        (false, 64) => Some(Carrier::U64),
        _ => None,
    }
}

pub const fn catalog_realization(
    identity: CompilerIntrinsicExecutionIdentity,
    boundary_format: Option<semantic_vocabulary::IeeeFloatFormat>,
) -> Option<NearestIeeeFloatArithmeticRealization> {
    use target_vocabulary::IeeeFloatArithmeticOperation as Arithmetic;
    let (operation, format) = match identity {
        CompilerIntrinsicExecutionIdentity::PrimitiveFloatBinary { operation, format } => {
            use native_intrinsics::CompilerPrimitiveFloatBinaryOperation as Primitive;
            use semantic_vocabulary::IeeeFloatComparisonOperation as Relation;
            let operation = match operation {
                Primitive::Add => Arithmetic::Add,
                Primitive::Subtract => Arithmetic::Subtract,
                Primitive::Multiply => Arithmetic::Multiply,
                Primitive::Divide => Arithmetic::Divide,
                Primitive::Equal => Arithmetic::Compare(Relation::Equal),
                Primitive::NotEqual => Arithmetic::Compare(Relation::NotEqual),
                Primitive::Less => Arithmetic::Compare(Relation::Less),
                Primitive::LessOrEqual => Arithmetic::Compare(Relation::LessOrEqual),
                Primitive::Greater => Arithmetic::Compare(Relation::Greater),
                Primitive::GreaterOrEqual => Arithmetic::Compare(Relation::GreaterOrEqual),
            };
            (operation, ieee_format(format))
        }
        CompilerIntrinsicExecutionIdentity::BuiltinFunction(function) => {
            // Format-bearing builtins (e.g. `FloatAddTowardZeroF32`) already fix
            // their width; polymorphic builtins (`FloatMinimum`, `FloatIsNan`,
            // etc.) require `boundary_format` from the Psi boundary declaration.
            if let Some(execution) = format_bearing_builtin(function) {
                return Some(execution);
            }

            let operation = match function {
                BuiltinFunction::FloatMinimum => Arithmetic::Minimum,
                BuiltinFunction::FloatMaximum => Arithmetic::Maximum,
                BuiltinFunction::FloatSquareRoot => Arithmetic::SquareRoot,
                BuiltinFunction::FloatIsNan => Arithmetic::IsNan,
                BuiltinFunction::FloatIsInfinite => Arithmetic::IsInfinite,
                BuiltinFunction::FloatIsFinite => Arithmetic::IsFinite,
                BuiltinFunction::FloatIsNormal => Arithmetic::IsNormal,
                BuiltinFunction::FloatIsSubnormal => Arithmetic::IsSubnormal,
                _ => return None,
            };
            let Some(format) = boundary_format else {
                return None;
            };
            (operation, format)
        }
        CompilerIntrinsicExecutionIdentity::NamedFloatNegation(format) => {
            (Arithmetic::Negate, ieee_format(format))
        }
        CompilerIntrinsicExecutionIdentity::NamedFloatConversion {
            source,
            target,
            domain,
        } => {
            use numerics::arithmetic::ArithmeticDomain;
            use semantic_vocabulary::IeeeFloatFormat::{Binary32, Binary64};
            use target_vocabulary::IeeeFloatToIntegerDomain;
            match (
                numeric_float_format(source),
                numeric_float_format(target),
                domain,
            ) {
                (Some(Binary32), Some(Binary64), ArithmeticDomain::Exact) => {
                    (Arithmetic::ConvertFormat, Binary64)
                }
                (Some(Binary64), Some(Binary32), ArithmeticDomain::Exact) => {
                    (Arithmetic::ConvertFormat, Binary32)
                }
                (None, Some(format), ArithmeticDomain::Exact) => {
                    let Some(carrier) = exact_integer_carrier(source) else {
                        return None;
                    };
                    (Arithmetic::FromInteger(carrier), format)
                }
                (
                    Some(format),
                    None,
                    ArithmeticDomain::Exact
                    | ArithmeticDomain::Saturating
                    | ArithmeticDomain::Trapping,
                ) => {
                    let Some(target) = exact_integer_carrier(target) else {
                        return None;
                    };
                    let domain = match domain {
                        ArithmeticDomain::Exact => IeeeFloatToIntegerDomain::Exact,
                        ArithmeticDomain::Saturating => IeeeFloatToIntegerDomain::Saturating,
                        ArithmeticDomain::Trapping => IeeeFloatToIntegerDomain::Trapping,
                        _ => return None,
                    };
                    (Arithmetic::TruncateToInteger { target, domain }, format)
                }
                _ => return None,
            }
        }
        _ => return None,
    };
    Some(NearestIeeeFloatArithmeticRealization {
        operation,
        format,
        x86_scalar_fma: None,
    })
}
