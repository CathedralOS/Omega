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

const fn with_boundary_format(
    operation: target_vocabulary::IeeeFloatArithmeticOperation,
    boundary_format: Option<semantic_vocabulary::IeeeFloatFormat>,
) -> Option<NearestIeeeFloatArithmeticRealization> {
    let Some(format) = boundary_format else {
        return None;
    };
    Some(nearest_arithmetic(operation, format))
}

const fn builtin_realization(
    function: BuiltinFunction,
    boundary_format: Option<semantic_vocabulary::IeeeFloatFormat>,
) -> Option<NearestIeeeFloatArithmeticRealization> {
    use language_core::BuiltinFunction as Function;
    use semantic_vocabulary::IeeeFloatFormat::{Binary32, Binary64};
    use target_vocabulary::IeeeFloatArithmeticOperation as Arithmetic;
    use target_vocabulary::IeeeFloatBinaryOperation as Binary;
    use target_vocabulary::IeeeFloatRoundingDirection as Rounding;

    // Format-bearing builtins (e.g. `FloatAddTowardZeroF32`) already fix
    // their width; polymorphic builtins (`FloatMinimum`, `FloatIsNan`,
    // etc.) require `boundary_format` from the Psi boundary declaration.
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
        Function::FloatMinimum => {
            return with_boundary_format(Arithmetic::Minimum, boundary_format);
        }
        Function::FloatMaximum => {
            return with_boundary_format(Arithmetic::Maximum, boundary_format);
        }
        Function::FloatSquareRoot => {
            return with_boundary_format(Arithmetic::SquareRoot, boundary_format);
        }
        Function::FloatIsNan => return with_boundary_format(Arithmetic::IsNan, boundary_format),
        Function::FloatIsInfinite => {
            return with_boundary_format(Arithmetic::IsInfinite, boundary_format);
        }
        Function::FloatIsFinite => {
            return with_boundary_format(Arithmetic::IsFinite, boundary_format);
        }
        Function::FloatIsNormal => {
            return with_boundary_format(Arithmetic::IsNormal, boundary_format);
        }
        Function::FloatIsSubnormal => {
            return with_boundary_format(Arithmetic::IsSubnormal, boundary_format);
        }
        // Non-float and host/privileged builtins are not admitted here.
        Function::AsmHlt
        | Function::AsmPortOut
        | Function::AsmPortIn
        | Function::AsmLoadFence
        | Function::AsmStoreFence
        | Function::AsmFullFence
        | Function::AsmAarch64LoadFence
        | Function::AsmAarch64StoreFence
        | Function::AsmAarch64FullFence
        | Function::AsmDisableInterrupts
        | Function::AsmEnableInterrupts
        | Function::AsmSnapshotFlags
        | Function::AsmRestoreFlags
        | Function::AsmReadMsr
        | Function::AsmWriteMsr
        | Function::AsmReadCr0
        | Function::AsmReadCr2
        | Function::AsmReadCr3
        | Function::AsmReadCr4
        | Function::AsmWriteCr0
        | Function::AsmWriteCr3
        | Function::AsmWriteCr4
        | Function::AsmSerialize
        | Function::AsmInstructionSyncBarrier
        | Function::AsmSpinPause
        | Function::AsmYieldHint
        | Function::AsmNop
        | Function::AsmWaitForEvent
        | Function::AsmWaitForInterrupt
        | Function::AsmSendEvent
        | Function::AsmSendEventLocal
        | Function::AsmWriteBackInvalidate
        | Function::AsmInvalidate
        | Function::AsmWriteBackNoInvalidate
        | Function::AsmReadSctlrEl1
        | Function::AsmReadTcrEl1
        | Function::AsmReadTtbr0El1
        | Function::AsmReadTtbr1El1
        | Function::AsmReadMairEl1
        | Function::AsmReadVbarEl1
        | Function::AsmReadTpidrEl1
        | Function::AsmReadEsrEl1
        | Function::AsmReadFarEl1
        | Function::AsmWriteSctlrEl1
        | Function::AsmWriteTcrEl1
        | Function::AsmWriteTtbr0El1
        | Function::AsmWriteTtbr1El1
        | Function::AsmWriteMairEl1
        | Function::AsmWriteVbarEl1
        | Function::AsmWriteTpidrEl1
        | Function::ContentOld
        | Function::ContentSeparate
        | Function::IntegerEmbed
        | Function::AsmStoreGdtr
        | Function::AsmLoadGdtr
        | Function::AddressOf
        | Function::CodeLayout
        | Function::QuotientLift
        | Function::QuotientDefine
        | Function::LevelMaximum
        | Function::LevelSuccessor
        | Function::MeasureRemainder
        | Function::AsmInterruptReturn
        | Function::AsmSystemReturn
        | Function::AsmFxSave64
        | Function::AsmFxRstor64
        | Function::AsmSwapGs
        | Function::AsmSoftwareInterrupt
        | Function::AsmPortIn16
        | Function::AsmPortOut16
        | Function::AsmPortIn32
        | Function::AsmPortOut32
        | Function::AsmReadTsc
        | Function::CpuPause
        | Function::PrefetchReadT0
        | Function::PrefetchReadNta => return None,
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
        native_intrinsics::CompilerNumericType::Integer(_) => None,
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
            return builtin_realization(function, boundary_format);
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
                        ArithmeticDomain::Wrapping => return None,
                    };
                    (Arithmetic::TruncateToInteger { target, domain }, format)
                }
                _ => return None,
            }
        }
        // Non-float compiler intrinsics require separate host or physical admission.
        CompilerIntrinsicExecutionIdentity::FixedActivation(_)
        | CompilerIntrinsicExecutionIdentity::StaticInterrupt(_)
        | CompilerIntrinsicExecutionIdentity::HostedExitProcessI32
        | CompilerIntrinsicExecutionIdentity::TaskRegisterActivate
        | CompilerIntrinsicExecutionIdentity::TaskRegisterRead
        | CompilerIntrinsicExecutionIdentity::SegmentReload(_)
        | CompilerIntrinsicExecutionIdentity::SegmentRead(_)
        | CompilerIntrinsicExecutionIdentity::HostedWriteByteI32
        | CompilerIntrinsicExecutionIdentity::ProgramImageRetainedSuffixStart
        | CompilerIntrinsicExecutionIdentity::WasmMemoryGrow
        | CompilerIntrinsicExecutionIdentity::WasmAtomicWait32
        | CompilerIntrinsicExecutionIdentity::WasmAtomicWait64
        | CompilerIntrinsicExecutionIdentity::WasmAtomicNotify
        | CompilerIntrinsicExecutionIdentity::AlphaConsoleReadByte
        | CompilerIntrinsicExecutionIdentity::AlphaConsoleWriteByte
        | CompilerIntrinsicExecutionIdentity::ProgramStorageEntry
        | CompilerIntrinsicExecutionIdentity::AccessLifecycle(_)
        | CompilerIntrinsicExecutionIdentity::EmptyRunRelease
        | CompilerIntrinsicExecutionIdentity::RunPartition(_)
        | CompilerIntrinsicExecutionIdentity::RunSlice(_)
        | CompilerIntrinsicExecutionIdentity::ByteRun(_)
        | CompilerIntrinsicExecutionIdentity::ZeroedRun
        | CompilerIntrinsicExecutionIdentity::CoreResident(_)
        | CompilerIntrinsicExecutionIdentity::CoreResidentPinnedFieldMut
        | CompilerIntrinsicExecutionIdentity::CoreEach(_)
        | CompilerIntrinsicExecutionIdentity::AccessorScalarAccess { .. }
        | CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison { .. } => return None,
    };
    Some(NearestIeeeFloatArithmeticRealization {
        operation,
        format,
        x86_scalar_fma: None,
    })
}
