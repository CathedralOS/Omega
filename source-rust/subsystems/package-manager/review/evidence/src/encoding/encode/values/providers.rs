// Provider review rows and shared receipt-free policy children.

use crate::encoding::PackageReviewEncodingError;
use crate::encoding::encode::declarations::encode_type_identity;
use crate::encoding::encode::encoder::Encoder;
use crate::encoding::intrinsic_tags::IntrinsicTag;
use crate::record::{PackageReviewBoundaryApplication, PackageReviewCompilerIntrinsicExecution};
use numerics::arithmetic::ArithmeticDomain;
use terminal_psi::TerminalAccessLifecycleOperation;

// Canonical encoding for boundary application arguments across type and evaluated constant binders.

pub(in crate::encoding::encode) fn encode_boundary_application(
    encoder: &mut Encoder,
    application: &PackageReviewBoundaryApplication,
) -> Result<(), PackageReviewEncodingError> {
    match application {
        PackageReviewBoundaryApplication::Empty => encoder.tag("empty", 0),
        PackageReviewBoundaryApplication::Exact(arguments) => {
            encoder.tag("exact", 1);
            encoder.field("arguments", |encoder| {
                encoder.sequence(arguments, |encoder, argument| {
                    encoder.field("argument", |encoder| {
                        match argument {
                            crate::record::PackageReviewBoundaryApplicationArgument::Type {
                                binder_ordinal,
                                type_identity,
                            } => {
                                encoder.tag("type", 0);
                                encoder.u32_field("binder_ordinal", *binder_ordinal)?;
                                encoder.field_by(
                                    "type_identity",
                                    type_identity,
                                    encode_type_identity,
                                )?;
                            }
                            crate::record::PackageReviewBoundaryApplicationArgument::Const {
                                binder_ordinal,
                                declared_carrier,
                                value_type,
                                value_encoding,
                            } => {
                                encoder.tag("const", 1);
                                encoder.u32_field("binder_ordinal", *binder_ordinal)?;
                                encoder.field_by(
                                    "declared_carrier",
                                    declared_carrier,
                                    encode_type_identity,
                                )?;
                                encoder
                                    .field("value_type", |encoder| encoder.string(value_type))?;
                                encoder.string_field("value_encoding", value_encoding)?;
                            }
                        };
                        Ok(())
                    })?;
                    Ok(())
                })
            })?;
        }
    }
    Ok(())
}

// Canonical encoding for carry policies across suspension, CPU, host-thread, and address axes.

pub(crate) fn encode_carry_policy(encoder: &mut Encoder, policy: language_core::CarryPolicy) {
    let _ = encoder.field("suspension", |encoder| {
        match policy.suspension {
            language_core::CarrySuspension::Forbidden => encoder.tag("forbidden", 0),
            language_core::CarrySuspension::Allowed => encoder.tag("allowed", 1),
        };
        Ok(())
    });
    let _ = encoder.field("cpu", |encoder| {
        match policy.cpu {
            language_core::CarryCpu::Origin => encoder.tag("origin", 0),
            language_core::CarryCpu::Any => encoder.tag("any", 1),
        };
        Ok(())
    });
    let _ = encoder.field("host_thread", |encoder| {
        match policy.host_thread {
            language_core::CarryHostThread::Origin => encoder.tag("origin", 0),
            language_core::CarryHostThread::Any => encoder.tag("any", 1),
        };
        Ok(())
    });
    let _ = encoder.field("address", |encoder| {
        match policy.address {
            language_core::CarryAddress::Stable => encoder.tag("stable", 0),
            language_core::CarryAddress::Movable => encoder.tag("movable", 1),
        };
        Ok(())
    });
}

// Canonical encoding for compiler intrinsic executions and primitive numeric/float operations.

pub(crate) fn encode_compiler_intrinsic_execution(
    encoder: &mut Encoder,
    execution: &PackageReviewCompilerIntrinsicExecution,
) -> Result<(), PackageReviewEncodingError> {
    let tag = IntrinsicTag::of(execution);
    encoder.tag(tag.label(), tag as u8);
    match execution {
        PackageReviewCompilerIntrinsicExecution::EmptyRunRelease
        | PackageReviewCompilerIntrinsicExecution::TaskRegisterActivate
        | PackageReviewCompilerIntrinsicExecution::TaskRegisterRead
        | PackageReviewCompilerIntrinsicExecution::ProgramStorageEntry
        | PackageReviewCompilerIntrinsicExecution::ProgramImageRetainedSuffixStart
        | PackageReviewCompilerIntrinsicExecution::HostedExitProcessI32
        | PackageReviewCompilerIntrinsicExecution::HostedWriteByteI32
        | PackageReviewCompilerIntrinsicExecution::HostedReadByte => {}
        PackageReviewCompilerIntrinsicExecution::StaticInterrupt(operation) => {
            encoder.field("operation", |encoder| {
                use language_core::static_interrupts::StaticInterruptOperation;
                encoder.tag(
                    match operation {
                        StaticInterruptOperation::Install => "install",
                        StaticInterruptOperation::Context => "context",
                        StaticInterruptOperation::BeginCompletion => "begin_completion",
                        StaticInterruptOperation::FinishCompletion => "finish_completion",
                        StaticInterruptOperation::ArrivalFrame => "arrival_frame",
                    },
                    operation.code(),
                );
                Ok(())
            })?;
        }
        PackageReviewCompilerIntrinsicExecution::SegmentReload(kind) => {
            encoder.field("kind", |encoder| {
                encoder.tag(
                    match kind {
                        terminal_psi::SegmentReload::Code => "code",
                        terminal_psi::SegmentReload::Data => "data",
                    },
                    kind.code(),
                );
                Ok(())
            })?;
        }
        PackageReviewCompilerIntrinsicExecution::SegmentRead(register) => {
            encoder.field("register", |encoder| {
                encoder.tag(
                    match register {
                        terminal_psi::SegmentRegister::Code => "cs",
                        terminal_psi::SegmentRegister::Data => "ds",
                        terminal_psi::SegmentRegister::Extra => "es",
                        terminal_psi::SegmentRegister::Stack => "ss",
                        terminal_psi::SegmentRegister::Fs => "fs",
                        terminal_psi::SegmentRegister::Gs => "gs",
                    },
                    register.code(),
                );
                Ok(())
            })?;
        }
        PackageReviewCompilerIntrinsicExecution::AccessLifecycle(operation) => {
            encoder.field("operation", |encoder| {
                match operation {
                    TerminalAccessLifecycleOperation::Initialize => encoder.tag("initialize", 0),
                    TerminalAccessLifecycleOperation::MoveOut => encoder.tag("move_out", 1),
                    TerminalAccessLifecycleOperation::View => encoder.tag("view", 2),
                    TerminalAccessLifecycleOperation::Relocate => encoder.tag("relocate", 3),
                }
                Ok(())
            })?;
        }
        PackageReviewCompilerIntrinsicExecution::AccessorScalarAccess {
            contract,
            placement_commitment,
            access_slot,
            operation,
        } => {
            encoder.fixed_bytes_field("contract", contract)?;
            encoder.fixed_bytes_field("placement_commitment", placement_commitment)?;
            encoder.u32_field("access_slot", *access_slot)?;
            encoder.field("operation", |encoder| {
                match operation {
                    native_intrinsics::CompilerAccessorScalarOperation::Read => {
                        encoder.tag("read", 0)
                    }
                    native_intrinsics::CompilerAccessorScalarOperation::Take => {
                        encoder.tag("take", 1)
                    }
                    native_intrinsics::CompilerAccessorScalarOperation::Write => {
                        encoder.tag("write", 2)
                    }
                    native_intrinsics::CompilerAccessorScalarOperation::Swap => {
                        encoder.tag("swap", 3)
                    }
                }
                Ok(())
            })?;
        }
        PackageReviewCompilerIntrinsicExecution::BuiltinFunction(function) => {
            encoder.field("ordinal", |encoder| {
                encoder.u16(u16::try_from(function.ordinal()).map_err(|_| {
                    PackageReviewEncodingError::new(
                        "compiler builtin-function ordinal exceeds the portable encoding range",
                    )
                })?);
                Ok(())
            })?;
        }
        PackageReviewCompilerIntrinsicExecution::PrimitiveFloatBinary { operation, format } => {
            encoder.field_by(
                "operation",
                *operation,
                encode_primitive_float_binary_operation,
            )?;
            encoder.field_by("format", *format, encode_float_format)?;
        }
        PackageReviewCompilerIntrinsicExecution::PrimitiveIntegerComparison {
            operation,
            integer_type,
        } => {
            encoder.field_by(
                "operation",
                *operation,
                encode_primitive_integer_comparison_operation,
            )?;
            encoder.field_by("integer_type", *integer_type, encode_compiler_numeric_type)?;
        }
        PackageReviewCompilerIntrinsicExecution::NamedFloatNegation(format) => {
            encoder.field_by("format", *format, encode_float_format)?;
        }
        PackageReviewCompilerIntrinsicExecution::NamedFloatConversion {
            source,
            target,
            domain,
        } => {
            encoder.field_by("source", *source, encode_compiler_numeric_type)?;
            encoder.field_by("target", *target, encode_compiler_numeric_type)?;
            encoder.field_by("domain", *domain, encode_compiler_arithmetic_domain)?;
        }
    }
    Ok(())
}

pub(in crate::encoding::encode::values::providers) fn encode_primitive_float_binary_operation(
    encoder: &mut Encoder,
    operation: native_intrinsics::CompilerPrimitiveFloatBinaryOperation,
) {
    use native_intrinsics::CompilerPrimitiveFloatBinaryOperation;

    match operation {
        CompilerPrimitiveFloatBinaryOperation::Add => encoder.tag("add", 0),
        CompilerPrimitiveFloatBinaryOperation::Subtract => encoder.tag("subtract", 1),
        CompilerPrimitiveFloatBinaryOperation::Multiply => encoder.tag("multiply", 2),
        CompilerPrimitiveFloatBinaryOperation::Divide => encoder.tag("divide", 3),
        CompilerPrimitiveFloatBinaryOperation::Equal => encoder.tag("equal", 4),
        CompilerPrimitiveFloatBinaryOperation::NotEqual => encoder.tag("not_equal", 5),
        CompilerPrimitiveFloatBinaryOperation::Less => encoder.tag("less", 6),
        CompilerPrimitiveFloatBinaryOperation::LessOrEqual => encoder.tag("less_or_equal", 7),
        CompilerPrimitiveFloatBinaryOperation::Greater => encoder.tag("greater", 8),
        CompilerPrimitiveFloatBinaryOperation::GreaterOrEqual => encoder.tag("greater_or_equal", 9),
    };
}

pub(in crate::encoding::encode::values::providers) fn encode_primitive_integer_comparison_operation(
    encoder: &mut Encoder,
    operation: native_intrinsics::CompilerPrimitiveIntegerComparisonOperation,
) {
    use native_intrinsics::CompilerPrimitiveIntegerComparisonOperation;

    match operation {
        CompilerPrimitiveIntegerComparisonOperation::Equal => encoder.tag("equal", 0),
        CompilerPrimitiveIntegerComparisonOperation::NotEqual => encoder.tag("not_equal", 1),
        CompilerPrimitiveIntegerComparisonOperation::Less => encoder.tag("less", 2),
        CompilerPrimitiveIntegerComparisonOperation::LessOrEqual => encoder.tag("less_or_equal", 3),
        CompilerPrimitiveIntegerComparisonOperation::Greater => encoder.tag("greater", 4),
        CompilerPrimitiveIntegerComparisonOperation::GreaterOrEqual => {
            encoder.tag("greater_or_equal", 5)
        }
    };
}

pub(in crate::encoding::encode::values::providers) fn encode_float_format(
    encoder: &mut Encoder,
    format: numeric_literals::FloatFormat,
) {
    match format {
        numeric_literals::FloatFormat::F32 => encoder.tag("f32", 0),
        numeric_literals::FloatFormat::F64 => encoder.tag("f64", 1),
    };
}

pub(in crate::encoding::encode::values::providers) fn encode_compiler_numeric_type(
    encoder: &mut Encoder,
    numeric_type: native_intrinsics::CompilerNumericType,
) {
    encoder.fixed_bytes(&numeric_type.canonical_encoding());
}

pub(in crate::encoding::encode::values::providers) fn encode_compiler_arithmetic_domain(
    encoder: &mut Encoder,
    domain: ArithmeticDomain,
) {
    use numerics::arithmetic::ArithmeticDomain;

    match domain {
        ArithmeticDomain::Exact => encoder.tag("exact", 0),
        ArithmeticDomain::Wrapping => encoder.tag("wrapping", 1),
        ArithmeticDomain::Saturating => encoder.tag("saturating", 2),
        ArithmeticDomain::Trapping => encoder.tag("trapping", 3),
    };
}
