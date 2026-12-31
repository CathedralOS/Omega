#![deny(clippy::wildcard_enum_match_arm)]
// Result-aware interpreter adapter for IEEE-754 arithmetic, integer
// conversions, and float classification over demanded Psi boundary imports.
//
// `NumericImport::for_import` validates a demanded `BoundaryMachineDeclaration`
// against a `NearestIeeeFloatArithmeticRealization`—checking either the scalar
// signature or, for `Classify`, the 5-case `FloatClass` sum layout—and
// `bind_numeric_import_slot` installs it onto a `TerminalInstance`. At
// dispatch time, `handle_effect` re-checks operand types and integer
// ranges, then evaluates through `numerics::float_semantics::FloatSemantics`
// under the call's `FloatEvaluation` policy (`CompileTime` vs. `Runtime`),
// returning scalar results, a `TerminalAggregateValue` for `Classify`, or
// `CrashCause::Trap` for out-of-range trapping integer truncations. The same
// adapter serves Build scalar applications and installed host imports.

// Scope boundary: only pure, normal-return, scalar-input IEEE-754 operations
// and classification are accepted. Structural parameters, non-normal
// completions, and mismatched signatures are rejected at binding time.

// Why `Negate` splits on `FloatEvaluation`: at runtime we flip the IEEE sign
// bit directly (`bits ^ (1 << 31)` / `bits ^ (1 << 63)`) so concrete NaN
// payloads match native sign-bit hardware behavior, whereas at compile time we
// route through `FloatSemantics::negate` so NaNs remain `UndeterminedNaN`
// instead of committing to a target-specific payload bit pattern.
#![forbid(unsafe_code)]

use bignum::BigInt;
use numerics::float_semantics::FloatClass;
use numerics::float_semantics::{FloatFormat, FloatMeaning, FloatSemantics};
use numerics::integer_carrier::{FixedInteger, IntegerSign};
use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue, IntegerValue, ScalarType};
use target_vocabulary::{
    IeeeFloatArithmeticOperation, IeeeFloatBinaryOperation, IeeeFloatRoundingDirection,
    IeeeFloatToIntegerDomain, NearestIeeeFloatArithmeticRealization,
};
use terminal_interpreter::float_result_policy::{FloatEvaluation, operand_meaning};
use terminal_interpreter::{
    TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
    TerminalImportAdapter, TerminalImportSignature, TerminalScalarValue,
};
use terminal_psi::{BoundaryCompletion, BoundaryMachineDeclaration, CrashCause};

/// An instance can refuse the declared numeric contract or the binding itself.
#[derive(Debug)]
pub enum NumericImportError {
    InvalidProvision(&'static str),
    Binding(terminal_interpreter::TerminalBindingRejection),
}

/// Bind a selected numeric operation to a demanded slot on an interpreter instance.
pub fn bind_numeric_import_slot(
    instance: &mut terminal_interpreter::TerminalInstance<'_, '_>,
    slot: semantic_vocabulary::BoundaryMachineId,
    realization: NearestIeeeFloatArithmeticRealization,
) -> Result<(), NumericImportError> {
    let adapter = NumericImport::for_import(instance.program(), instance.import(slot), realization)
        .map_err(NumericImportError::InvalidProvision)?;
    instance
        .bind_import(slot, adapter)
        .map_err(NumericImportError::Binding)
}

/// A result-aware interpreter adapter checked against a scalar or classification signature.
pub struct NumericImport {
    boundary: semantic_vocabulary::BoundaryMachineId,
    signature: TerminalImportSignature, // Validated boundary signature enforced on every dispatch.
    realization: NearestIeeeFloatArithmeticRealization, // Selected IEEE format and operation to execute.
    classification: Option<ClassificationResult>, // Populated only for `IeeeFloatArithmeticOperation::Classify`.
}

struct ClassificationResult {
    structural_type: semantic_vocabulary::StructuralTypeId, // Sum type matching `conventional_float_class_layout`.
    cases: [semantic_vocabulary::StructuralCaseId; 5], // Ordered [NaN, Infinity, Normal, Subnormal, Zero].
    fields: [semantic_vocabulary::StructuralFieldId; 4], // Sign-bool field for cases 1..=4, indexed by `ordinal - 1`.
}

impl NumericImport {
    /// Prepare the adapter for a demanded declaration on an instance or component.
    pub fn for_import(
        program: &terminal_interpreter::TerminalProgram,
        declaration: Option<&BoundaryMachineDeclaration>,
        realization: NearestIeeeFloatArithmeticRealization,
    ) -> Result<Self, &'static str> {
        let declaration = declaration.ok_or("numeric host provision names no demanded import")?;
        let signature = TerminalImportSignature::from(declaration);
        let classification = if realization.operation == IeeeFloatArithmeticOperation::Classify {
            let terminal_psi::BoundaryMachineResult::Structural(result) = &signature.result else {
                return Err("classification result is not structural");
            };
            let declaration = program
                .structural_type(result.structural_type)
                .ok_or("classification result type is absent")?;
            if target_vocabulary::conventional_float_class_layout(declaration).is_none()
                || result.multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted
                || !result.qualifications.is_empty()
                || !result.projected_qualifications.is_empty()
                || signature.scalar_parameters != [ScalarType::IeeeFloat(realization.format)]
            {
                return Err("numeric classification result does not match the expected sum type");
            }
            let terminal_psi::StructuralTypeShape::Sum { cases } = &declaration.shape else {
                unreachable!("validated sum");
            };
            Some(ClassificationResult {
                structural_type: result.structural_type,
                cases: std::array::from_fn(|index| cases[index].id),
                fields: std::array::from_fn(|index| cases[index + 1].fields[0].id),
            })
        } else {
            if !signature.result.scalar().is_some_and(|result| {
                realization.signature_matches(&signature.scalar_parameters, result)
            }) {
                return Err("numeric operation does not match the expected scalar signature");
            }
            None
        };
        if signature.completion != BoundaryCompletion::NormalReturn
            || !signature.structural_parameters.is_empty()
        {
            return Err("numeric operation does not match the expected signature");
        }
        Ok(Self {
            boundary: declaration.id,
            signature,
            realization,
            classification,
        })
    }

    fn validate_call_header(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        result: &terminal_psi::BoundaryMachineResult,
        structural_arguments: &[terminal_interpreter::TerminalStructuralValue],
        byte_sequence_arguments: &[Option<Vec<u8>>],
    ) -> Result<(), TerminalEffectRejection> {
        if boundary != self.boundary
            || *result != self.signature.result
            || !structural_arguments.is_empty()
            || !byte_sequence_arguments.is_empty()
        {
            return Err(rejected("numeric operands differ from the bound contract"));
        }
        Ok(())
    }
}

impl TerminalImportAdapter for NumericImport {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    // Safe Rust over copied values and invocation-private state.
    fn serves_contained_execution(&self) -> bool {
        true
    }
}

impl TerminalEffectHandler for NumericImport {
    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        memory.require_empty()?;
        let TerminalEffect::BoundaryCall {
            float_evaluation,
            site,
            arguments,
            structural_arguments,
            byte_sequence_arguments,
            result,
            ..
        } = effect
        else {
            return Err(rejected("numeric import received a non-boundary effect"));
        };
        self.validate_call_header(
            site.boundary,
            result,
            structural_arguments,
            byte_sequence_arguments,
        )?;
        let arguments = arguments.as_slice();
        if arguments.len() != self.signature.scalar_parameters.len()
            || !arguments
                .iter()
                .zip(&self.signature.scalar_parameters)
                .all(|(value, expected)| scalar_argument_admitted(value, *expected))
        {
            return Err(rejected("numeric operands differ from the bound contract"));
        }
        if let Some(classification) = &self.classification {
            let [value] = arguments else {
                return Err(rejected("classification requires one floating operand"));
            };
            let meaning = operand_meaning(value.clone())
                .map_err(|_| rejected("classification requires a floating operand"))?;
            let format = match self.realization.format {
                IeeeFloatFormat::Binary32 => FloatFormat::BINARY32,
                IeeeFloatFormat::Binary64 => FloatFormat::BINARY64,
            };
            let (ordinal, sign) = match FloatSemantics::classify(format, &meaning) {
                FloatClass::NaN => (0, None),
                FloatClass::Infinity { negative } => (1, Some(negative)),
                FloatClass::Normal { negative } => (2, Some(negative)),
                FloatClass::Subnormal { negative } => (3, Some(negative)),
                FloatClass::Zero { negative } => (4, Some(negative)),
            };
            return Ok(TerminalEffectResult::Aggregate(
                terminal_interpreter::TerminalAggregateValue::from_scalars(
                    classification.structural_type,
                    Some(classification.cases[ordinal]),
                    sign.map(|negative| {
                        vec![(
                            vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                                classification.fields[ordinal - 1],
                            )],
                            TerminalScalarValue::BooleanBits(
                                negative,
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ),
                        )]
                    })
                    .unwrap_or_default(),
                ),
            ));
        }
        let result = evaluate(*float_evaluation, self.realization, arguments)?;
        if let TerminalEffectResult::Scalar(ref value) = result
            && Some(value.scalar_type()) != self.signature.result.scalar()
        {
            return Err(rejected("numeric result differs from the bound contract"));
        }
        Ok(result)
    }
}

fn scalar_argument_admitted(value: &TerminalScalarValue, expected: ScalarType) -> bool {
    value.scalar_type() == expected
        && match value {
            TerminalScalarValue::Integer { scalar_type, value } => scalar_type.admits(*value),
            TerminalScalarValue::WideInteger { scalar_type, value } => {
                scalar_type.admits_big(value)
            }
            TerminalScalarValue::BooleanBits(_, _)
            | TerminalScalarValue::IeeeFloat(_)
            | TerminalScalarValue::UndeterminedNaN(_) => true,
            TerminalScalarValue::UnsizedBoolean(_)
            | TerminalScalarValue::HostAddress { .. }
            | TerminalScalarValue::Callable { .. } => false,
        }
}

fn evaluate(
    evaluation: FloatEvaluation,
    realization: NearestIeeeFloatArithmeticRealization,
    arguments: &[TerminalScalarValue],
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    use IeeeFloatArithmeticOperation as Operation;

    let format = match realization.format {
        IeeeFloatFormat::Binary32 => FloatFormat::BINARY32,
        IeeeFloatFormat::Binary64 => FloatFormat::BINARY64,
    };
    let scalar = |value| TerminalEffectResult::Scalar(value);
    if let Operation::FromInteger(_) = realization.operation {
        let [TerminalScalarValue::Integer { value, .. }] = arguments else {
            return Err(rejected(
                "integer-to-float import requires its integer operand",
            ));
        };
        let integer = match value {
            IntegerValue::Signed(value) => BigInt::from_i128(*value),
            IntegerValue::Unsigned(value) => BigInt::from_u128(*value),
        };
        return Ok(scalar(evaluation.arithmetic_result(
            realization.format,
            &FloatSemantics::from_integer(format, &integer),
        )));
    }
    if realization.operation == Operation::Negate && evaluation != FloatEvaluation::CompileTime {
        let [arg] = arguments else {
            return Err(rejected("negation requires one floating operand"));
        };
        let result = match *arg {
            TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(bits)) => {
                TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(bits ^ (1 << 31)))
            }
            TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(bits)) => {
                TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(bits ^ (1 << 63)))
            }
            TerminalScalarValue::UndeterminedNaN(format) => {
                TerminalScalarValue::UndeterminedNaN(format)
            }
            TerminalScalarValue::UnsizedBoolean(_)
            | TerminalScalarValue::BooleanBits(_, _)
            | TerminalScalarValue::Integer { .. }
            | TerminalScalarValue::WideInteger { .. }
            | TerminalScalarValue::Callable { .. }
            | TerminalScalarValue::HostAddress { .. } => {
                return Err(rejected("negation requires a floating operand"));
            }
        };
        return Ok(scalar(result));
    }
    let decode = |index: usize| -> Result<FloatMeaning, TerminalEffectRejection> {
        let value = arguments
            .get(index)
            .ok_or_else(|| rejected("float import missing required floating operand"))?;
        operand_meaning(value.clone())
            .map_err(|_| rejected("float import requires floating operands"))
    };
    let first = decode(0)?;
    let meaning =
        match realization.operation {
            Operation::FromInteger(_) => {
                return Err(rejected("integer conversion received floating operands"));
            }
            Operation::Negate => {
                // Compile-time negation guarantees the negated meaning. A native sign-bit
                // operation does not add a portable payload guarantee.
                FloatSemantics::negate(format, &first)
            }
            Operation::Minimum | Operation::Maximum => {
                let second = decode(1)?;
                let take_first = if realization.operation == Operation::Minimum {
                    FloatSemantics::less(&first, &second)
                } else {
                    FloatSemantics::greater(&first, &second)
                };
                return Ok(scalar(arguments[if take_first { 0 } else { 1 }].clone()));
            }
            Operation::Classify => {
                return Err(rejected(
                    "structural classification entered scalar evaluation",
                ));
            }
            Operation::IsNan => {
                return Ok(scalar(TerminalScalarValue::BooleanBits(
                    first.is_nan(),
                    semantic_vocabulary::BooleanWidth::BYTE,
                )));
            }
            Operation::IsFinite => {
                return Ok(scalar(TerminalScalarValue::BooleanBits(
                    first.is_finite(),
                    semantic_vocabulary::BooleanWidth::BYTE,
                )));
            }
            Operation::IsNormal => {
                return Ok(scalar(TerminalScalarValue::BooleanBits(
                    FloatSemantics::is_normal(format, &first),
                    semantic_vocabulary::BooleanWidth::BYTE,
                )));
            }
            Operation::IsSubnormal => {
                return Ok(scalar(TerminalScalarValue::BooleanBits(
                    FloatSemantics::is_subnormal(format, &first),
                    semantic_vocabulary::BooleanWidth::BYTE,
                )));
            }
            Operation::IsInfinite => {
                return Ok(scalar(TerminalScalarValue::BooleanBits(
                    first.is_infinite(),
                    semantic_vocabulary::BooleanWidth::BYTE,
                )));
            }
            Operation::TruncateToInteger { target, domain } => {
                let target_type = target.integer_type();
                let integer_format = FixedInteger::new(
                    if target.is_signed() {
                        IntegerSign::Signed
                    } else {
                        IntegerSign::Unsigned
                    },
                    u64::from(target.bits()),
                )
                .ok_or_else(|| rejected("numeric conversion target has zero width"))?;
                let integer = match domain {
                    IeeeFloatToIntegerDomain::Saturating => {
                        FloatSemantics::to_integer_saturating(&first, integer_format, 64).map_err(
                            |error| {
                                TerminalEffectRejection::new(format!(
                                    "native conversion endpoint refused: {error:?}"
                                ))
                            },
                        )?
                    }
                    IeeeFloatToIntegerDomain::Exact => {
                        FloatSemantics::to_integer_exact(&first, integer_format).map_err(|_| {
                            rejected("exact float conversion violated its admitted precondition")
                        })?
                    }
                    IeeeFloatToIntegerDomain::Trapping => {
                        match FloatSemantics::to_integer_trapping(&first, integer_format) {
                            Ok(integer) => integer,
                            Err(_) => return Ok(TerminalEffectResult::Crash(CrashCause::Trap)),
                        }
                    }
                };
                let value =
                    if target.is_signed() {
                        IntegerValue::Signed(
                            integer.to_i64().map(i128::from).ok_or_else(|| {
                                rejected("signed numeric result exceeds its carrier")
                            })?,
                        )
                    } else {
                        IntegerValue::Unsigned(integer.to_u64().map(u128::from).ok_or_else(
                            || rejected("unsigned numeric result exceeds its carrier"),
                        )?)
                    };
                if !target_type.admits(value) {
                    return Err(rejected(
                        "numeric conversion result exceeds its declared width",
                    ));
                }
                return Ok(scalar(TerminalScalarValue::Integer {
                    scalar_type: target_type,
                    value,
                }));
            }
            Operation::ConvertFormat => FloatSemantics::convert(format, &first),
            Operation::SquareRoot => FloatSemantics::square_root(format, &first),
            Operation::DirectedSquareRoot { rounding } => {
                directed_square_root(rounding)(format, &first)
            }
            Operation::MultiplyThenAdd => {
                let second = decode(1)?;
                let third = decode(2)?;
                FloatSemantics::multiply_then_add(format, &first, &second, &third)
            }
            Operation::FusedMultiplyAdd | Operation::DirectedFusedMultiplyAdd { .. } => {
                use IeeeFloatRoundingDirection as Direction;
                let second = decode(1)?;
                let third = decode(2)?;
                let fuse = match realization.operation.rounding_direction() {
                    None => FloatSemantics::fused_multiply_add,
                    Some(Direction::TowardZero) => FloatSemantics::fused_multiply_add_toward_zero,
                    Some(Direction::TowardPositive) => {
                        FloatSemantics::fused_multiply_add_toward_positive
                    }
                    Some(Direction::TowardNegative) => {
                        FloatSemantics::fused_multiply_add_toward_negative
                    }
                };
                fuse(format, &first, &second, &third)
            }
            Operation::Add => {
                let second = decode(1)?;
                FloatSemantics::add(format, &first, &second)
            }
            Operation::Subtract => {
                let second = decode(1)?;
                FloatSemantics::subtract(format, &first, &second)
            }
            Operation::Multiply => {
                let second = decode(1)?;
                FloatSemantics::multiply(format, &first, &second)
            }
            Operation::Divide => {
                let second = decode(1)?;
                FloatSemantics::divide(format, &first, &second)
            }
            Operation::Compare(comparison) => {
                use semantic_vocabulary::IeeeFloatComparisonOperation as Relation;
                let second = decode(1)?;
                let holds = match comparison {
                    Relation::Equal => FloatSemantics::equal(&first, &second),
                    Relation::NotEqual => FloatSemantics::not_equal(&first, &second),
                    Relation::Less => FloatSemantics::less(&first, &second),
                    Relation::LessOrEqual => FloatSemantics::less_or_equal(&first, &second),
                    Relation::Greater => FloatSemantics::greater(&first, &second),
                    Relation::GreaterOrEqual => FloatSemantics::greater_or_equal(&first, &second),
                };
                return Ok(scalar(TerminalScalarValue::BooleanBits(
                    holds,
                    semantic_vocabulary::BooleanWidth::BYTE,
                )));
            }
            Operation::DirectedBinary {
                operation,
                rounding,
            } => {
                let second = decode(1)?;
                directed(operation, rounding)(format, &first, &second)
            }
        };
    Ok(scalar(
        evaluation.arithmetic_result(realization.format, &meaning),
    ))
}

fn directed_square_root(
    rounding: IeeeFloatRoundingDirection,
) -> fn(FloatFormat, &FloatMeaning) -> FloatMeaning {
    use IeeeFloatRoundingDirection as Direction;
    match rounding {
        Direction::TowardZero => FloatSemantics::square_root_toward_zero,
        Direction::TowardPositive => FloatSemantics::square_root_toward_positive,
        Direction::TowardNegative => FloatSemantics::square_root_toward_negative,
    }
}

fn directed(
    operation: IeeeFloatBinaryOperation,
    rounding: IeeeFloatRoundingDirection,
) -> fn(FloatFormat, &FloatMeaning, &FloatMeaning) -> FloatMeaning {
    use IeeeFloatBinaryOperation as Operation;
    use IeeeFloatRoundingDirection as Direction;
    match (operation, rounding) {
        (Operation::Add, Direction::TowardZero) => FloatSemantics::add_toward_zero,
        (Operation::Add, Direction::TowardPositive) => FloatSemantics::add_toward_positive,
        (Operation::Add, Direction::TowardNegative) => FloatSemantics::add_toward_negative,
        (Operation::Subtract, Direction::TowardZero) => FloatSemantics::subtract_toward_zero,
        (Operation::Subtract, Direction::TowardPositive) => {
            FloatSemantics::subtract_toward_positive
        }
        (Operation::Subtract, Direction::TowardNegative) => {
            FloatSemantics::subtract_toward_negative
        }
        (Operation::Multiply, Direction::TowardZero) => FloatSemantics::multiply_toward_zero,
        (Operation::Multiply, Direction::TowardPositive) => {
            FloatSemantics::multiply_toward_positive
        }
        (Operation::Multiply, Direction::TowardNegative) => {
            FloatSemantics::multiply_toward_negative
        }
        (Operation::Divide, Direction::TowardZero) => FloatSemantics::divide_toward_zero,
        (Operation::Divide, Direction::TowardPositive) => FloatSemantics::divide_toward_positive,
        (Operation::Divide, Direction::TowardNegative) => FloatSemantics::divide_toward_negative,
    }
}

fn rejected(reason: &'static str) -> TerminalEffectRejection {
    TerminalEffectRejection::new(reason)
}

#[cfg(test)]
mod tests {
    use super::*;
    use target_vocabulary::IeeeFloatIntegerCarrier;

    #[test]
    fn arithmetic_and_operand_selection_preserve_different_nan_information() {
        use IeeeFloatArithmeticOperation as Operation;
        let format = IeeeFloatFormat::Binary32;
        let run = |operation, arguments: &[TerminalScalarValue]| {
            let result = evaluate(
                FloatEvaluation::CompileTime,
                NearestIeeeFloatArithmeticRealization {
                    operation,
                    format,
                    x86_scalar_fma: None,
                },
                arguments,
            )
            .unwrap();
            let TerminalEffectResult::Scalar(value) = result else {
                panic!("expected scalar result")
            };
            value
        };
        let zero = TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(0));
        let bits = TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(0xff80_0123));
        let unknown = run(Operation::Divide, &[zero.clone(), zero.clone()]);
        assert_eq!(unknown, TerminalScalarValue::UndeterminedNaN(format));
        assert_eq!(
            run(Operation::IsNan, std::slice::from_ref(&unknown)),
            TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE)
        );
        assert_eq!(
            run(Operation::Minimum, &[unknown.clone(), bits.clone()]),
            bits
        );
        assert_eq!(
            run(Operation::Minimum, &[bits.clone(), unknown.clone()]),
            unknown
        );
        assert_eq!(
            run(Operation::Negate, std::slice::from_ref(&unknown)),
            unknown
        );
        assert_eq!(run(Operation::Negate, &[bits]), unknown);
        assert_eq!(
            run(Operation::Negate, &[zero]),
            TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(0x8000_0000)),
        );
    }

    #[test]
    fn integer_conversion_runtime_preserves_exact_trapping_and_saturating_outcomes() {
        let evaluate_integer = |target, domain, value: f64| {
            evaluate(
                FloatEvaluation::Runtime,
                NearestIeeeFloatArithmeticRealization {
                    operation: IeeeFloatArithmeticOperation::TruncateToInteger { target, domain },
                    format: IeeeFloatFormat::Binary64,
                    x86_scalar_fma: None,
                },
                &[TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(
                    value.to_bits(),
                ))],
            )
        };
        assert!(
            evaluate_integer(
                IeeeFloatIntegerCarrier::I8,
                IeeeFloatToIntegerDomain::Exact,
                128.0
            )
            .is_err()
        );
        assert_eq!(
            evaluate_integer(
                IeeeFloatIntegerCarrier::I8,
                IeeeFloatToIntegerDomain::Trapping,
                128.0
            )
            .unwrap(),
            TerminalEffectResult::Crash(CrashCause::Trap)
        );
        for (target, value, expected) in [
            (
                IeeeFloatIntegerCarrier::I8,
                128.0,
                IntegerValue::Signed(127),
            ),
            (
                IeeeFloatIntegerCarrier::U64,
                f64::INFINITY,
                IntegerValue::Unsigned(u128::from(u64::MAX)),
            ),
            (
                IeeeFloatIntegerCarrier::U64,
                f64::NAN,
                IntegerValue::Unsigned(0),
            ),
        ] {
            let TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                value: actual, ..
            }) = evaluate_integer(target, IeeeFloatToIntegerDomain::Saturating, value).unwrap()
            else {
                panic!("saturation produces the target integer");
            };
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn runtime_negate_flips_sign_bit_and_rejects_missing_operands() {
        let format = IeeeFloatFormat::Binary32;
        let bits = TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(0xff80_0123));
        let negated = evaluate(
            FloatEvaluation::Runtime,
            NearestIeeeFloatArithmeticRealization {
                operation: IeeeFloatArithmeticOperation::Negate,
                format,
                x86_scalar_fma: None,
            },
            &[bits],
        )
        .unwrap();
        assert_eq!(
            negated,
            TerminalEffectResult::Scalar(TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(
                0x7f80_0123
            )))
        );
        assert!(
            evaluate(
                FloatEvaluation::Runtime,
                NearestIeeeFloatArithmeticRealization {
                    operation: IeeeFloatArithmeticOperation::Negate,
                    format,
                    x86_scalar_fma: None,
                },
                &[],
            )
            .is_err()
        );
        assert!(
            evaluate(
                FloatEvaluation::CompileTime,
                NearestIeeeFloatArithmeticRealization {
                    operation: IeeeFloatArithmeticOperation::Add,
                    format,
                    x86_scalar_fma: None,
                },
                &[TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(0))],
            )
            .is_err()
        );
    }

    #[test]
    fn rejects_host_address_and_out_of_range_wide_integer_arguments() {
        let unsigned_64 =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 integer type");
        let expected = ScalarType::Integer(unsigned_64);
        let host_address = TerminalScalarValue::HostAddress {
            scalar_type: unsigned_64,
            address: 0x1000,
        };
        assert!(!scalar_argument_admitted(&host_address, expected));

        let negative_wide = TerminalScalarValue::WideInteger {
            scalar_type: unsigned_64,
            value: std::sync::Arc::new(bignum::BigInt::from(-1i64)),
        };
        assert!(!scalar_argument_admitted(&negative_wide, expected));

        let valid_u64 = TerminalScalarValue::Integer {
            scalar_type: unsigned_64,
            value: semantic_vocabulary::IntegerValue::Unsigned(42),
        };
        assert!(scalar_argument_admitted(&valid_u64, expected));
    }

    #[test]
    fn numeric_import_header_rejects_wrong_boundary_result_or_byte_sequences() {
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let boundary = semantic_vocabulary::BoundaryMachineId::new(3).unwrap();
        let other_boundary = semantic_vocabulary::BoundaryMachineId::new(4).unwrap();
        let expected_result = terminal_psi::BoundaryMachineResult::Scalar(f64_ty.into());
        let adapter = NumericImport {
            boundary,
            signature: TerminalImportSignature {
                completion: BoundaryCompletion::NormalReturn,
                scalar_parameters: vec![f64_ty, f64_ty],
                structural_parameters: Vec::new(),
                result: expected_result.clone(),
                normal_qualifications: Vec::new(),
                result_lifetimes: None,
            },
            realization: NearestIeeeFloatArithmeticRealization {
                operation: IeeeFloatArithmeticOperation::Add,
                format: IeeeFloatFormat::Binary64,
                x86_scalar_fma: None,
            },
            classification: None,
        };
        assert!(
            adapter
                .validate_call_header(boundary, &expected_result, &[], &[])
                .is_ok()
        );
        assert!(
            adapter
                .validate_call_header(other_boundary, &expected_result, &[], &[])
                .is_err()
        );
        assert!(
            adapter
                .validate_call_header(
                    boundary,
                    &terminal_psi::BoundaryMachineResult::Unit,
                    &[],
                    &[]
                )
                .is_err()
        );
        assert!(
            adapter
                .validate_call_header(boundary, &expected_result, &[], &[None])
                .is_err()
        );
    }
}
