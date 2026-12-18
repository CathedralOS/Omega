// Evaluates trapping integer conversions and binary ops, turning unrepresentable exact results into `TerminalCrash` while rejecting malformed operands.

use super::integer::{integer_scalar_type, try_integer_cast, wide_operand};
use super::terminal_scalar_belongs_to_type;
use crate::boundary::errors::{TerminalInterpretError, host_address_mixed, malformed};
use crate::boundary::results::{TerminalCrash, TerminalCrashSite, TerminalExecutionStatus};
use crate::boundary::values::TerminalScalarValue;
use crate::engine::execution::{OperationFlow, TerminalExecution, dispatched_operation};
use semantic_vocabulary::IntegerType;
use terminal_psi::{CrashCause, OperationKind, TrappingIntegerOperation, TrappingIntegerPrimitive};

impl TerminalExecution<'_> {
    pub(crate) fn operation_trap(&mut self, operation: &terminal_psi::Operation) -> TerminalCrash {
        let crash = TerminalCrash {
            site: TerminalCrashSite::Operation {
                machine: self.current_machine,
                block: self.current,
                operation: operation.id,
            },
            cause: CrashCause::Trap,
            site_guard: Vec::new(),
            frontier_lower_bound: self.live_claims.keys().copied().collect(),
        };
        self.crash = Some(crash.clone());
        crash
    }

    pub(crate) fn execute_trapping_integer(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => TrappingInteger { operation: trapping });
        let result_type = integer_scalar_type(operation)?;
        let result = match trapping {
            TrappingIntegerOperation::Convert { operand } => {
                trapping_conversion(result_type, self.scalar_value_ref(operand)?)?
            }
            terminal_psi::trapping_arith_set_pattern!(left, right)
            | TrappingIntegerOperation::ShiftLeft {
                value: left,
                count: right,
            }
            | TrappingIntegerOperation::ShiftRight {
                value: left,
                count: right,
            } => trapping_binary(
                trapping.primitive(),
                result_type,
                self.scalar_value_ref(left)?,
                self.scalar_value_ref(right)?,
            )?,
        };
        match result {
            Some(value) => self.store_scalar(operation, value),
            None => Ok(OperationFlow::Yield(TerminalExecutionStatus::Crashed(
                self.operation_trap(operation),
            ))),
        }
    }
}

fn trapping_conversion(
    result_type: IntegerType,
    operand: &TerminalScalarValue,
) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
    if matches!(operand, TerminalScalarValue::HostAddress { .. }) {
        return Err(host_address_mixed());
    }
    let source_type = operand.scalar_type().as_integer().ok_or_else(malformed)?;
    if !source_type.can_exact_cast_to(result_type) || !terminal_scalar_belongs_to_type(operand) {
        return Err(malformed());
    }
    try_integer_cast(false, result_type, operand)
}

// Only a well-formed operation with no representable exact result traps.
fn trapping_binary(
    primitive: TrappingIntegerPrimitive,
    result_type: IntegerType,
    left: &TerminalScalarValue,
    right: &TerminalScalarValue,
) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
    use TerminalScalarValue::{HostAddress, Integer};
    use TrappingIntegerPrimitive::{
        Add, Convert, Divide, Multiply, Remainder, ShiftLeft, ShiftRight, Subtract,
    };

    if matches!(left, HostAddress { .. }) || matches!(right, HostAddress { .. }) {
        return Err(host_address_mixed());
    }
    let left_type = left.scalar_type().as_integer().ok_or_else(malformed)?;
    let right_type = right.scalar_type().as_integer().ok_or_else(malformed)?;
    let operands_match = match primitive {
        ShiftLeft | ShiftRight => {
            left_type == result_type
                && result_type.is_computational()
                && result_type.bits().is_some()
                && right_type.is_computational()
                && right_type.bits().is_some()
        }
        Add | Subtract | Multiply | Divide | Remainder => {
            left_type == result_type && right_type == result_type
        }
        Convert => false,
    };
    if !operands_match
        || !terminal_scalar_belongs_to_type(left)
        || !terminal_scalar_belongs_to_type(right)
    {
        return Err(malformed());
    }
    if let (Integer { value: left, .. }, Integer { value: right, .. }) = (left, right)
        && result_type.bits().is_some_and(|width| width <= 128)
    {
        let exact = match primitive {
            Add => result_type.exact_add_values(left_type, *left, right_type, *right),
            Subtract => result_type.exact_subtract_values(left_type, *left, right_type, *right),
            Multiply => result_type.exact_mul(*left, *right),
            Divide => result_type.exact_div(*left, *right),
            Remainder => result_type.exact_rem(*left, *right),
            ShiftLeft => result_type.exact_shift_left(*left, right_type, *right),
            ShiftRight => result_type.exact_shift_right(*left, right_type, *right),
            Convert => return Err(malformed()),
        };
        Ok(exact.map(|value| Integer {
            scalar_type: result_type,
            value,
        }))
    } else {
        let left = wide_operand(left);
        let right = wide_operand(right);
        let exact = match primitive {
            Add => result_type.exact_add_big(left_type, &left, right_type, &right),
            Subtract => result_type.exact_sub_big(left_type, &left, right_type, &right),
            Multiply => result_type.exact_mul_big(&left, &right),
            Divide => result_type.exact_div_big(&left, &right),
            Remainder => result_type.exact_rem_big(&left, &right),
            ShiftLeft => result_type.exact_shift_left_big(&left, right_type, &right),
            ShiftRight => result_type.exact_shift_right_big(&left, right_type, &right),
            Convert => return Err(malformed()),
        };
        exact
            .map(|value| {
                TerminalScalarValue::from_integer_big(result_type, value).ok_or_else(malformed)
            })
            .transpose()
    }
}

#[cfg(test)]
mod tests {
    use super::{trapping_binary, trapping_conversion};
    use crate::boundary::errors::TerminalInterpretError;
    use crate::boundary::values::TerminalScalarValue;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
    use terminal_psi::TrappingIntegerPrimitive::*;

    fn unsigned(scalar_type: IntegerType, bits: u128) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(bits),
        }
    }

    #[test]
    fn trapping_primitives_preserve_exact_results_and_overflow() {
        let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let one = unsigned(byte, 1);
        let zero = unsigned(byte, 0);
        for width in [8, 256] {
            let word = IntegerType::new(IntegerSign::Unsigned, width).unwrap();
            let left = unsigned(word, 17);
            let right = unsigned(word, 5);
            for (primitive, expected) in [
                (Add, 22),
                (Subtract, 12),
                (Multiply, 85),
                (Divide, 3),
                (Remainder, 2),
            ] {
                assert_eq!(
                    trapping_binary(primitive, word, &left, &right),
                    Ok(Some(unsigned(word, expected)))
                );
            }
            let maximum =
                TerminalScalarValue::from_integer_big(word, word.maximum_big().unwrap()).unwrap();
            assert_eq!(
                trapping_binary(Add, word, &maximum, &unsigned(word, 1)),
                Ok(None)
            );
            assert_eq!(trapping_binary(ShiftLeft, word, &maximum, &one), Ok(None));
            assert_eq!(
                trapping_binary(ShiftRight, word, &maximum, &zero)
                    .unwrap()
                    .unwrap(),
                maximum
            );
            assert_eq!(
                trapping_binary(Divide, word, &left, &unsigned(word, 0)),
                Ok(None)
            );
        }
        let signed = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        assert_eq!(trapping_conversion(signed, &unsigned(byte, 200)), Ok(None));
        assert_eq!(
            trapping_binary(ShiftRight, byte, &one, &unsigned(byte, 8)),
            Ok(None)
        );
    }

    #[test]
    fn malformed_trapping_operands_do_not_crash() {
        use TerminalInterpretError::{HostAddressMixed, VerifiedOperationMalformed};
        let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let one = unsigned(byte, 1);
        let address = IntegerType::address(64).unwrap();
        let unbounded = IntegerType::unbounded(IntegerSign::Unsigned);
        for count in [
            unsigned(address, 1),
            unsigned(unbounded, 1),
            unsigned(byte, 256),
        ] {
            assert!(matches!(
                trapping_binary(ShiftLeft, byte, &one, &count),
                Err(VerifiedOperationMalformed { .. })
            ));
        }
        assert!(matches!(
            trapping_conversion(address, &unsigned(address, 1)),
            Err(VerifiedOperationMalformed { .. })
        ));
        assert!(matches!(
            trapping_binary(Add, byte, &one, &unsigned(byte, 256)),
            Err(VerifiedOperationMalformed { .. })
        ));
        let host = TerminalScalarValue::HostAddress {
            scalar_type: address,
            address: 0x7000,
        };
        assert_eq!(trapping_conversion(byte, &host), Err(HostAddressMixed));
        assert_eq!(
            trapping_binary(Divide, byte, &one, &host),
            Err(HostAddressMixed)
        );
    }
}
