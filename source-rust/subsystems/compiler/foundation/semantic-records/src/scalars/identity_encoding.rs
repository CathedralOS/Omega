// Canonical byte encoders for `ScalarType` and `IntegerType` shared by
// unit-identity and execution-plan hashing so both bind identical tag bytes.

use crate::{IntegerCarrier, IntegerSign, IntegerType, ScalarType};

// @Volatile: numeric tag bytes (`2..=6`, `1..=2`, `1..=3` below) feed directly
// into unit and execution-plan identity hashes; changing any tag invalidates
// persisted commitments.
pub fn encode_scalar_type<B>(
    bytes: &mut B,
    scalar_type: ScalarType,
    push_u8: impl Fn(&mut B, u8),
    encode_integer: impl FnOnce(&mut B, IntegerType),
) {
    match scalar_type {
        ScalarType::UnsizedBoolean => {
            push_u8(bytes, 6);
        }
        ScalarType::BooleanBits(width) => {
            push_u8(bytes, 5);
            for byte in width.bits().to_le_bytes() {
                push_u8(bytes, byte);
            }
        }
        ScalarType::Integer(integer) => {
            push_u8(bytes, 2);
            encode_integer(bytes, integer);
        }
        ScalarType::Callable(contract) => {
            push_u8(bytes, 4);
            for byte in contract.get().to_le_bytes() {
                push_u8(bytes, byte);
            }
        }
        ScalarType::IeeeFloat(format) => {
            push_u8(bytes, 3);
            push_u8(
                bytes,
                match format {
                    crate::IeeeFloatFormat::Binary32 => 1,
                    crate::IeeeFloatFormat::Binary64 => 2,
                },
            );
        }
    }
}

pub fn encode_integer_type(canonical: &mut Vec<u8>, scalar_type: IntegerType) {
    canonical.push(match scalar_type.carrier() {
        IntegerCarrier::Fixed => 1,
        IntegerCarrier::Address => 2,
        IntegerCarrier::Unbounded => 3,
    });
    canonical.push(match scalar_type.sign() {
        IntegerSign::Signed => 1,
        IntegerSign::Unsigned => 2,
    });
    // Rewrite/range fingerprints describe raw metadata as well as closed facts.
    // Identity never grants a parameter the concrete interval needed for a fact.
    scalar_type.write_width_identity(|part| canonical.extend_from_slice(part));
}
