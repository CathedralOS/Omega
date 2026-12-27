// Wire codecs for scalar types, fixed/unbounded/address integer types, and
// scalar literal values.

use semantic_vocabulary::{
    IeeeFloatValue, IntegerCarrier, IntegerSign, IntegerType, IntegerValue, ScalarType,
};

use crate::CodecError;
use crate::structural_fields::{decode_ieee_float_format, encode_ieee_float_format};
use crate::wire::{Reader, Writer};

#[inline]
pub fn encode_scalar_type(writer: &mut Writer, scalar_type: ScalarType) -> Result<(), CodecError> {
    match scalar_type {
        ScalarType::Boolean => writer.u8(1),
        ScalarType::BooleanBits(width) => {
            writer.u8(5);
            writer.u16(width.bits());
        }
        ScalarType::Integer(integer_type) => {
            if integer_type.carrier() == IntegerCarrier::Fixed {
                writer.require_integer_width(integer_type)?;
                let sign_tag = match integer_type.sign() {
                    IntegerSign::Signed => 1,
                    IntegerSign::Unsigned => 2,
                };
                let mut pending_sign = Some(sign_tag);
                integer_type.write_width_identity(|bytes| {
                    if let Some(first_sign) = pending_sign.take() {
                        if bytes.len() == 2 {
                            writer.bytes(&[2, first_sign, bytes[0], bytes[1]]);
                        } else {
                            writer.u8(2);
                            writer.u8(first_sign);
                            writer.bytes(bytes);
                        }
                    } else {
                        writer.bytes(bytes);
                    }
                });
                if let Some(first_sign) = pending_sign {
                    writer.u8(2);
                    writer.u8(first_sign);
                }
            } else {
                writer.u8(2);
                encode_integer_type(writer, integer_type)?;
            }
        }
        ScalarType::IeeeFloat(format) => {
            writer.u8(3);
            encode_ieee_float_format(writer, format);
        }
        ScalarType::Callable(contract) => {
            writer.u8(4);
            writer.u64(contract.get());
        }
    }
    Ok(())
}

#[inline]
pub fn encode_ieee_float_value(writer: &mut Writer, value: IeeeFloatValue) {
    match value {
        IeeeFloatValue::Binary32(bits) => writer.u8_and_u32(1, bits),
        IeeeFloatValue::Binary64(bits) => writer.u8_and_u64(2, bits),
    }
}

// Records the integer width into `writer`'s closure set so closed publication
// refuses symbolic widths while checking keys still allow them.
#[inline]
pub fn encode_integer_type(
    writer: &mut Writer,
    integer_type: IntegerType,
) -> Result<(), CodecError> {
    writer.require_integer_width(integer_type)?;
    let tag = match (integer_type.carrier(), integer_type.sign()) {
        (IntegerCarrier::Unbounded, IntegerSign::Signed) => 4,
        (IntegerCarrier::Unbounded, IntegerSign::Unsigned) => 5,
        (IntegerCarrier::Fixed, IntegerSign::Signed) => 1,
        (IntegerCarrier::Fixed, IntegerSign::Unsigned) => 2,
        (IntegerCarrier::Address, IntegerSign::Unsigned) => 3,
        (IntegerCarrier::Address, IntegerSign::Signed) => {
            return Err(CodecError::IntegerWidthClosure(
                semantic_vocabulary::IntegerWidthClosureError::SignedAddress,
            ));
        }
    };
    let mut pending_tag = Some(tag);
    integer_type.write_width_identity(|bytes| {
        if let Some(first_tag) = pending_tag.take() {
            if bytes.len() == 2 {
                writer.bytes(&[first_tag, bytes[0], bytes[1]]);
            } else if bytes.len() <= 16 {
                let mut buffer = [0u8; 17];
                buffer[0] = first_tag;
                buffer[1..1 + bytes.len()].copy_from_slice(bytes);
                writer.bytes(&buffer[..1 + bytes.len()]);
            } else {
                writer.u8(first_tag);
                writer.bytes(bytes);
            }
        } else {
            writer.bytes(bytes);
        }
    });
    if let Some(first_tag) = pending_tag {
        writer.u8(first_tag);
    }
    Ok(())
}

#[cold]
#[inline(never)]
pub(crate) fn record_tracked_integer_type(
    reader: &mut Reader<'_>,
    integer_type: IntegerType,
) -> Result<(), CodecError> {
    reader.record_integer_type(integer_type)
}

#[inline]
pub fn encode_integer_value(writer: &mut Writer, value: IntegerValue) {
    match value {
        IntegerValue::Signed(value) => writer.u8_and_u128(1, value as u128),
        IntegerValue::Unsigned(value) => writer.u8_and_u128(2, value),
    }
}

#[inline(always)]
pub fn decode_scalar_type(reader: &mut Reader<'_>) -> Result<ScalarType, CodecError> {
    if let Some(chunk) = reader.peek_chunk::<4>()
        && chunk[0] == 2
        && (chunk[1] == 1 || chunk[1] == 2)
    {
        let bits = u16::from_le_bytes([chunk[2], chunk[3]]);
        if (1..=128).contains(&bits) {
            let sign = if chunk[1] == 1 {
                IntegerSign::Signed
            } else {
                IntegerSign::Unsigned
            };
            if let Ok(integer) = IntegerType::new(sign, bits) {
                reader.skip(4);
                if reader.tracks_integer_types() {
                    record_tracked_integer_type(reader, integer)?;
                }
                return Ok(ScalarType::Integer(integer));
            }
        }
    }
    Ok(match reader.u8()? {
        1 => ScalarType::Boolean,
        2 => ScalarType::Integer(decode_integer_type(reader)?),
        3 => ScalarType::IeeeFloat(decode_ieee_float_format(reader)?),
        4 => ScalarType::Callable(
            semantic_vocabulary::CallableContractId::new(reader.u64()?)
                .ok_or(CodecError::ZeroIdentity("CallableContractId"))?,
        ),
        5 => {
            let width = reader.u16()?;
            ScalarType::boolean_storage_type(u64::from(width))
                .filter(|&carrier| carrier != ScalarType::Boolean)
                .ok_or(CodecError::InvalidTag("BooleanWidth", 5))?
        }
        tag => return Err(CodecError::InvalidTag("ScalarType", tag)),
    })
}

#[inline]
pub fn decode_ieee_float_value(reader: &mut Reader<'_>) -> Result<IeeeFloatValue, CodecError> {
    Ok(match reader.u8()? {
        1 => IeeeFloatValue::Binary32(reader.u32()?),
        2 => IeeeFloatValue::Binary64(reader.u64()?),
        tag => return Err(CodecError::InvalidTag("IeeeFloatValue", tag)),
    })
}

#[inline(always)]
pub fn decode_integer_type(reader: &mut Reader<'_>) -> Result<IntegerType, CodecError> {
    if let Some(chunk) = reader.peek_chunk::<3>()
        && (chunk[0] == 1 || chunk[0] == 2)
    {
        let bits = u16::from_le_bytes([chunk[1], chunk[2]]);
        if (1..=128).contains(&bits) {
            let sign = if chunk[0] == 1 {
                IntegerSign::Signed
            } else {
                IntegerSign::Unsigned
            };
            if let Ok(integer) = IntegerType::new(sign, bits) {
                reader.skip(3);
                if reader.tracks_integer_types() {
                    record_tracked_integer_type(reader, integer)?;
                }
                return Ok(integer);
            }
        }
    }
    let tag = reader.u8()?;
    let integer = match tag {
        1 | 2 => {
            let bits = reader.u16()?;
            let sign = if tag == 1 {
                IntegerSign::Signed
            } else {
                IntegerSign::Unsigned
            };
            let integer = IntegerType::new(sign, bits).map_err(CodecError::MalformedProposition)?;
            if reader.tracks_integer_types() || !(1..=128).contains(&bits) {
                record_tracked_integer_type(reader, integer)?;
            }
            return Ok(integer);
        }
        3 => IntegerType::address(reader.u16()?),
        4 => Ok(IntegerType::unbounded(IntegerSign::Signed)),
        5 => Ok(IntegerType::unbounded(IntegerSign::Unsigned)),
        tag => return Err(CodecError::InvalidTag("IntegerSign", tag)),
    }
    .map_err(CodecError::MalformedProposition)?;
    record_tracked_integer_type(reader, integer)?;
    Ok(integer)
}

#[inline(always)]
pub fn decode_integer_value(reader: &mut Reader<'_>) -> Result<IntegerValue, CodecError> {
    Ok(match reader.u8()? {
        1 => IntegerValue::Signed(i128::from_le_bytes(reader.array()?)),
        2 => IntegerValue::Unsigned(u128::from_le_bytes(reader.array()?)),
        tag => return Err(CodecError::InvalidTag("IntegerValue", tag)),
    })
}

pub struct Scalar;
impl crate::fields::Field<semantic_vocabulary::ScalarType> for Scalar {
    fn write(
        writer: &mut Writer,
        value: &semantic_vocabulary::ScalarType,
    ) -> Result<(), CodecError> {
        encode_scalar_type(writer, *value)
    }
    fn read(reader: &mut Reader<'_>) -> Result<semantic_vocabulary::ScalarType, CodecError> {
        decode_scalar_type(reader)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boolean_width_has_one_canonical_encoding() {
        for (width, expected) in [
            (1, &[5, 1, 0][..]),
            (8, &[1]),
            (9, &[5, 9, 0]),
            (257, &[5, 1, 1]),
        ] {
            let scalar = ScalarType::boolean_storage_type(width).unwrap();
            let mut writer = Writer::default();
            encode_scalar_type(&mut writer, scalar).unwrap();
            assert_eq!(writer.finish(), expected);
            assert_eq!(
                decode_scalar_type(&mut Reader::new(expected)).unwrap(),
                scalar
            );
        }
        for invalid in [&[5, 0, 0][..], &[5, 8, 0], &[5, 1]] {
            assert!(decode_scalar_type(&mut Reader::new(invalid)).is_err());
        }
    }
}
