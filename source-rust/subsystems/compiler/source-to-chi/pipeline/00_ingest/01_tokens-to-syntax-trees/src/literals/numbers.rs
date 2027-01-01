// Parses integer literal spellings with radix prefixes and carrier suffixes,
// and validates float literal suffixes.

use numeric_literals::{IntegerLanding, IntegerLiteral, IntegerRadix, LandedIntegerType};
use numerics::arithmetic::ArithmeticDomain;
use numerics::integer_carrier::{FixedInteger, IntegerSign};
use tokens::{FloatLiteralKind, IntegerLiteralKind, NumericBase};

#[inline]
fn lookup_common_integer_suffix(suffix: &str) -> Option<LandedIntegerType> {
    match suffix {
        "u8" => Some(LandedIntegerType::Fixed(FixedInteger::U8)),
        "u16" => Some(LandedIntegerType::Fixed(FixedInteger::unsigned(16))),
        "u32" => Some(LandedIntegerType::Fixed(FixedInteger::unsigned(32))),
        "u64" => Some(LandedIntegerType::Fixed(FixedInteger::U64)),
        "i8" => Some(LandedIntegerType::Fixed(FixedInteger::signed(8))),
        "i16" => Some(LandedIntegerType::Fixed(FixedInteger::signed(16))),
        "i32" => Some(LandedIntegerType::Fixed(FixedInteger::signed(32))),
        "i64" => Some(LandedIntegerType::Fixed(FixedInteger::signed(64))),
        "u" => Some(LandedIntegerType::Unbounded(IntegerSign::Unsigned)),
        "i" => Some(LandedIntegerType::Unbounded(IntegerSign::Signed)),
        _ => None,
    }
}

#[inline]
pub(crate) fn parse_integer_literal(
    text: &str,
    kind: IntegerLiteralKind,
) -> Result<IntegerLiteral, &'static str> {
    if kind.empty_digits {
        return Err("invalid integer literal");
    }

    // Fast path for plain decimal integers (<= 18 digits, no underscores), which
    // make up ~95% of all integer literals in Omega source code.
    if kind.base == NumericBase::Decimal {
        let bytes = text.as_bytes();
        let mut value: u64 = 0;
        let mut index: usize = 0;
        let max_fast = bytes.len().min(18);
        while index < max_fast {
            let byte = bytes[index];
            if !byte.is_ascii_digit() {
                break;
            }
            value = value * 10 + u64::from(byte - b'0');
            index += 1;
        }
        if index > 0 && (!kind.has_suffix && index == bytes.len()) {
            return Ok(IntegerLiteral::from_value(value as i64));
        }
        if index > 0
            && kind.has_suffix
            && index < bytes.len()
            && bytes[index] != b'_'
            && !bytes[index].is_ascii_digit()
        {
            let suffix = &text[index..];
            let landed_type = if let Some(common) = lookup_common_integer_suffix(suffix) {
                common
            } else {
                match LandedIntegerType::from_name(suffix) {
                    Some(
                        carrier @ (LandedIntegerType::Fixed(_) | LandedIntegerType::Unbounded(_)),
                    ) => carrier,
                    Some(LandedIntegerType::Addr) | None => {
                        return Err("unknown integer literal suffix");
                    }
                }
            };
            return Ok(
                IntegerLiteral::from_value(value as i64).with_landing(IntegerLanding {
                    landed_type,
                    domain: ArithmeticDomain::Exact,
                }),
            );
        }
    }

    parse_integer_literal_general(text, kind)
}

#[cold]
#[inline(never)]
fn parse_integer_literal_general(
    text: &str,
    kind: IntegerLiteralKind,
) -> Result<IntegerLiteral, &'static str> {
    let (radix, digits_with_suffix) = match kind.base {
        NumericBase::Binary => (
            IntegerRadix::Binary,
            text.strip_prefix("0b").or_else(|| text.strip_prefix("0B")),
        ),
        NumericBase::Octal => (
            IntegerRadix::Octal,
            text.strip_prefix("0o").or_else(|| text.strip_prefix("0O")),
        ),
        NumericBase::Decimal => (IntegerRadix::Decimal, Some(text)),
        NumericBase::Hexadecimal => (
            IntegerRadix::Hexadecimal,
            text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")),
        ),
    };

    let digits_with_suffix = digits_with_suffix.ok_or("invalid integer literal")?;
    let (digits, landed_type) = if kind.has_suffix {
        let (digits, carrier) = strip_integer_suffix(digits_with_suffix, radix)?;
        (digits, Some(carrier))
    } else {
        (digits_with_suffix, None)
    };
    let literal = IntegerLiteral::from_parts(false, radix, digits)?;
    Ok(match landed_type {
        Some(landed_type) => literal.with_landing(IntegerLanding {
            landed_type,
            domain: ArithmeticDomain::Exact,
        }),
        None => literal,
    })
}

pub(crate) fn validate_float_literal(
    text: &str,
    kind: FloatLiteralKind,
) -> Result<(), &'static str> {
    if kind.empty_exponent {
        return Err("invalid float literal");
    }
    if !kind.has_suffix {
        return Ok(());
    }

    // The only letter before the suffix can be the lexer's exponent marker.
    // Digit separators belong to the number, even just before the suffix.
    let suffix = text
        .match_indices(|character: char| character.is_ascii_alphabetic())
        .nth(usize::from(kind.has_exponent))
        .map(|(start, _)| &text[start..]);
    match suffix {
        Some("f32" | "f64") => Ok(()),
        Some("real" | "Real") => Err(
            "the `real` literal suffix is retired; use an explicit f32/f64 format or a core Real embedding machine",
        ),
        _ => Err("unknown float literal suffix"),
    }
}

fn strip_integer_suffix(
    text: &str,
    radix: IntegerRadix,
) -> Result<(&str, LandedIntegerType), &'static str> {
    // Stage 00 consumes the entire identifier after the digits. A later
    // sign letter in that identifier cannot start a second suffix.
    let suffix_start = text
        .bytes()
        .position(|byte| {
            byte != b'_'
                && !byte.is_ascii_digit()
                && !(radix == IntegerRadix::Hexadecimal && byte.is_ascii_hexdigit())
        })
        .ok_or("unknown integer literal suffix")?;
    let (digits, suffix) = text.split_at(suffix_start);
    if let Some(common) = lookup_common_integer_suffix(suffix) {
        return Ok((digits, common));
    }
    match LandedIntegerType::from_name(suffix) {
        Some(carrier @ (LandedIntegerType::Fixed(_) | LandedIntegerType::Unbounded(_))) => {
            Ok((digits, carrier))
        }
        Some(LandedIntegerType::Addr) | None => Err("unknown integer literal suffix"),
    }
}

#[cfg(test)]
mod tests;
