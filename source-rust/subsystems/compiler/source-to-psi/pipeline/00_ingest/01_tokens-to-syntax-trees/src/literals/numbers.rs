// Parses integer literal spellings with radix prefixes and carrier suffixes,
// and validates float literal suffixes.

use numeric_literals::{IntegerLanding, IntegerLiteral, IntegerRadix, LandedIntegerType};
use numerics::arithmetic::ArithmeticDomain;
use tokens::{FloatLiteralKind, IntegerLiteralKind, NumericBase};

pub(crate) fn parse_integer_literal(
    text: &str,
    kind: IntegerLiteralKind,
) -> Result<IntegerLiteral, &'static str> {
    if kind.empty_digits {
        return Err("invalid integer literal");
    }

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
        let (digits, carrier) = strip_integer_suffix(digits_with_suffix)?;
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
        .match_indices(|ch: char| ch.is_ascii_alphabetic())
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

fn strip_integer_suffix(text: &str) -> Result<(&str, LandedIntegerType), &'static str> {
    // A carrier suffix is the carrier's own spelling: its sign letter (`i` or
    // `u`, neither of which is a digit in any radix) and the width if finite.
    if let Some(suffix_start_offset) = text
        .as_bytes()
        .iter()
        .rposition(|&byte| byte == b'i' || byte == b'u')
        && let Some(carrier) = LandedIntegerType::from_name(&text[suffix_start_offset..])
    {
        return Ok((&text[..suffix_start_offset], carrier));
    }

    Err("unknown integer literal suffix")
}

#[cfg(test)]
mod tests;
