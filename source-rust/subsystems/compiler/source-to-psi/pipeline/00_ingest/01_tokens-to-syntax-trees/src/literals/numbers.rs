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

    let (radix, body) = match kind.base {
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

    let body = body.ok_or("invalid integer literal")?;
    let (body, landed_type) = if kind.has_suffix {
        let (digits, carrier) = strip_integer_suffix(body)?;
        (digits, Some(carrier))
    } else {
        (body, None)
    };
    let literal = IntegerLiteral::from_parts(false, radix, body)?;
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
    if kind.has_suffix {
        if text.ends_with("real") || text.ends_with("Real") {
            return Err(
                "the `real` literal suffix is retired; use an explicit f32/f64 format or a core Real embedding machine",
            );
        }
        if !text.ends_with("f32") && !text.ends_with("f64") {
            return Err("unknown float literal suffix");
        }
    }

    Ok(())
}

fn strip_integer_suffix(text: &str) -> Result<(&str, LandedIntegerType), &'static str> {
    /*
        A carrier suffix is the carrier's own spelling: its sign
        letter, which no digit of any radix can be, and the width if finite.
    */
    if let Some(start) = text
        .as_bytes()
        .iter()
        .rposition(|&b| b == b'i' || b == b'u')
        && let Some(carrier) = LandedIntegerType::from_name(&text[start..])
    {
        return Ok((&text[..start], carrier));
    }

    Err("unknown integer literal suffix")
}

#[cfg(test)]
mod tests;
