//! Distinct low-register prices for the operations accepted in a mixed
//! arithmetic and zero region. Check the row and every graph choice
//! independently, including forms which do not occur in the rewrite.
use super::{Check, Graph, Invalid, Unsupported};

fn number(text: &str, prefix: &str, end: char) -> Option<i64> {
    text.strip_prefix(prefix)?.strip_suffix(end)?.parse().ok()
}

fn cost(kind: &str, arm: bool) -> Check<(u32, u32)> {
    let normal = |bytes| Ok((if arm { 4 } else { bytes }, 1));
    match kind {
        "input" => return Ok((0, 0)),
        "vector" if arm => return Ok((0, 0)),
        "PackedCopy128Reg" if arm => return normal(4),
        _ if arm && kind.starts_with("ExactAddI64{") => return normal(4),
        "VecZero" | "PackedMaterializeZero" => return normal(4),
        "CopyI64" => return normal(3),
        "ZeroExtendU32" | "Zext(_,32)" => return normal(2),
        "Mul(_,_)" | "WrappingMultiplyI64" => return Ok((if arm { 4 } else { 7 }, 3)),
        "Madd{lhs:_,rhs:_,addend:_}" | "MultiplyAddI64" if arm => return Ok((4, 3)),
        "Sub(_,_)" => return normal(6),
        "Add(_,_)" => return normal(4),
        _ if kind.starts_with("ExactSubtractI64{") => return normal(6),
        _ => {}
    }
    if let Some(bits) = number(kind, "Const(", ')').or_else(|| {
        kind.strip_suffix('}').and_then(|value| {
            number(value, "MaterializeI64{value:Unsigned(", ')')
                .or_else(|| number(value, "MaterializeI64{value:Signed(", ')'))
        })
    }) {
        return super::super::super::small_literal_bytes(
            Some(if arm {
                "RegisterUnitId(97)"
            } else {
                "RegisterUnitId(96)"
            }),
            bits as u64,
        )
        .map(|bytes| (bytes, 1))
        .ok_or(Unsupported);
    }
    if arm
        && let Some(amount) = number(kind, "SubImm(_,", ')')
            .or_else(|| number(kind, "AddImm(_,", ')'))
            .or_else(|| {
                let (immediate, _) = kind.split_once(",obligation:")?;
                number(
                    immediate,
                    "ExactSubtractI64Immediate{immediate:Unsigned(",
                    ')',
                )
                .filter(|amount| *amount >= 0)
            })
    {
        let magnitude = amount.unsigned_abs();
        if magnitude <= 4095 || (magnitude <= 4095 << 12 && magnitude.is_multiple_of(4096)) {
            return normal(4);
        }
        return Err(Unsupported);
    }
    if let Some(amount) = number(kind, "AddImm(_,", ')').or_else(|| {
        let (immediate, _) = kind.split_once(",obligation:")?;
        number(immediate, "ExactAddI64Immediate{immediate:Unsigned(", ')')
    }) {
        return match (arm, amount) {
            (true, 0..=4095) | (false, 0..=127) => normal(4),
            (true, 4096..=16773120) if amount % 4096 == 0 => normal(4),
            (false, 128..=2147483647) => normal(7),
            _ => Err(Unsupported),
        };
    }
    if let Some(amount) = number(kind, "AddShiftedLeft{base:_,index:_,shift:", '}')
        .or_else(|| number(kind, "AddShiftedLeftI64{shift:", '}'))
        && (1..=if arm { 63 } else { 3 }).contains(&amount)
    {
        return normal(4);
    }
    if let Some(amount) = number(kind, "MulImm(_,", ')')
        .or_else(|| number(kind, "WrappingMultiplyI64Immediate{immediate:", '}'))
        && !arm
        && i32::try_from(amount).is_ok()
    {
        return Ok((if i8::try_from(amount).is_ok() { 4 } else { 7 }, 3));
    }
    if let Some(width) =
        number(kind, "AndMask(_,", ')').or_else(|| number(kind, "BitwiseAndI64Mask{width:", '}'))
        && (1..=if arm { 63 } else { 31 }).contains(&width)
    {
        return normal(if width <= 7 { 5 } else { 8 });
    }
    if let Some(amount) = number(kind, "ShlImm(_,", ')')
        .or_else(|| number(kind, "ShrUImm(_,", ')'))
        .or_else(|| number(kind, "ShrSImm(_,", ')'))
        .or_else(|| number(kind, "ShiftLeftI64Immediate{shift:", '}'))
        .or_else(|| number(kind, "ShiftRightU64Immediate{shift:", '}'))
        .or_else(|| number(kind, "ShiftRightI64Immediate{shift:", '}'))
        && (1..64).contains(&amount)
    {
        return normal(if amount == 1 { 6 } else { 7 });
    }
    Err(Unsupported)
}

pub(super) fn instruction(kind: &str, bytes: Option<u32>, arm: bool) -> Check<()> {
    if bytes != Some(cost(kind, arm)?.0) {
        return Err(Invalid("mixed instruction price"));
    }
    Ok(())
}

pub(super) fn alternatives(graph: &Graph, arm: bool) -> Check<()> {
    for form in graph.classes.iter().flatten() {
        let (name, latency) = form.name.split_once('~').ok_or(Invalid("mixed action"))?;
        let (bytes, expected) = cost(name, arm)?;
        if form.bytes != Some(bytes) || latency != expected.to_string() {
            return Err(Invalid("mixed action price"));
        }
    }
    Ok(())
}
