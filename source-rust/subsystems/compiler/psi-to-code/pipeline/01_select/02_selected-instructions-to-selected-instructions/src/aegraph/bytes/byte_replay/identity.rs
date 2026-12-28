// Checks serialized e-graph alternatives for conflicting constants, malformed immediates,
// missing paired subtraction forms, and contradictory affine expressions mod 2^64.
use super::{Choice, Graph};

// A single-input affine expression `factor * source + offset` modulo 2^64; constants have `source: None`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Affine {
    source: Option<usize>, // Input class index, or None when `factor == 0` (pure constant).
    factor: u64,           // Wrapping 64-bit multiplier; always 0 when `source` is None.
    offset: u64,           // Wrapping 64-bit additive constant.
}

impl Affine {
    fn constant(value: u64) -> Self {
        Self {
            source: None,
            factor: 0,
            offset: value,
        }
    }

    fn new(constants: &[Option<u64>], source: usize, factor: u64, offset: u64) -> Self {
        if factor == 0 {
            Self::constant(offset)
        } else if let Some(value) = constants[source] {
            Self::constant(value.wrapping_mul(factor).wrapping_add(offset))
        } else {
            Self {
                source: Some(source),
                factor,
                offset,
            }
        }
    }
}

fn opcode(choice: &Choice) -> &str {
    choice.name.split_once('~').unwrap().0
}

fn literal(choice: &Choice) -> Result<Option<u64>, &'static str> {
    let Some(payload) = opcode(choice).strip_prefix("Const(") else {
        return Ok(None);
    };
    if !choice.children.is_empty() {
        return Err("constant has operands");
    }
    payload
        .strip_suffix(')')
        .and_then(|value| value.parse().ok())
        .map(Some)
        .ok_or("invalid constant")
}

fn shift(amount: &str, maximum: u8) -> Result<u8, &'static str> {
    amount
        .parse()
        .ok()
        .filter(|count| (1..=maximum).contains(count))
        .ok_or("invalid shift")
}

fn expression(
    choice: &Choice,
    constants: &[Option<u64>],
    architecture: &str,
) -> Result<Option<Affine>, &'static str> {
    let name = opcode(choice);
    let children = choice.children.as_slice();
    if children.iter().any(|&child| child >= constants.len()) {
        return Err("invalid operand");
    }
    if let Some(value) = literal(choice)? {
        return Ok(Some(Affine::constant(value)));
    }
    if let Some(payload) = name.strip_prefix("AddShiftedLeft{") {
        if choice.bytes != Some(4) {
            return Err("invalid scaled add price");
        }
        let Some(amount) = payload
            .strip_prefix("base:_,index:_,shift:")
            .and_then(|fields| fields.strip_suffix('}'))
        else {
            return Err("missing scale");
        };
        let [base, index] = children else {
            return Err("invalid scaled add");
        };
        let scale = 1u64 << shift(amount, if architecture == "x86_64" { 3 } else { 63 })?;
        return Ok(if base == index {
            Some(Affine::new(constants, *base, scale + 1, 0))
        } else if let Some(value) = constants[*index] {
            Some(Affine::new(constants, *base, 1, value.wrapping_mul(scale)))
        } else {
            constants[*base].map(|offset| Affine::new(constants, *index, scale, offset))
        });
    }
    if let Some(payload) = name.strip_prefix("ShiftedAlu{") {
        let Some((operation, rest)) = payload
            .strip_prefix("op:")
            .and_then(|fields| fields.split_once(",dir:"))
        else {
            return Err("missing shifted opcode");
        };
        let Some((direction, amount)) = rest
            .strip_suffix('}')
            .and_then(|fields| fields.split_once(",lhs:_,rhs:_,shift:"))
        else {
            return Err("missing shift");
        };
        let [left, right] = children else {
            return Err("invalid shifted operands");
        };
        if architecture != "arm64"
            || choice.bytes != Some(4)
            || !matches!(
                operation,
                "Add" | "Subtract" | "BitwiseAnd" | "BitwiseOr" | "BitwiseXor"
            )
            || !matches!(direction, "Left" | "RightSigned" | "RightUnsigned")
        {
            return Err("invalid shifted operation");
        }
        let count = shift(amount, 63)?;
        if direction == "Left" && left == right {
            let scale = 1u64 << count;
            let coefficient = match operation {
                "Add" => 1 + scale,
                "Subtract" => 1u64.wrapping_sub(scale),
                "BitwiseAnd" | "BitwiseOr" | "BitwiseXor" => return Ok(None),
                _ => return Err("invalid shifted operation"),
            };
            return Ok(Some(Affine::new(constants, *left, coefficient, 0)));
        }
        return Ok(None);
    }
    if matches!(name, "Add(_,_)" | "Sub(_,_)" | "Mul(_,_)") {
        let [left, right] = children else {
            return Err("invalid arithmetic operands");
        };
        let (source, value, reversed) = if let Some(value) = constants[*right] {
            (*left, value, false)
        } else if let Some(value) = constants[*left] {
            (*right, value, true)
        } else {
            return Ok(None);
        };
        let (factor, offset) = match name {
            "Add(_,_)" => (1, value),
            "Sub(_,_)" if reversed => (u64::MAX, value),
            "Sub(_,_)" => (1, value.wrapping_neg()),
            _ => (value, 0),
        };
        return Ok(Some(Affine::new(constants, source, factor, offset)));
    }
    immediate(name, children, constants, architecture)
}

fn immediate(
    name: &str,
    children: &[usize],
    constants: &[Option<u64>],
    architecture: &str,
) -> Result<Option<Affine>, &'static str> {
    let Some((operation, arguments)) = name.split_once('(') else {
        return Ok(None);
    };
    if !matches!(
        operation,
        "AddImm"
            | "SubImm"
            | "MulImm"
            | "ShlImm"
            | "ShrUImm"
            | "ShrSImm"
            | "Zext"
            | "Sext"
            | "AndMask"
            | "ExtractBits"
    ) {
        return Ok(None);
    }
    let [source] = children else {
        return Err("invalid immediate operands");
    };
    let amount = arguments
        .strip_prefix("_,")
        .and_then(|value| value.strip_suffix(')'))
        .ok_or("invalid immediate")?;
    let signed = || {
        amount
            .parse::<i32>()
            .map(|value| i64::from(value) as u64)
            .map_err(|_| "invalid signed immediate")
    };
    let (factor, offset) = match operation {
        "AddImm" => (1, signed()?),
        "MulImm" => (signed()?, 0),
        "SubImm" => (
            1,
            u64::from(
                amount
                    .parse::<u32>()
                    .map_err(|_| "invalid unsigned immediate")?,
            )
            .wrapping_neg(),
        ),
        "ShlImm" => (1u64 << shift(amount, 63)?, 0),
        "ShrUImm" | "ShrSImm" | "AndMask" => {
            shift(amount, 63)?;
            return Ok(None);
        }
        "Zext" | "Sext" if matches!(amount, "8" | "16" | "32") => return Ok(None),
        "ExtractBits" if architecture == "arm64" => {
            let (start, width) = amount.split_once(',').ok_or("invalid bit field")?;
            let start = start.parse::<u8>().map_err(|_| "invalid start")?;
            if start >= 64 {
                return Err("invalid start");
            }
            shift(width, 64 - start)?;
            return Ok(None);
        }
        _ => return Err("invalid scalar immediate"),
    };
    Ok(Some(Affine::new(constants, *source, factor, offset)))
}

// Derive the expected pair from the register subtraction. Looking only
// at immediates that survived serialization would miss a deleted choice.
fn paired_magnitude(architecture: &str, magnitude: u64) -> bool {
    match architecture {
        "x86_64" => (1..=0x7fff_ffff).contains(&magnitude),
        "arm64" => {
            (1..=4095).contains(&magnitude)
                || (magnitude & 4095 == 0 && (1..=4095).contains(&(magnitude >> 12)))
        }
        _ => false,
    }
}

pub(super) fn check(graph: &Graph, architecture: &str) -> Result<(usize, usize), &'static str> {
    let mut constants = vec![None; graph.classes.len()];
    for (choices, slot) in graph.classes.iter().zip(&mut constants) {
        for choice in choices {
            if let Some(value) = literal(choice)?
                && slot.replace(value).is_some_and(|old| old != value)
            {
                return Err("conflicting constants");
            }
        }
    }
    let mut compared = 0;
    let mut pairs = 0;
    let mut available = Vec::new();
    let mut expressions = Vec::new();
    for choices in &graph.classes {
        expressions.clear();
        available.clear();
        for choice in choices {
            if let [source] = choice.children.as_slice()
                && choice.bytes.is_some()
                && (opcode(choice).starts_with("AddImm(") || opcode(choice).starts_with("SubImm("))
            {
                available.push((*source, opcode(choice)));
            }
        }
        available.sort_unstable();
        for choice in choices {
            if let Some(affine) = expression(choice, &constants, architecture)? {
                expressions.push(affine);
                if opcode(choice) == "Sub(_,_)"
                    && let [source, literal] = choice.children.as_slice()
                    && constants[*source].is_none()
                    && let Some(magnitude) = constants[*literal]
                    && paired_magnitude(architecture, magnitude)
                {
                    for required in [
                        format!("SubImm(_,{magnitude})"),
                        format!("AddImm(_,-{magnitude})"),
                    ] {
                        if available
                            .binary_search(&(*source, required.as_str()))
                            .is_err()
                        {
                            return Err("missing subtraction alternative for original source");
                        }
                    }
                    pairs += 1;
                }
            }
        }
        // Different sources can be related through another class. No claim
        // about those pairs is possible from their local coefficients alone.
        expressions.sort_unstable();
        for pair in expressions.windows(2) {
            if pair[0].source == pair[1].source {
                if pair[0] != pair[1] {
                    return Err("conflicting affine expressions");
                }
                compared += 1;
            }
        }
    }
    Ok((compared, pairs))
}

#[cfg(test)]
mod tests {
    use super::super::graph;
    use super::check;

    #[test]
    fn removing_a_subtraction_choice_cannot_improve_the_score() {
        for (arch, magnitude, eligible) in [
            ("x86_64", 1u64, true),
            ("x86_64", 2147483647, true),
            ("x86_64", 2147483648, false),
            ("arm64", 0, false),
            ("arm64", 4095, true),
            ("arm64", 4096, true),
            ("arm64", 4097, false),
            ("arm64", 4095 << 12, true),
            ("arm64", 4096 << 12, false),
        ] {
            let inspect = |forms: &str| {
                let key =
                    format!("0 Sub(_,_)~1@4,1,2{forms}|input~0@0|Const({magnitude})~1@4|input~0@0");
                check(&graph(&key), arch)
            };
            assert_eq!(inspect("").is_err(), eligible);
            if eligible {
                let add = format!(";AddImm(_,-{magnitude})~1@4,1");
                let subtract = format!(";SubImm(_,{magnitude})~1@4,1");
                assert_eq!(inspect(&format!("{add}{subtract}")).unwrap().1, 1);
                assert!(inspect(&add).is_err());
                assert!(inspect(&subtract).is_err());
                assert!(inspect(&format!("{subtract}{}", add.replace("@4,1", "@4,3"))).is_err());
                assert!(inspect(&format!("{add}{}", subtract.replace("@4,1", "@?,1"))).is_err());
            }
        }
    }

    #[test]
    fn conflicting_literals_are_not_a_choice_even_when_both_cost_five_bytes() {
        assert!(check(&graph("0 Const(0)~1@5;Const(1)~1@5"), "x86_64").is_err());
    }

    #[test]
    fn reject_bad_immediates_even_on_unselected_alternatives() {
        for operation in [
            "ShlImm(_,64)",
            "ShrSImm(_,0)",
            "ShrUImm(_,256)",
            "Zext(_,7)",
            "Sext(_,64)",
            "AndMask(_,0)",
            "MulImm(_,2147483648)",
            "AddImm(_,-2147483649)",
        ] {
            let key = format!("0 input~0@0;{operation}~1@7,1|input~0@0");
            assert!(check(&graph(&key), "x86_64").is_err(), "{key}");
        }
        let scaled = graph("0 AddShiftedLeft{base:_,index:_,shift:4}~1@4,1,2|input~0@0|input~0@0");
        assert!(check(&scaled, "x86_64").is_err());
        assert!(check(&scaled, "arm64").is_ok());
    }

    #[test]
    fn check_shifted_operation_shape_price_and_product_coefficient() {
        let correct = "0 Mul(_,_)~3@4,1,2;ShiftedAlu{op:Subtract,dir:Left,lhs:_,rhs:_,shift:3}~1@4,1,1|input~0@0|Const(18446744073709551609)~1@4";
        assert_eq!(check(&graph(correct), "arm64"), Ok((1, 0)));
        assert!(check(&graph(correct), "x86_64").is_err());
        for (field, wrong) in [
            ("Subtract", "Add"),
            ("Subtract", "Unknown"),
            ("Left", "Unknown"),
            ("shift:3", "shift:4"),
            ("@4,1,1", "@3,1,1"),
        ] {
            let altered = correct.replace(field, wrong);
            assert!(check(&graph(&altered), "arm64").is_err(), "{altered}");
        }
    }

    #[test]
    fn compare_wrapping_factors_and_offsets_on_the_same_source() {
        for (factor, valid) in [(65536, true), (65537, false)] {
            let key = format!("0 MulImm(_,{factor})~3@7,1;ShlImm(_,16)~1@7,1|input~0@0");
            assert_eq!(check(&graph(&key), "x86_64").is_ok(), valid);
        }
        for (offset, valid) in [(-1, true), (1, false)] {
            let key = format!("0 AddImm(_,{offset})~1@4,1;SubImm(_,1)~1@4,1|input~0@0");
            assert_eq!(check(&graph(&key), "arm64").is_ok(), valid);
        }
        let wrapped = graph("0 Const(0)~1@5;AddImm(_,1)~1@4,1|Const(18446744073709551615)~1@10");
        assert!(check(&wrapped, "x86_64").is_ok());
    }
}
