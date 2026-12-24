// Verifies target pricing, flag clobbers, and survival of the original binary operation
// alternative for single-instruction scalar ALU regions in `correspondence`.
use super::{Check, Graph, Invalid, Row, Unsupported};

// A demanded one-instruction region already witnesses the availability of its original
// register operation, so we check it even when the plan picks a folded constant. In an
// acyclic graph a result class containing an input cannot also refer to itself; graph
// evaluation below must prove that identity.
pub(super) fn check(
    original: &[Row<'_>],
    literals: &[(u32, u64, usize)],
    flags: Option<&str>,
    region: &Graph,
    leaves: &[(u32, usize)],
) -> Check<()> {
    let [row] = original else {
        return Ok(());
    };
    let [first, second] = row.reads.as_slice() else {
        return Ok(());
    };
    if row.uses == 0 {
        return Ok(());
    }
    // Low-register x86: LEA, or a three-byte copy followed by a
    // three-byte ALU operation or four-byte IMUL. ARM64 uses one word.
    let Some((name, weight, x86_bytes)) = (match row.kind {
        "WrappingAddI64" => Some(("Add(_,_)", "1", 4)),
        "WrappingSubtractI64" => Some(("Sub(_,_)", "1", 6)),
        "WrappingMultiplyI64" => Some(("Mul(_,_)", "3", 7)),
        "BitwiseAndI64" => Some(("And(_,_)", "1", 6)),
        "BitwiseOrI64" => Some(("Or(_,_)", "1", 6)),
        "BitwiseXorI64" => Some(("Xor(_,_)", "1", 6)),
        _ => None,
    }) else {
        return Ok(());
    };
    let Some(price) = (match flags {
        Some("RegisterUnitId(160)") => Some(x86_bytes),
        Some("RegisterUnitId(97)") => Some(4),
        _ => None,
    }) else {
        return Ok(());
    };
    if row.bytes != Some(price) {
        return Err(Invalid("binary instruction price"));
    }
    let &[root] = region.roots.as_slice() else {
        return Err(Invalid("missing binary root"));
    };
    let mut operands = [None; 2];
    let mut sources = leaves.iter();
    for (index, class) in region.classes.iter().enumerate() {
        for choice in class {
            if choice.name.as_ref() != "input~0" {
                continue;
            }
            let &(source, _) = sources.next().ok_or(Invalid("missing binary input"))?;
            if choice.bytes != Some(0) {
                return Err(Invalid("binary input price"));
            }
            if source == *first {
                operands[0] = Some(index);
            }
            if source == *second {
                operands[1] = Some(index);
            }
        }
    }
    // A copy chain can prove more than the selector knew. Without a
    // common class we cannot certify its shared literal alternatives.
    let literal = |register| {
        literals
            .iter()
            .find_map(|&(source, bits, producer)| (source == register).then_some((bits, producer)))
    };
    if first != second
        && literal(*first).is_some_and(|known| literal(*second) == Some(known))
        && (operands[0] != operands[1] || operands[0] == Some(root))
    {
        return Err(Unsupported);
    }
    if operands.contains(&Some(root)) {
        return Ok(());
    }
    let [Some(left), Some(right)] = operands else {
        return Err(Invalid("missing binary operand"));
    };
    let choices = region
        .classes
        .get(root)
        .ok_or(Invalid("missing binary class"))?;
    let mut found = false;
    for action in choices {
        if action.children != [left, right]
            && (row.kind == "WrappingSubtractI64" || action.children != [right, left])
        {
            continue;
        }
        let (opcode, latency) = action
            .name
            .split_once('~')
            .ok_or(Invalid("missing binary latency"))?;
        if opcode != name {
            continue;
        }
        if latency != weight || action.bytes != Some(price) {
            return Err(Invalid("binary action price or latency"));
        }
        found = true;
    }
    if !found {
        return Err(Invalid("missing original binary choice"));
    }
    Ok(())
}

pub(super) fn effects(kind: &str, flags: Option<&str>, clobbers: &str) -> Check<()> {
    let Some(expected) = (match kind {
        "WrappingAddI64" => Some("[]"),
        "WrappingSubtractI64"
        | "WrappingMultiplyI64"
        | "BitwiseAndI64"
        | "BitwiseOrI64"
        | "BitwiseXorI64" => match flags {
            Some("RegisterUnitId(160)") => Some("[RegisterUnitId(160)]"),
            Some("RegisterUnitId(97)") => Some("[]"),
            _ => None,
        },
        _ => None,
    }) else {
        return Ok(());
    };
    if clobbers != expected {
        return Err(Invalid("wrong binary clobbers"));
    }
    Ok(())
}
