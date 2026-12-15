//! Translate audited rows to closed Lean terms. The scalar correspondence
//! check independently validates the opcode, flag effects and proof tokens.
use super::{Row, literal_word, rows};
use std::fmt::Write;

fn exact(kind: &str, reads: &[u32]) -> String {
    let (operation, fields) = kind.split_once('{').unwrap();
    let (immediate, evidence) = fields.split_once("obligation:ObligationId(").unwrap();
    let (identity, digest) = evidence
        .strip_suffix("])}")
        .unwrap()
        .split_once("),accepted_fact:AcceptedObligationFactIdentity([")
        .unwrap();
    let identity = identity.parse::<u32>().unwrap();
    let digest: Vec<u8> = digest
        .split(',')
        .map(|byte| byte.parse().unwrap())
        .collect();
    assert_eq!(digest.len(), 32);
    let (name, right) = match reads {
        [_, right] if immediate.is_empty() => (operation, format!("(.reg {right})")),
        [_] => {
            let number = immediate
                .strip_prefix("immediate:")
                .unwrap()
                .strip_suffix(',')
                .unwrap();
            let bits = literal_word(&format!("MaterializeI64{{value:{number}}}")).unwrap();
            (
                operation.strip_suffix("Immediate").unwrap(),
                format!("(.imm {bits})"),
            )
        }
        _ => panic!("invalid exact operation"),
    };
    let subtract = match name {
        "ExactSubtractI64" => true,
        "ExactAddI64" => false,
        _ => panic!("unsupported exact opcode"),
    };
    format!(
        ".exact {subtract} ({identity} :: {digest:?}) {} {right}",
        reads[0]
    )
}

fn operation(row: &Row<'_>) -> String {
    match (row.kind, row.reads.as_slice()) {
        ("CopyI64", [source]) => format!(".move (.reg {source})"),
        (kind, []) if literal_word(kind).is_some() => {
            format!(".move (.imm {})", literal_word(kind).unwrap())
        }
        ("SignExtendI32", [source]) => format!(".sign32 {source}"),
        ("ZeroExtendU8", [source]) => format!(".mask {source} 255"),
        ("ZeroExtendU32", [source]) => format!(".mask {source} 4294967295"),
        (kind, [source]) if kind.starts_with("BitwiseAndI64Mask{width:") => {
            let width = kind
                .strip_prefix("BitwiseAndI64Mask{width:")
                .unwrap()
                .strip_suffix('}')
                .unwrap()
                .parse::<u32>()
                .unwrap();
            assert!((1..64).contains(&width));
            format!(".mask {source} {}", (1u64 << width) - 1)
        }
        ("BitwiseAndI64", [left, right]) => format!(".band {left} {right}"),
        ("BitwiseXorI64", [left, right]) => format!(".xor {left} {right}"),
        ("WrappingMultiplyI64", [left, right]) => format!(".mul {left} {right}"),
        ("WrappingAddI64", [left, right]) => format!(".add {left} (.reg {right})"),
        (kind, [source]) if kind.starts_with("WrappingAddI64Immediate{offset:") => {
            let offset = kind
                .strip_prefix("WrappingAddI64Immediate{offset:")
                .unwrap()
                .strip_suffix('}')
                .unwrap()
                .parse::<i64>()
                .unwrap();
            format!(".add {source} (.imm {})", offset as u64)
        }
        (kind, reads) if kind.starts_with("Exact") => exact(kind, reads),
        _ => panic!("no Lean semantics for {}", row.kind),
    }
}

fn program(sequence: &[Row<'_>]) -> String {
    let mut result = String::from("[");
    for (position, row) in sequence.iter().enumerate() {
        if position != 0 {
            result.push(',');
        }
        write!(result, "⟨{},{}⟩", row.destination, operation(row)).unwrap();
    }
    result.push(']');
    result
}

pub(super) fn statement(
    original: &[Row<'_>],
    live: &str,
    constants: &str,
    emitted: &str,
    mut hidden: Vec<u32>,
) -> String {
    let before = program(original);
    let mut inputs = Vec::new();
    let defined = |number| original.iter().any(|row| row.destination == number);
    for pair in constants.split_terminator(',') {
        let (register, bits) = pair.split_once('=').unwrap();
        let register = register.parse::<u32>().unwrap();
        let bits = bits.parse::<u64>().unwrap();
        if !defined(register) {
            inputs.push((register, bits));
        }
    }
    inputs.sort_unstable();
    inputs.dedup();
    assert!(inputs.windows(2).all(|pair| pair[0].0 != pair[1].0));
    let after = if emitted == "=" {
        before.clone()
    } else {
        let retained = rows(emitted, "0", live, None).unwrap();
        // Input::consume checked that every extra destination is fresh
        // beyond the complete function register inventory.
        hidden.extend(
            retained
                .iter()
                .map(|row| row.destination)
                .filter(|&destination| !defined(destination)),
        );
        program(&retained)
    };
    format!(
        "set_option linter.unusedSimpArgs false in\nexample : WordKernel.Preserves {before} {after} {hidden:?} {inputs:?} := WordKernel.sound _ _ _ _ (by intro state; simp [WordKernel.run, WordKernel.written, WordKernel.eval, WordKernel.operandValue, WordKernel.setup])"
    )
}
