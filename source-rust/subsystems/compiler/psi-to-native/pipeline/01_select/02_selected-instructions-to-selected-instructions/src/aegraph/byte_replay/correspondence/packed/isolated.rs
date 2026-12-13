//! Independent packed-zero results beside scalar arithmetic. The two
//! banks must have disjoint producers and users. No scalar operation
//! is allowed to consume the vector term, even as an unused alternative.
mod prices;
use super::super::{Check, Graph, Invalid, Row, Unsupported, rows};

pub(in super::super) fn applies(text: &str) -> bool {
    let mut arithmetic = false;
    let mut zero = false;
    for record in text.split_terminator(';') {
        let Some(kind) = record.split('~').nth(1) else {
            return false;
        };
        if kind.starts_with("Packed") {
            if kind != "PackedMaterializeZero" {
                return false;
            }
            zero = true;
        } else if kind != "CopyI64" && !kind.starts_with("MaterializeI64{") {
            arithmetic = true;
        }
    }
    zero && arithmetic
}

pub(in super::super) fn read<'row>(
    text: &'row str,
    scalar: &str,
    vector: u16,
    live: &str,
    flags: Option<&str>,
) -> Check<Vec<Row<'row>>> {
    let vector = match (vector, flags, scalar) {
        (2, Some("RegisterUnitId(97)"), "0") => "2",
        (5, Some("RegisterUnitId(96)"), "0") => "5",
        _ => return Err(Invalid("invalid register banks")),
    };
    let mut instructions = Vec::new();
    for record in text.split_terminator(';') {
        let fields = record.split('~').collect::<Vec<_>>();
        if fields.len() != 9 {
            return Err(Invalid("bad mixed instruction"));
        }
        let kind = fields[1];
        let packed = kind == "PackedMaterializeZero";
        if !packed && kind.starts_with("Packed") {
            return Err(Unsupported);
        }
        let scalar_clobber = kind == "WrappingMultiplyI64"
            || kind.starts_with("ExactSubtractI64{")
            || kind.starts_with("WrappingMultiplyI64Immediate{")
            || kind.starts_with("BitwiseAndI64Mask{")
            || kind.starts_with("ShiftRightU64Immediate{")
            || kind.starts_with("ShiftLeftI64Immediate{");
        if !packed
            && !scalar_clobber
            && !matches!(kind, "CopyI64" | "ZeroExtendU32" | "MultiplyAddI64")
            && !kind.starts_with("MaterializeI64{")
            && !kind.starts_with("ExactAddI64Immediate{")
            && !kind.starts_with("AddShiftedLeftI64{")
        {
            return Err(Unsupported);
        }
        let expected = if scalar_clobber && vector == "5" {
            "[RegisterUnitId(96)]"
        } else {
            "[]"
        };
        if fields[5] != "[]" || fields[6] != "[]" || fields[7] != expected {
            return Err(Invalid("mixed instruction effects"));
        }
        let mut parsed = rows(record, if packed { vector } else { scalar }, live, flags)?;
        let row = parsed.pop().ok_or(Invalid("missing mixed instruction"))?;
        if packed && (!row.reads.is_empty() || row.bytes != Some(4)) {
            return Err(Invalid("packed zero operation"));
        }
        prices::instruction(kind, row.bytes, vector == "2")?;
        instructions.push(row);
    }
    Ok(instructions)
}

pub(in super::super) fn verify(
    original: &[Row<'_>],
    retained: &[Row<'_>],
    demands: &[(u32, usize)],
    graph: &Graph,
    class: u16,
) -> Check<()> {
    prices::alternatives(graph, class == 2)?;
    let vector_outputs = |sequence: &[Row<'_>]| {
        let mut outputs = sequence
            .iter()
            .filter(|row| row.kind == "PackedMaterializeZero")
            .map(|row| row.destination)
            .collect::<Vec<_>>();
        outputs.sort_unstable();
        outputs
    };
    let zeros = vector_outputs(original);
    if zeros != vector_outputs(retained)
        || original
            .iter()
            .chain(retained)
            .flat_map(|row| &row.reads)
            .any(|reg| zeros.contains(reg))
    {
        return Err(Invalid("mixed vector output changed"));
    }
    let mut vector = None;
    for (index, class) in graph.classes.iter().enumerate() {
        if class
            .iter()
            .any(|choice| choice.name.starts_with("Vec") || choice.name.starts_with("vector"))
        {
            let [form] = class.as_slice() else {
                return Err(Invalid("packed zero alternatives"));
            };
            if form.name != "VecZero~1"
                || !form.children.is_empty()
                || form.bytes != Some(4)
                || vector.replace(index).is_some()
            {
                return Err(Invalid("packed zero form"));
            }
        }
    }
    let vector = vector.ok_or(Invalid("missing vector result"))?;
    if graph
        .classes
        .iter()
        .flatten()
        .any(|form| form.children.contains(&vector))
        || graph
            .roots
            .iter()
            .zip(demands)
            .any(|(&root, (register, _))| (root == vector) != zeros.contains(register))
        || !graph.roots.contains(&vector)
    {
        return Err(Invalid("scalar and vector alias"));
    }
    Ok(())
}
#[test]
fn a_scalar_bank_cannot_admit_a_packed_zero_even_on_an_unused_edge() {
    use super::super::{Premises, verify};
    let scalar = "0![]!!0~MaterializeI64{value:Unsigned(0)}~0.0.Def,~1~4~[]~[]~[]~;!!=";
    let check = |witness, graph| verify(witness, 1, graph, &Premises::default(), false);
    assert!(check(scalar, "keep 4 4 0/ 0 Const(0)~1@4").is_ok());
    assert!(matches!(
        check(
            "0![]!!0~PackedMaterializeZero~0.0.Def,~1~4~[]~[]~[]~;!!=",
            "keep 4 4 0/ 0 VecZero~1@4",
        ),
        Err(Invalid("packed operation without a verified vector bank"))
    ));
    assert!(matches!(
        check(
            scalar,
            "keep 4 4 0,-/ 0 Const(0)~1@4;Sub(_,_)~1@4,1,1|VecZero~1@4",
        ),
        Err(Invalid("vector form in scalar graph"))
    ));
}

#[test]
fn scalar_flags_cannot_change_a_neighboring_zero_or_its_class() {
    use super::super::{Premises, verify};
    let premises = Premises {
        vector_class: Some(5),
        flags: Some("RegisterUnitId(96)"),
        ..Default::default()
    };
    for (witness, graph, facts) in [
        (
            "0![RegisterUnitId(28),RegisterUnitId(29),RegisterUnitId(30),RegisterUnitId(31)]!!0~CopyI64~0.0.Use,1.0.Def,~3~3~[]~[]~[]~;1~CopyI64~2.0.Use,4.0.Def,~1~3~[]~[]~[]~v1,;2~CopyI64~3.0.Use,5.0.Def,~1~3~[]~[]~[]~v2,;3~WrappingMultiplyI64~4.0.Use,5.0.Use,6.0.Def,~1~7~[]~[]~[RegisterUnitId(96)]~3,4,5,v5,v6,v7,;4~ShiftLeftI64Immediate{shift:2}~6.0.Use,7.0.Def,~1~7~[]~[]~[RegisterUnitId(96)]~6,7,v7,v8,v9,;5~MaterializeI64{value:Unsigned(64)}~8.0.Def,~1~5~[]~[]~[]~8,v10,;6~PackedMaterializeZero~10.5.Def,~1~4~[]~[]~[]~;!0,2,3,!0~CopyI64~0.0.Use,1.0.Def,~0~3~[]~[]~[]~3,4,5,6,7,8,v1,v2,v5,v6,v7,v8,v9,v10,;12~WrappingMultiplyI64~2.0.Use,3.0.Use,11.0.Def,~0~7~[]~[]~[RegisterUnitId(96)]~;4~WrappingMultiplyI64Immediate{immediate:4}~11.0.Use,7.0.Def,~0~4~[]~[]~[RegisterUnitId(96)]~6,7,v7,v8,v9,;5~MaterializeI64{value:Unsigned(64)}~8.0.Def,~0~5~[]~[]~[]~8,v10,;6~PackedMaterializeZero~10.5.Def,~0~4~[]~[]~[]~;",
            "rewrite 32 23 0,0,0,0,0,0,0/,0,1,1 0,1,2,3 input~0@0|MulImm(_,4)~3@4,4;ShlImm(_,2)~1@7,4|Const(64)~1@5|VecZero~1@4|Mul(_,_)~3@7,5,6|input~0@0|input~0@0",
            [0; 3],
        ),
        (
            "0![RegisterUnitId(28),RegisterUnitId(29),RegisterUnitId(30),RegisterUnitId(31)]!!58~ShiftRightU64Immediate{shift:1}~17.0.Use,50.0.Def,~1~6~[]~[]~[RegisterUnitId(96)]~72,73,v18,v73,v74,;59~ZeroExtendU32~50.0.Use,51.0.Def,~1~2~[]~[]~[]~v74,;60~BitwiseAndI64Mask{width:3}~51.0.Use,52.0.Def,~1~5~[]~[]~[RegisterUnitId(96)]~74,75,v74,v75,v76,;61~ShiftRightU64Immediate{shift:5}~17.0.Use,53.0.Def,~1~7~[]~[]~[RegisterUnitId(96)]~78,79,v18,v79,v80,;62~ZeroExtendU32~53.0.Use,54.0.Def,~1~2~[]~[]~[]~v80,;63~ExactAddI64Immediate{immediate:Unsigned(10),obligation:ObligationId(12),accepted_fact:AcceptedObligationFactIdentity([177,42,124,236,100,78,48,208,15,88,3,106,228,93,68,208,65,125,45,38,197,196,172,155,42,218,49,138,141,158,42,144])}~54.0.Use,55.0.Def,~1~4~[]~[]~[]~80,77,81,v78,v81,v82,o12,;64~PackedMaterializeZero~56.5.Def,~1~4~[]~[]~[]~82,;!17,!101~ShiftRightU64Immediate{shift:1}~17.0.Use,76.0.Def,~0~6~[]~[]~[RegisterUnitId(96)]~72,73,74,75,78,79,80,77,81,82,v18,v73,v74,v75,v76,v79,v80,v78,v81,v82,o12,;60~BitwiseAndI64Mask{width:3}~76.0.Use,52.0.Def,~0~5~[]~[]~[RegisterUnitId(96)]~74,75,v74,v75,v76,;102~ShiftRightU64Immediate{shift:5}~17.0.Use,77.0.Def,~0~7~[]~[]~[RegisterUnitId(96)]~;103~ZeroExtendU32~77.0.Use,78.0.Def,~0~2~[]~[]~[]~;63~ExactAddI64Immediate{immediate:Unsigned(10),obligation:ObligationId(12),accepted_fact:AcceptedObligationFactIdentity([177,42,124,236,100,78,48,208,15,88,3,106,228,93,68,208,65,125,45,38,197,196,172,155,42,218,49,138,141,158,42,144])}~78.0.Use,55.0.Def,~0~4~[]~[]~[]~80,77,81,v78,v81,v82,o12,;64~PackedMaterializeZero~56.5.Def,~0~4~[]~[]~[]~82,;",
            "rewrite 30 28 1,1,0,-,0,0,-,0,0/,1 0,1,2 AndMask(_,3)~1@5,3;AndMask(_,3)~1@5,4|Add(_,_)~1@4,5,6;AddImm(_,10)~1@4,5|VecZero~1@4|Zext(_,32)~1@2,4|ShrUImm(_,1)~1@6,7|Zext(_,32)~1@2,8|Const(10)~1@5|input~0@0|ShrUImm(_,5)~1@7,7",
            [1, 1, 0],
        ),
    ] {
        let check = |text: &str, plan: &str| verify(text, 7, plan, &premises, false);
        assert_eq!(check(witness, graph).unwrap(), facts);
        if witness.contains("WrappingMultiplyI64Immediate{immediate:4}") {
            let wrong_price = witness.replace(
                "WrappingMultiplyI64Immediate{immediate:4}",
                "ShiftLeftI64Immediate{shift:2}",
            );
            assert!(matches!(
                check(&wrong_price, graph),
                Err(Invalid("mixed instruction price"))
            ));
            let wrong_unused = graph.replace("ShlImm(_,2)~1@7", "ShlImm(_,2)~1@4");
            assert!(matches!(
                check(witness, &wrong_unused),
                Err(Invalid("mixed action price"))
            ));
        }
        for changed in [
            graph.replace("VecZero~1@4", "Const(0)~1@5"),
            graph.replace("VecZero~1@4", "VecZero~1@5"),
            graph.replace("VecZero~1@4", "VecZero~1@4,1"),
        ] {
            assert!(check(witness, &changed).is_err());
        }
        for changed in [
            witness.replace("~[RegisterUnitId(96)]~", "~[]~"),
            witness.replace(".5.Def", ".0.Def"),
            witness.replace("~0~4~[]~[]~[]~", "~0~4~[]~[]~[RegisterUnitId(96)]~"),
            witness.replace("PackedMaterializeZero", "MaterializeI64{value:Unsigned(0)}"),
        ] {
            assert!(check(&changed, graph).is_err());
        }
    }
}
