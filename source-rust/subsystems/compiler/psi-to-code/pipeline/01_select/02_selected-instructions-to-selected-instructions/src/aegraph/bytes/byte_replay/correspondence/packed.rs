// 128-bit packed-vector correspondence proofs. For single-instruction vector regions we
// check the opcode, 4-byte encoding cost, zero flag/implicit effects, ordered external
// leaf bindings, and exact single-choice graph shape directly; multi-instruction packed
// regions delegate to `regions::verify`, and mixed scalar-arithmetic regions with isolated
// vector zeros or copies are handled via `isolated`.
//
// Scope boundary: single-row proofs accept only pure 128-bit register operations without
// constant premises, and every packed lane operation treats its lanes independently (no
// carry across lanes, no mixing between scalar and vector banks).
#[path = "packed/isolated.rs"]
pub(super) mod isolated;
#[path = "packed/regions.rs"]
mod regions;
use super::{Check, Invalid, Unsupported, graph, rows};

pub(super) fn verify(
    vector_class: u16,
    witness: &str,
    width: usize,
    observation: &str,
) -> Check<[usize; 4]> {
    let fields = witness.split('!').collect::<Vec<_>>();
    let [scalar, live, constants, incoming, external, emitted] = fields.as_slice() else {
        return Err(Invalid("missing packed fields"));
    };
    if *scalar != "0" {
        return Err(Invalid("invalid scalar bank"));
    }
    if width > 1 {
        return regions::verify(vector_class, witness, width, observation);
    }
    if width != 1 || !constants.is_empty() {
        return Err(Unsupported);
    }
    for text in [*incoming, *emitted] {
        if text != "="
            && text
                .split_terminator(';')
                .any(|record| record.split('~').skip(5).take(3).any(|units| units != "[]"))
        {
            return Err(Invalid("unexpected packed effects"));
        }
    }
    let class = vector_class.to_string();
    let parse = |text| rows(text, &class, live, None);
    let original = parse(incoming)?;
    let [row] = original.as_slice() else {
        return Err(Invalid("packed span length"));
    };
    if row.reads.contains(&row.destination) || row.uses == 0 {
        return Err(Unsupported);
    }
    // A double read still has one external identity and one cutoff.
    let distinct = match row.reads.as_slice() {
        [first, second] if first == second => &row.reads[..1],
        _ => &row.reads,
    };
    let (operation, children): (&str, &[usize]) = match (row.kind, row.reads.as_slice()) {
        ("PackedMaterializeZero", []) => ("VecZero", &[]),
        ("PackedCopy128Reg", [_]) => ("vector", &[]),
        ("PackedBitAndU32x4Reg", [first, second]) if first != second => {
            ("VecAndU32x4(_,_)", &[1, 2])
        }
        ("PackedBitOrU32x4Reg", [first, second]) if first == second => ("vector", &[]),
        ("PackedBitOrU32x4Reg", [_, _]) => ("VecOrU32x4(_,_)", &[1, 2]),
        ("PackedAddU32x4Reg", [first, second]) => (
            "VecAddU32x4(_,_)",
            if first == second { &[1, 1] } else { &[1, 2] },
        ),
        ("PackedBitXorU64x2Reg", [first, second]) if first != second => {
            ("VecXorU64x2(_,_)", &[1, 2])
        }
        ("PackedBitXorU32x4Reg", [first, second]) if first != second => {
            ("VecXorU32x4(_,_)", &[1, 2])
        }
        ("PackedAddI16x8Reg", [first, second]) => (
            "VecAddI16x8(_,_)",
            if first == second { &[1, 1] } else { &[1, 2] },
        ),
        _ => return Err(Unsupported),
    };
    let leaves = distinct.iter().map(u32::to_string).collect::<Vec<_>>();
    let inputs = external.split_terminator(',').collect::<Vec<_>>();
    if inputs != leaves {
        return Err(Invalid("packed input order"));
    }
    let fields = observation.splitn(4, ' ').collect::<Vec<_>>();
    let [mode, before, after, payload] = fields.as_slice() else {
        return Err(Invalid("missing packed observation"));
    };
    let cost = row.bytes.ok_or(Unsupported)?;
    if cost != 4 || before != after || super::bytes(before) != Some(cost) {
        return Err(Invalid("packed byte total"));
    }
    match (*mode, *emitted) {
        ("keep", "=") => {}
        ("rewrite", text) => {
            let retained = parse(text)?;
            let [output] = retained.as_slice() else {
                return Err(Unsupported);
            };
            if !((output.kind == row.kind && output.reads == row.reads)
                || (operation == "vector"
                    && output.kind == "PackedCopy128Reg"
                    && output.reads == distinct))
                || output.uses != 0
                || incoming.split('~').next() != text.split('~').next()
                || output.destination != row.destination
                || output.bytes != row.bytes
            {
                return Err(Invalid("packed result differs"));
            }
        }
        _ => return Err(Invalid("packed decision")),
    }
    let (proposal, key) = payload
        .split_once(' ')
        .ok_or(Invalid("missing packed graph"))?;
    let (picks, cutoffs) = proposal
        .split_once('/')
        .ok_or(Invalid("missing packed cutoffs"))?;
    if cutoffs != ",0".repeat(inputs.len()) {
        return Err(Invalid("packed input cutoff"));
    }
    let region = graph(key);
    if picks.split(',').ne(region.classes.iter().map(|_| "0"))
        || region.roots != [0]
        || region.classes.len() != 1 + children.iter().max().copied().unwrap_or(0)
    {
        return Err(Invalid("packed graph shape"));
    }
    for (index, choices) in region.classes.iter().enumerate() {
        let [choice] = choices.as_slice() else {
            return Err(Unsupported);
        };
        let (name, latency) = choice
            .name
            .split_once('~')
            .ok_or(Invalid("missing packed latency"))?;
        let expected = if index == 0 { operation } else { "vector" };
        let edges = if index == 0 { children } else { &[] };
        let weight = match expected {
            "vector" => "0",
            "VecZero" => "1",
            _ => "2",
        };
        if latency != weight
            || name != expected
            || choice.children != edges
            || choice.bytes != Some(if expected == "vector" { 0 } else { cost })
        {
            return Err(Invalid("packed graph differs"));
        }
    }
    Ok([0; 4])
}

#[test]
fn packed_and_checks_both_input_bindings_and_the_lane_operation() {
    let witness = "0![RegisterUnitId(30),RegisterUnitId(31)]!!81~PackedBitAndU32x4Reg~89.2.Use,90.2.Use,91.2.Def,~1~4~[]~[]~[]~58,;!89,90,!=";
    let graph = "keep 4 4 0,0,0/,0,0 0 VecAndU32x4(_,_)~2@4,1,2|vector~0@0|vector~0@0";
    verify(2, witness, 1, graph).unwrap();
    for altered in [
        graph.replace("VecAnd", "VecOr"),
        graph.replace("U32x4", "U64x2"),
        graph.replace("4,1,2", "4,1,1"),
        graph.replace("~2@4", "~1@4"),
    ] {
        assert!(verify(2, witness, 1, &altered).is_err());
    }
    assert!(verify(2, &witness.replace("89,90,", "90,89,"), 1, graph).is_err());
}
