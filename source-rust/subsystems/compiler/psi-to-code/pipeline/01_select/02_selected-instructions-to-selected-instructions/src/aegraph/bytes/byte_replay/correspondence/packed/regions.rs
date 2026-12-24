// Replays multi-instruction flat packed regions using hash-consed, bank-typed `Term` IDs.
// We execute incoming and retained rows in their respective register banks, verify the
// single-choice graph structure and leaf lifetimes from the demanded outputs downward, and
// check instruction ID preservation, live-input overlap, and scratch liveness. When
// AArch64 direct scalar literal premises are present on a rewrite, we delegate graph and
// transfer authorization to `literal_transfers::verify`.
//
// Scope boundary: the only algebraic law applied here is commutation of the four unsigned
// `U32x4` lane operations (`and`, `or`, `xor`, `add`). Copies preserve exact input terms
// and register banks, and scalar zero (`Term::Scalar(0)`) stays distinct from `VectorZero`.
use super::super::{Row, bytes, graph};
use super::{Check, Invalid, Unsupported, rows};

#[path = "regions/literal_transfers.rs"]
mod literal_transfers;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Input(u32, bool), // (register_id, is_vector_bank); distinct banks never alias.
    Scalar(u16),      // Low-halfword scalar constant materialized in bank 0.
    VectorZero,       // 128-bit all-zero vector (`PackedMaterializeZero`).
    Lanes(&'static str, usize, usize), // (canonical_op, min_child_term, max_child_term) via commutation.
}

impl Term {
    fn vector(self) -> bool {
        !matches!(self, Self::Input(_, false) | Self::Scalar(_))
    }
}

fn row_list<'text>(text: &'text str, vector: &str, live: &str) -> Check<Vec<Row<'text>>> {
    let mut result = Vec::new();
    for record in text.split_terminator(';') {
        let mut fields = record.split('~');
        let kind = fields.nth(1).ok_or(Invalid("missing packed opcode"))?;
        if fields.skip(3).take(3).any(|units| units != "[]") {
            return Err(Invalid("unexpected packed effects"));
        }
        let class = if kind.starts_with("Packed") {
            vector
        } else {
            "0"
        };
        result.extend(rows(record, class, live, None)?);
    }
    Ok(result)
}

// Obtain names independently of the producer. U32x4 addition is four
// additions modulo 2^32. In particular it is not a word-wide add.
fn operation(kind: &str) -> Check<&'static str> {
    match kind {
        "PackedBitAndU32x4Reg" => Ok("VecAndU32x4(_,_)~2"),
        "PackedBitOrU32x4Reg" => Ok("VecOrU32x4(_,_)~2"),
        "PackedBitXorU32x4Reg" => Ok("VecXorU32x4(_,_)~2"),
        "PackedAddU32x4Reg" => Ok("VecAddU32x4(_,_)~2"),
        _ => Err(Unsupported),
    }
}
fn execute(
    instructions: &[Row<'_>],
    terms: &mut Vec<Term>,
    inputs: &mut Vec<(u32, usize)>,
    original: bool,
    x86: bool,
    price: &str,
) -> Check<Vec<(u32, usize)>> {
    let mut state = Vec::<(u32, usize)>::new();
    let mut total = 0;
    for row in instructions {
        if original {
            for &source in &row.reads {
                if !state
                    .iter()
                    .chain(inputs.iter())
                    .any(|item| item.0 == source)
                {
                    inputs.push((source, terms.len()));
                    terms.push(Term::Input(source, row.kind.starts_with("Packed")));
                }
            }
        }
        if state
            .iter()
            .chain(inputs.iter())
            .any(|item| item.0 == row.destination)
        {
            return Err(Invalid("packed redefinition"));
        }
        let read = |number: u32| -> Check<usize> {
            let index = state
                .iter()
                .chain(inputs.iter())
                .find(|item| item.0 == number)
                .ok_or(Invalid("unknown packed source"))?
                .1;
            if terms[index].vector() != row.kind.starts_with("Packed") {
                return Err(Invalid("changed value bank"));
            }
            Ok(index)
        };
        let (term, cost) = match (row.kind, row.reads.as_slice()) {
            ("PackedMaterializeZero", []) => (Term::VectorZero, 4),
            ("PackedCopy128Reg" | "CopyI64", [source]) => (
                terms[read(*source)?],
                if x86 && row.kind == "CopyI64" { 3 } else { 4 },
            ),
            (kind, []) => {
                let value = [
                    "MaterializeI64{value:Unsigned(",
                    "MaterializeI64{value:Signed(",
                ]
                .into_iter()
                .find_map(|prefix| {
                    kind.strip_prefix(prefix)?
                        .strip_suffix(")}")?
                        .parse::<u16>()
                        .ok()
                })
                .ok_or(Unsupported)?;
                (Term::Scalar(value), if x86 { 5 } else { 4 })
            }
            (kind, [left, right]) => {
                let left = read(*left)?;
                let right = read(*right)?;
                (
                    Term::Lanes(operation(kind)?, left.min(right), left.max(right)),
                    4,
                )
            }
            _ => return Err(Unsupported),
        };
        if row.bytes != Some(cost) {
            return Err(Invalid("packed row cost"));
        }
        total += cost;
        let index = terms
            .iter()
            .position(|&other| other == term)
            .unwrap_or(terms.len());
        if index == terms.len() {
            terms.push(term);
        }
        state.push((row.destination, index));
    }
    if bytes(price) != Some(total) {
        return Err(Invalid("packed cost sum"));
    }
    Ok(state)
}

fn verify_graph(
    payload: &str,
    external: &str,
    terms: &[Term],
    outputs: &[(usize, u32, usize)],
    incoming: &[Row<'_>],
    x86: bool,
) -> Check<()> {
    let (proposal, key) = payload
        .split_once(' ')
        .ok_or(Invalid("missing packed graph"))?;
    let (picks, cutoffs) = proposal.split_once('/').ok_or(Invalid("packed cutoffs"))?;
    let graph = graph(key);
    if graph.classes.len() > 512 || graph.classes.iter().any(|choices| choices.len() != 1) {
        return Err(Unsupported);
    }
    let mut leaves = external.split_terminator(',');
    if !cutoffs.is_empty() && (!cutoffs.starts_with(',') || cutoffs.ends_with(',')) {
        return Err(Invalid("bad packed cutoff encoding"));
    }
    let mut limits = cutoffs
        .strip_prefix(',')
        .unwrap_or(cutoffs)
        .split_terminator(',');
    if picks.split(',').ne(graph.classes.iter().map(|_| "0")) || outputs.len() != graph.roots.len()
    {
        return Err(Invalid("packed proposal"));
    }
    // Bind every class by descending from the demanded results. A shared
    // child must have the very same term at every occurrence.
    let mut assigned = vec![None; graph.classes.len()];
    let mut pending = graph
        .roots
        .iter()
        .copied()
        .zip(outputs.iter().map(|item| item.2))
        .collect::<Vec<_>>();
    while let Some((class, index)) = pending.pop() {
        let prior = assigned
            .get_mut(class)
            .ok_or(Invalid("missing packed class"))?;
        if let Some(other) = prior {
            if index != *other {
                return Err(Invalid("packed class aliases different terms"));
            }
            continue;
        }
        *prior = Some(index);
        let form = &graph.classes[class][0];
        let (name, cost) = match terms[index] {
            Term::Lanes(name, left, right) => {
                let [first, second] = form.children.as_slice() else {
                    return Err(Invalid("packed arity"));
                };
                pending.extend([(*first, left), (*second, right)]);
                (name.to_owned(), 4)
            }
            Term::VectorZero => ("VecZero~1".into(), 4),
            Term::Scalar(value) => (format!("Const({value})~1"), if x86 { 5 } else { 4 }),
            Term::Input(_, vector) => ((if vector { "vector~0" } else { "input~0" }).into(), 0),
        };
        if form.name.as_ref() != name.as_str()
            || form.bytes != Some(cost)
            || !matches!(terms[index], Term::Lanes(..)) && !form.children.is_empty()
        {
            return Err(Invalid("packed action differs"));
        }
    }
    let mut seen = Vec::new();
    for index in assigned {
        let index = index.ok_or(Invalid("unreachable packed form"))?;
        if seen.contains(&index) {
            return Err(Invalid("duplicate packed class"));
        }
        seen.push(index);
        if let Term::Input(source, _) = terms[index] {
            let last = incoming
                .iter()
                .rposition(|row| row.reads.contains(&source))
                .unwrap();
            let limit = outputs.partition_point(|item| item.0 < last);
            if leaves.next() != Some(source.to_string().as_str())
                || limits.next() != Some(limit.to_string().as_str())
            {
                return Err(Invalid("packed leaf or lifetime differs"));
            }
        }
    }
    if leaves.next().is_some() || limits.next().is_some() {
        return Err(Invalid("surplus packed bindings"));
    }
    Ok(())
}

pub(super) fn verify(
    vector_class: u16,
    witness: &str,
    width: usize,
    observation: &str,
) -> Check<[usize; 4]> {
    let fields = witness.split('!').collect::<Vec<_>>();
    let [class, live, constants, incoming, external, emitted] = fields.as_slice() else {
        return Err(Invalid("missing packed span"));
    };
    if *class != "0"
        || (!constants.is_empty() && (vector_class != 2 || !observation.starts_with("rewrite ")))
    {
        return Err(Unsupported);
    }
    let x86 = match vector_class {
        5 => true,
        2 => false,
        _ => return Err(Unsupported),
    };
    let fields = observation.splitn(4, ' ').collect::<Vec<_>>();
    let [mode, before, after, payload] = fields.as_slice() else {
        return Err(Invalid("missing packed proposal"));
    };
    let vector = vector_class.to_string();
    let original = row_list(incoming, &vector, live)?;
    if original.len() != width || width > 256 {
        return Err(Invalid("packed width"));
    }
    let mut terms = Vec::new();
    let mut inputs = Vec::new();
    let definitions = execute(&original, &mut terms, &mut inputs, true, x86, before)?;
    let mut outputs = Vec::new();
    for (position, row) in original.iter().enumerate() {
        let internal = original
            .iter()
            .flat_map(|other| &other.reads)
            .filter(|&&source| source == row.destination)
            .count();
        if row.uses < internal {
            return Err(Invalid("packed use count"));
        }
        if row.uses > internal {
            outputs.push((position, row.destination, definitions[position].1));
        }
    }
    if outputs.is_empty() {
        return Err(Unsupported);
    }
    if constants.is_empty() {
        verify_graph(payload, external, &terms, &outputs, &original, x86)?;
    }
    match (*mode, *emitted) {
        ("keep", "=") if before == after => {}
        ("rewrite", placed) if placed != "=" => {
            let retained = row_list(placed, &vector, live)?;
            if !constants.is_empty() {
                literal_transfers::verify(
                    constants,
                    (external, payload),
                    &original,
                    &retained,
                    &terms,
                    &inputs,
                    &mut outputs,
                )?;
            }
            if bytes(after).ok_or(Invalid("packed price"))?
                > bytes(before).ok_or(Invalid("packed price"))?
                || retained.len() > width
                || retained.iter().any(|row| row.uses != 0)
            {
                return Err(Invalid("packed rewrite span"));
            }
            let ids = |text: &str| -> Check<Vec<u32>> {
                let mut seen = Vec::new();
                for line in text.split_terminator(';') {
                    let field = line.split('~').next().unwrap();
                    let number = field
                        .parse::<u32>()
                        .map_err(|_| Invalid("invalid packed instruction id"))?;
                    if seen.contains(&number) || field != number.to_string() {
                        return Err(Invalid("ambiguous packed instruction id"));
                    }
                    seen.push(number);
                }
                Ok(seen)
            };
            let initial_ids = ids(incoming)?;
            let placed_ids = ids(placed)?;
            for (index, row) in retained.iter().enumerate() {
                if let Some(position) = original
                    .iter()
                    .position(|old| old.destination == row.destination)
                {
                    if original[position].kind.starts_with("Packed")
                        != row.kind.starts_with("Packed")
                        || initial_ids[position] != placed_ids[index]
                    {
                        return Err(Invalid("changed packed instruction or bank"));
                    }
                } else if initial_ids.contains(&placed_ids[index]) {
                    return Err(Invalid("reused packed instruction"));
                }
            }
            let results = execute(&retained, &mut terms, &mut inputs, false, x86, after)?;
            for &(_, register, expected) in &outputs {
                if !results.contains(&(register, expected)) {
                    return Err(Invalid("packed output differs"));
                }
            }
            for (index, row) in retained.iter().enumerate() {
                if !outputs.iter().any(|item| item.1 == row.destination)
                    && !retained[index + 1..]
                        .iter()
                        .any(|other| other.reads.contains(&row.destination))
                {
                    return Err(Invalid("unused packed scratch"));
                }
            }
            for &(source, _) in &inputs {
                let last = original
                    .iter()
                    .rposition(|row| row.reads.contains(&source))
                    .unwrap();
                if let Some(read) = retained.iter().rposition(|row| row.reads.contains(&source))
                    && outputs.iter().any(|&(position, destination, _)| {
                        position >= last
                            && retained[..read]
                                .iter()
                                .any(|row| row.destination == destination)
                    })
                {
                    return Err(Invalid("packed write overlaps raw input"));
                }
            }
        }
        _ => return Err(Invalid("packed decision")),
    }
    Ok([0; 4])
}

#[cfg(test)]
mod tests {
    use super::verify;
    #[test]
    fn scalar_and_vector_zero_have_different_output_banks() {
        let witness = concat!(
            "0![]!!",
            "10~MaterializeI64{value:Unsigned(0)}~1.0.Def,~1~4~[]~[]~[]~;",
            "11~PackedMaterializeZero~2.2.Def,~1~4~[]~[]~[]~;",
            "12~MaterializeI64{value:Unsigned(0)}~3.0.Def,~1~4~[]~[]~[]~;!!",
            "10~MaterializeI64{value:Unsigned(0)}~1.0.Def,~0~4~[]~[]~[]~;",
            "11~PackedMaterializeZero~2.2.Def,~0~4~[]~[]~[]~;",
            "12~CopyI64~1.0.Use,3.0.Def,~0~4~[]~[]~[]~;"
        );
        let graph = "rewrite 12 12 0,0/ 0,1,0 Const(0)~1@4|VecZero~1@4";
        verify(2, witness, 3, graph).unwrap();
        for changed in [
            graph.replace("0,1,0 ", "0,0,1 "),
            graph.replace("Const(0)", "Const(1)"),
            graph.replace("VecZero", "Const(0)"),
            graph.replace("@4", "@5"),
            graph.replace("0,0/", "1,0/"),
        ] {
            assert!(verify(2, witness, 3, &changed).is_err());
        }
        for changed in [
            witness.replace("1.0.Use", "2.0.Use"),
            witness.replace("1.0.Use", "7.0.Use"),
            witness.replace("Unsigned(0)", "Unsigned(1)"),
            witness.replace("2.2.Def", "2.0.Def"),
            witness.replace("~0~4~[]~[]~[]", "~0~4~[]~[]~[RegisterUnitId(0)]"),
        ] {
            assert!(verify(2, &changed, 3, graph).is_err());
        }
    }
    #[test]
    fn a_scratch_definition_cannot_change_the_original_bank() {
        let original = concat!(
            "0![]!!0~CopyI64~0.0.Use,1.0.Def,~1~4~[]~[]~[]~;",
            "1~CopyI64~1.0.Use,2.0.Def,~1~4~[]~[]~[]~;",
            "2~PackedMaterializeZero~3.2.Def,~1~4~[]~[]~[]~;!0,!"
        );
        let graph = "rewrite 12 12 0,0/,0 0,1 input~0@0|VecZero~1@4";
        let placed = concat!(
            "1~CopyI64~0.0.Use,2.0.Def,~0~4~[]~[]~[]~;",
            "4~PackedMaterializeZero~4.2.Def,~0~4~[]~[]~[]~;",
            "2~PackedCopy128Reg~4.2.Use,3.2.Def,~0~4~[]~[]~[]~;"
        );
        let check = |text: &str| verify(2, &format!("{original}{text}"), 3, graph);
        check(placed).unwrap();
        assert!(check(&placed.replace("4.2.", "1.2.")).is_err());
        assert!(check(&placed.replace("4~Packed", "bogus~Packed")).is_err());
        assert!(check(&placed.replace("4~Packed", "1~Packed")).is_err());
        assert!(check(&placed.replace("2~Packed", "5~Packed")).is_err());
    }

    #[test]
    fn packed_prices_and_choices_are_independently_bound() {
        let text = "0![]!!0~PackedBitXorU64x2Reg~0.5.Use,1.5.Use,2.5.Def,~1~4~[]~[]~[]~;!0,1,!=";
        let graph = "keep 4 4 0,0,0/,0,0 0 VecXorU64x2(_,_)~2@4,1,2|vector~0@0|vector~0@0";
        let check = |row: &str, key: &str| super::super::verify(5, row, 1, key);
        check(text, graph).unwrap();
        let rewrite = graph.replace("keep", "rewrite");
        let changed_id = text.replace(
            "!=",
            "!1~PackedBitXorU64x2Reg~0.5.Use,1.5.Use,2.5.Def,~0~4~[]~[]~[]~;",
        );
        check(&changed_id.replace("!1~", "!0~"), &rewrite).unwrap();
        assert!(check(&changed_id, &rewrite).is_err());
        assert!(check(&text.replacen("0!", "7!", 1), graph).is_err());
        assert!(
            check(
                &text.replace("~1~4~", "~1~5~"),
                &graph.replace("4 4", "5 5").replace("@4", "@5")
            )
            .is_err()
        );
        for altered in [
            graph.replace("0,0,0/", "1,0,0/"),
            graph.replace("~2@", "~9@"),
        ] {
            assert!(check(text, &altered).is_err());
        }
        let doubled = "0![]!!0~PackedCopy128Reg~1.2.Use,2.2.Def,~1~4~[]~[]~[]~;1~PackedAddU32x4Reg~1.2.Use,2.2.Use,3.2.Def,~1~4~[]~[]~[]~;!1,!=";
        let proposal = "keep 8 8 0,0/,0 0 VecAddU32x4(_,_)~2@4,1,1|vector~0@0";
        verify(2, doubled, 2, proposal).unwrap();
        assert!(verify(2, doubled, 2, &proposal.replace("/,0", "/0")).is_err());
        let split = "keep 8 8 0,0,0/,0,0 0 VecAddU32x4(_,_)~2@4,1,2|vector~0@0|vector~0@0";
        assert!(verify(2, &doubled.replace("!1,!", "!1,1,!"), 2, split).is_err());
    }

    #[test]
    fn nested_vector_actions_keep_each_leaf_operation_and_last_read() {
        let witness = concat!(
            "0![]!!",
            "6~PackedBitOrU32x4Reg~5.2.Use,6.2.Use,7.2.Def,~1~4~[]~[]~[]~;",
            "7~PackedBitXorU32x4Reg~4.2.Use,7.2.Use,8.2.Def,~1~4~[]~[]~[]~;!4,5,6,!="
        );
        let graph = "keep 8 8 0,0,0,0,0/,0,0,0 0 VecXorU32x4(_,_)~2@4,1,2|VecOrU32x4(_,_)~2@4,3,4|vector~0@0|vector~0@0|vector~0@0";
        verify(2, witness, 2, graph).unwrap();
        for changed in [
            graph.replace("VecOr", "VecAnd"),
            graph.replace("VecXor", "VecAdd"),
            graph.replace("VecXorU32x4", "VecXorU64x2"),
            graph.replace("4,1,2", "4,2,1"),
            graph.replace("4,3,4", "4,3,3"),
            graph.replace("/,0,0,0", "/,0,1,0"),
            graph.replace("vector~", "input~"),
        ] {
            assert!(verify(2, witness, 2, &changed).is_err());
        }
        for changed in [
            witness.replace("4,5,6,", "4,6,5,"),
            witness.replace("6.2.Use", "4.2.Use"),
            witness.replace("~1~4", "~0~4"),
            witness.replace("Xor", "And"),
        ] {
            assert!(verify(2, &changed, 2, graph).is_err());
        }
    }
}
