//! Verify a restricted copy propagation independently of value equality.
//! Reconstruct classes from original rows, retaining each distinct external
//! register. The proposal uses the first leaf. The placed code must use
//! the unique last surviving leaf, then the first demanded copy exclusively.
use super::{Check, Invalid, Premises, Row, bytes, rows};
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq)]
enum Expression {
    Input(u32),
    Zero,
    Subtract(u32, u32),
}

fn price(row: &Row<'_>, copy: u32) -> Check<u32> {
    let price = match (row.kind, row.reads.as_slice()) {
        ("CopyI64", [_]) => copy,
        ("WrappingSubtractI64", [_, _]) => {
            if copy == 3 {
                6
            } else {
                4
            }
        }
        ("MaterializeI64{value:Unsigned(0)}" | "MaterializeI64{value:Signed(0)}", []) => {
            if copy == 3 { 5 } else { 4 }
        }
        _ => return Err(Invalid("unproved copy expression")),
    };
    if row.bytes != Some(price) {
        return Err(Invalid("wrong transfer price"));
    }
    Ok(price)
}

pub(crate) fn verify(
    witness: &str,
    width: usize,
    observation: &str,
    premises: &Premises,
) -> Check<()> {
    let fields = witness.split('!').collect::<Vec<_>>();
    let [class, live, _, incoming, external, emitted] = fields.as_slice() else {
        return Err(Invalid("missing transfer witness"));
    };
    let copy = match (premises.flags, *class) {
        (Some("RegisterUnitId(96)"), "0") => 3,
        (Some("RegisterUnitId(97)"), "0") => 4,
        _ => return Err(Invalid("unknown scalar transfer class")),
    };
    let fields = observation.splitn(4, ' ').collect::<Vec<_>>();
    let ["rewrite", before, after, payload] = fields.as_slice() else {
        return Err(Invalid("expected rewrite"));
    };
    let original = rows(incoming, class, live, premises.flags)?;
    let retained = rows(emitted, class, live, premises.flags)?;
    if original.len() != width || width > 256 || retained.len() > width {
        return Err(Invalid("invalid transfer span"));
    }
    let units = live
        .strip_prefix('[')
        .and_then(|text| text.strip_suffix(']'))
        .ok_or(Invalid("invalid live units"))?;
    for unit in units.split_terminator(',') {
        unit.strip_prefix("RegisterUnitId(")
            .and_then(|text| text.strip_suffix(')'))
            .and_then(|number| number.parse::<u32>().ok())
            .ok_or(Invalid("invalid live unit"))?;
    }
    if retained.iter().any(|row| row.uses != 0) {
        return Err(Invalid("retained row claims original uses"));
    }
    // The first placed row carries the set of references for the whole
    // rewrite. Each later output must retain its own original list.
    let mut references = incoming
        .split_terminator(';')
        .flat_map(|row| row.split('~').next_back().unwrap().split_terminator(','))
        .collect::<Vec<_>>();
    references.sort_unstable();
    references.dedup();
    for (index, record) in emitted.split_terminator(';').enumerate() {
        let found = record.split('~').next_back().unwrap();
        if index == 0 {
            let mut actual = found.split_terminator(',').collect::<Vec<_>>();
            actual.sort_unstable();
            if actual != references {
                return Err(Invalid("wrong transfer references"));
            }
        } else {
            let id = record.split('~').next();
            let mut originals = incoming
                .split_terminator(';')
                .filter(|text| text.split('~').next() == id);
            if originals.next().and_then(|row| row.split('~').next_back()) != Some(found)
                || originals.next().is_some()
            {
                return Err(Invalid("changed output references"));
            }
        }
    }
    for text in [incoming, emitted] {
        for instruction in text.split_terminator(';') {
            let fields = instruction.split('~').collect::<Vec<_>>();
            let clobbers = if copy == 3 && fields[1] == "WrappingSubtractI64" {
                "[RegisterUnitId(96)]"
            } else {
                "[]"
            };
            if fields[7] != clobbers {
                return Err(Invalid("wrong transfer effects"));
            }
        }
    }
    // A single select with two independently proved identical literals
    // has tied cutoffs. Require both leaves in operand order and the
    // first arm in both the proposal and the final copy.
    if let ([select], [placed]) = (original.as_slice(), retained.as_slice())
        && matches!(
            select.kind,
            "SelectI64{condition:Equal}" | "SelectI64{condition:NotEqual}"
        )
        && let [left, right] = select.reads.as_slice()
        && left != right
        && select.uses > 0
        && copy == 3
    {
        let literal = |register| {
            premises
                .literals
                .iter()
                .find_map(|&(source, bits, _)| (source == register).then_some(bits))
        };
        let bits = literal(*left).ok_or(Invalid("unproven first arm"))?;
        if literal(*right) != Some(bits)
            || bits > u64::from(u32::MAX)
            || select.bytes != Some(7)
            || *before != "7"
            || *after != "3"
            || placed.kind != "CopyI64"
            || price(placed, copy)? != 3
            || placed.destination != select.destination
            || placed.reads != [*left]
            || incoming.split('~').next() != emitted.split('~').next()
            || format!("{left},{right},") != *external
            || format!("1/,0,0 0 Const({bits})~1@5;input~0@0;input~0@0") != *payload
        {
            return Err(Invalid("wrong select transfer"));
        }
        return Ok(());
    }
    let mut state = Vec::new();
    let mut sources = Vec::new();
    let mut outputs = Vec::new();
    let mut classes = Vec::new();
    let mut roots = Vec::new();
    let mut initial = 0;
    for (position, row) in original.iter().enumerate() {
        initial += price(row, copy)?;
        for &source in &row.reads {
            if state.iter().any(|&(number, _)| number == source) {
                continue;
            }
            let value = if premises
                .literals
                .iter()
                .any(|&(input, bits, _)| input == source && bits == 0)
            {
                Expression::Zero
            } else {
                Expression::Input(source)
            };
            state.push((source, value));
            sources.push((source, value));
        }
        let value = match row.reads.as_slice() {
            [] => Expression::Zero,
            [source] => state.iter().find(|item| item.0 == *source).unwrap().1,
            [left, right] => Expression::Subtract(*left, *right),
            _ => unreachable!(),
        };
        if state.iter().any(|item| item.0 == row.destination) {
            return Err(Invalid("redefined transfer register"));
        }
        state.push((row.destination, value));
        let internal = original
            .iter()
            .flat_map(|other| &other.reads)
            .filter(|&&source| source == row.destination)
            .count();
        if row.uses < internal {
            return Err(Invalid("missing transfer reads"));
        }
        if row.uses > internal {
            let root = classes
                .iter()
                .position(|&prior| prior == value)
                .unwrap_or(classes.len());
            if root == classes.len() {
                classes.push(value);
            }
            roots.push(root);
            outputs.push((row.destination, position));
        }
    }
    if outputs.len() != retained.len() || sources.iter().any(|(_, value)| !classes.contains(value))
    {
        return Err(Invalid("incomplete transfer roots"));
    }
    let mut choices = Vec::new();
    let mut leaves = String::new();
    let mut limits = String::new();
    let mut graph = Vec::new();
    let mut expected = Vec::new();
    let mut merged = false;
    let first = |index| roots.iter().position(|&root| root == index).unwrap();
    for &value in &classes {
        let mut alternatives = Vec::new();
        let mut latest = None;
        let mut tied = false;
        for &(register, source) in &sources {
            if source != value {
                continue;
            }
            let last = original
                .iter()
                .rposition(|row| row.reads.contains(&register))
                .unwrap();
            let limit = outputs.partition_point(|&(_, position)| position < last);
            write!(leaves, "{register},").unwrap();
            write!(limits, ",{limit}").unwrap();
            alternatives.push("input~0@0".to_string());
            if latest.is_none_or(|(prior, _)| prior < limit) {
                latest = Some((limit, register));
                tied = false;
            } else if latest.is_some_and(|(prior, _)| prior == limit) {
                tied = true;
            }
        }
        if tied {
            return Err(Invalid("ambiguous surviving input"));
        }
        let action = match value {
            Expression::Subtract(left, right) => {
                let operand = |register| {
                    sources
                        .iter()
                        .find(|item| item.0 == register)
                        .and_then(|item| classes.iter().position(|value| *value == item.1))
                        .ok_or(Invalid("unbound subtraction operand"))
                };
                let left = operand(left)?;
                let right = operand(right)?;
                let cost = if copy == 3 { 6 } else { 4 };
                alternatives.push(format!("Sub(_,_)~1@{cost},{left},{right}"));
                (
                    "WrappingSubtractI64",
                    vec![outputs[first(left)].0, outputs[first(right)].0],
                )
            }
            Expression::Input(_) | Expression::Zero => {
                if value == Expression::Zero {
                    merged = alternatives.len() > 1;
                    let cost = if copy == 3 { 5 } else { 4 };
                    alternatives.insert(0, format!("Const(0)~1@{cost}"));
                }
                let (_, source) = latest.ok_or(Invalid("missing raw input"))?;
                ("CopyI64", vec![source])
            }
        };
        expected.push(action);
        choices.push(usize::from(value == Expression::Zero).to_string());
        graph.push(alternatives.join(";"));
    }
    let root_list = roots
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",");
    if !merged
        || leaves != *external
        || format!(
            "{}/{limits} {root_list} {}",
            choices.join(","),
            graph.join("|")
        ) != *payload
    {
        return Err(Invalid("changed transfer graph or leaf identity"));
    }
    // Check the placed dataflow, independently of the proposal. Independent
    // outputs may be interleaved. A raw use must precede every conflicting
    // write, and any use of a placed result must follow its definition.
    let mut written = Vec::new();
    let mut total = 0;
    for row in &retained {
        total += price(row, copy)?;
        let index = outputs
            .iter()
            .position(|item| item.0 == row.destination)
            .ok_or(Invalid("unknown transfer output"))?;
        let identity = |text: &str| text.split('~').next().and_then(|id| id.parse::<u32>().ok());
        let source_id = identity(
            incoming
                .split_terminator(';')
                .nth(outputs[index].1)
                .unwrap(),
        );
        let retained_id = identity(emitted.split_terminator(';').nth(written.len()).unwrap());
        if source_id.is_none() || source_id != retained_id {
            return Err(Invalid("wrong output identity"));
        }
        let root = roots[index];
        let primary = first(root);
        let reuse = ("CopyI64", vec![outputs[primary].0]);
        let action = if primary == index {
            &expected[root]
        } else {
            &reuse
        };
        if row.kind != action.0 || row.reads != action.1 || written.contains(&index) {
            return Err(Invalid("unauthorized transfer"));
        }
        for source in &row.reads {
            if let Some(producer) = outputs.iter().position(|item| item.0 == *source) {
                if !written.contains(&producer) {
                    return Err(Invalid("transfer precedes definition"));
                }
            } else {
                let last = original
                    .iter()
                    .rposition(|other| other.reads.contains(source))
                    .ok_or(Invalid("unknown raw source"))?;
                if written
                    .iter()
                    .any(|&prior: &usize| outputs[prior].1 >= last)
                {
                    return Err(Invalid("overwritten transfer source"));
                }
            }
        }
        written.push(index);
    }
    if total >= initial || bytes(before) != Some(initial) || bytes(after) != Some(total) {
        return Err(Invalid("unproved transfer saving"));
    }
    Ok(())
}
