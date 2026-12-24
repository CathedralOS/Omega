// Verifies restricted copy-propagation, equal-arm select, and isolated zero-group rewrites
// independently of general value equality by enforcing exact leaf survival and reference flow.
use super::{Check, Invalid, Premises, Row, bytes, rows};
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq)]
enum Expression {
    Input(u32),         // External virtual register without a shared literal proof.
    Literal(u64),       // Proved constant word shared across one or more inputs or local zeros.
    Subtract(u32, u32), // Original operand registers for a `WrappingSubtractI64` row.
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

// Use distinct low registers. x86 XOR and IMUL follow a three-byte
// copy. A positive low mask uses MOV ECX,EAX then AND ECX,imm8/32.
// Two separated, different nonzero halfwords ruled out as a repeated
// bit pattern need MOVZ/MOVK on ARM.
fn mixed_price(instructions: &[Row<'_>], copy: u32) -> Check<u32> {
    let mut total = 0;
    for row in instructions {
        let cost = match (row.kind, row.reads.as_slice()) {
            ("CopyI64", [_]) => copy,
            ("SelectI64{condition:Equal}" | "SelectI64{condition:NotEqual}", [_, _]) => {
                if copy == 3 { 7 } else { 4 }
            }
            ("BitwiseXorI64", [_, _]) => {
                if copy == 3 {
                    6
                } else {
                    4
                }
            }
            ("WrappingMultiplyI64", [_, _]) => {
                if copy == 3 {
                    7
                } else {
                    4
                }
            }
            (kind, [_]) => {
                let width = kind
                    .strip_prefix("BitwiseAndI64Mask{width:")
                    .and_then(|text| text.strip_suffix('}'))
                    .and_then(|text| text.parse::<u8>().ok())
                    .ok_or(Invalid("unproved transfer mask"))?;
                match (copy, width) {
                    (3, 1..=7) => 5,
                    (3, 8..=31) => 8,
                    (4, 1..=63) => 4,
                    _ => return Err(Invalid("unencodable transfer mask")),
                }
            }
            (kind, []) => {
                let bits = kind
                    .strip_prefix("MaterializeI64{value:Unsigned(")
                    .and_then(|text| text.strip_suffix(")}"))
                    .and_then(|text| text.parse::<u64>().ok())
                    .ok_or(Invalid("unproved transfer literal"))?;
                if copy == 3 {
                    if bits <= u64::from(u32::MAX) {
                        5
                    } else if bits < i64::from(i32::MIN) as u64 {
                        10
                    } else {
                        return Err(Invalid("unproved signed move"));
                    }
                } else if bits <= u64::from(u16::MAX) {
                    4
                } else if bits >> 48 == 0
                    && bits >> 32 != 0
                    && (bits >> 16) & 0xffff == 0
                    && bits & 0xffff != 0
                    && (bits & 0xffff) != (bits >> 32)
                    && bits & 0xffff != 0xffff
                    && bits >> 32 != 0xffff
                {
                    8
                } else {
                    return Err(Invalid("unproved wide move"));
                }
            }
            _ => return Err(Invalid("unknown mixed transfer operation")),
        };
        if row.bytes != Some(cost) {
            return Err(Invalid("wrong mixed operation price"));
        }
        total += cost;
    }
    Ok(total)
}

// A zero copy group may be interleaved with unrelated computation.
// Authorize only a closed group of demanded destinations. No retained
// computation may consume its raw producers or any of its copies.
// Ordinary symbolic replay still checks every surrounding instruction,
// the graph, prices, output positions, liveness and all other inputs.
fn isolated_zeros(
    original: &[Row<'_>],
    retained: &[Row<'_>],
    premises: &Premises,
    external: &str,
    payload: &str,
    copy: u32,
) -> Check<Vec<u32>> {
    let mut sources = Vec::new();
    let mut zeros = Vec::new();
    let mut outputs = Vec::new();
    let mut members = Vec::new();
    // A pair of proved zero arms consumed in the first instruction
    // have identical cutoffs. Require the original arm order and the
    // first arm as survivor. No later use of either arm is allowed.
    let selected = original.first().filter(|row| {
        matches!(
            row.kind,
            "SelectI64{condition:Equal}" | "SelectI64{condition:NotEqual}"
        )
    });
    if let Some(row) = selected
        && (row.reads.len() != 2
            || row.reads[0] == row.reads[1]
            || row.uses == 0
            || row.reads.iter().any(|&register| {
                !premises
                    .literals
                    .iter()
                    .any(|&(source, bits, _)| source == register && bits == 0)
                    || original[1..]
                        .iter()
                        .any(|other| other.reads.contains(&register))
            }))
    {
        return Err(Invalid("unproved tied arms"));
    }
    for (position, row) in original.iter().enumerate() {
        let mut zero_copy = false;
        for &register in &row.reads {
            if original.iter().any(|other| other.destination == register) {
                if zeros.contains(&register) {
                    if row.kind != "CopyI64" {
                        return Err(Invalid("computed use of group result"));
                    }
                    zero_copy = true;
                }
            } else if premises
                .literals
                .iter()
                .any(|&(input, bits, _)| input == register && bits == 0)
            {
                if !sources.contains(&register) {
                    sources.push(register);
                }
                match row.kind {
                    "CopyI64" => zero_copy = true,
                    // Only allow the group to disappear from a computation
                    // through an identity. Rechecking the word is mandatory.
                    "BitwiseXorI64" => (),
                    _ if position == 0 && selected.is_some() => zero_copy = true,
                    _ => return Err(Invalid("unproved use of external zero")),
                }
            }
        }
        if matches!(
            row.kind,
            "MaterializeI64{value:Unsigned(0)}" | "MaterializeI64{value:Signed(0)}"
        ) {
            zero_copy = true;
        }
        if zero_copy {
            zeros.push(row.destination);
        }
        let reads = original
            .iter()
            .flat_map(|other| &other.reads)
            .filter(|&&source| source == row.destination)
            .count();
        if row.uses > reads {
            if zero_copy {
                members.push(outputs.len());
            }
            outputs.push((row.destination, position));
        }
    }
    if selected.is_some_and(|row| sources != row.reads || members.first() != Some(&0))
        || sources.len() < 2
        || members.is_empty()
        || selected.is_none()
            && sources.iter().any(|&source| {
                !members
                    .iter()
                    .any(|&index| original[outputs[index].1].reads == [source])
            })
    {
        return Err(Invalid("incomplete zero group"));
    }
    let (proposal, key) = payload
        .split_once(' ')
        .ok_or(Invalid("missing group graph"))?;
    let graph = super::graph(key);
    if outputs.len() != graph.roots.len() {
        return Err(Invalid("group demand count"));
    }
    let primary = members[0];
    let root = graph.roots[primary];
    let class = graph
        .classes
        .get(root)
        .ok_or(Invalid("missing group root"))?;
    let inputs = graph.classes[..root]
        .iter()
        .flatten()
        .filter(|choice| choice.name.starts_with("input~"))
        .count();
    let leaves = external
        .split_terminator(',')
        .skip(inputs)
        .take(sources.len());
    let pick = proposal
        .split_once('/')
        .and_then(|(plan, _)| plan.split(',').nth(root));
    if leaves.ne(sources.iter().map(u32::to_string))
        || pick != Some("1")
        || class.len() != sources.len() + 1
        || class[0].name.as_ref() != "Const(0)~1"
        || class[0].bytes != Some(if copy == 3 { 5 } else { 4 })
        || class[1..]
            .iter()
            .any(|choice| choice.name.as_ref() != "input~0" || choice.bytes != Some(0))
        || class.iter().any(|choice| !choice.children.is_empty())
        || graph
            .classes
            .iter()
            .flatten()
            .any(|choice| choice.children.contains(&root))
        || graph
            .roots
            .iter()
            .enumerate()
            .any(|(index, &owner)| (owner == root) != members.contains(&index))
    {
        return Err(Invalid("changed zero group membership"));
    }
    let mut limits = sources
        .iter()
        .map(|&source| {
            let last = original
                .iter()
                .rposition(|row| row.reads.contains(&source))
                .unwrap();
            (
                outputs.partition_point(|&(_, position)| position < last),
                source,
            )
        })
        .collect::<Vec<_>>();
    limits.sort_unstable();
    let survivor = if let Some(row) = selected {
        row.reads[0]
    } else {
        let (limit, survivor) = limits.pop().unwrap();
        if limits.last().is_some_and(|&(other, _)| other == limit) {
            return Err(Invalid("ambiguous last zero"));
        }
        survivor
    };
    let destination = outputs[primary].0;
    for row in retained {
        if let Some(index) = outputs.iter().position(|item| item.0 == row.destination)
            && members.contains(&index)
        {
            let source = if index == primary {
                survivor
            } else {
                destination
            };
            if row.kind != "CopyI64" || row.reads != [source] {
                return Err(Invalid("wrong zero copy"));
            }
        } else if row
            .reads
            .iter()
            .any(|register| sources.contains(register) || zeros.contains(register))
        {
            return Err(Invalid("group feeds another computation"));
        }
    }
    Ok(sources)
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
        (Some("RegisterUnitId(160)"), "0") => 3,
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
    let mixed = original.len() > 1
        && original.iter().any(|row| {
            row.kind == "BitwiseXorI64"
                || row.kind.starts_with("BitwiseAndI64Mask{")
                || row.kind.starts_with("SelectI64{")
                || (row.kind.starts_with("MaterializeI64{value:Unsigned(")
                    && row.kind != "MaterializeI64{value:Unsigned(0)}")
        });
    references(&original, &retained, incoming, emitted, mixed)?;
    for text in [incoming, emitted] {
        for instruction in text.split_terminator(';') {
            let fields = instruction.split('~').collect::<Vec<_>>();
            let clobbers = if copy == 3
                && (fields[1] == "WrappingSubtractI64"
                    || (mixed
                        && (matches!(fields[1], "BitwiseXorI64" | "WrappingMultiplyI64")
                            || fields[1].starts_with("BitwiseAndI64Mask{"))))
            {
                "[RegisterUnitId(160)]"
            } else {
                "[]"
            };
            if fields[7] != clobbers {
                return Err(Invalid("wrong transfer effects"));
            }
        }
    }
    if mixed {
        let sources = isolated_zeros(&original, &retained, premises, external, payload, copy)?;
        let initial = mixed_price(&original, copy)?;
        let placed = mixed_price(&retained, copy)?;
        if initial <= placed || bytes(before) != Some(initial) || bytes(after) != Some(placed) {
            return Err(Invalid("wrong mixed transfer cost"));
        }
        identities(&original, &retained, incoming, emitted)?;
        if super::verify_with_transfers(
            witness,
            width,
            observation,
            premises,
            false,
            Some((0, &sources)),
        )? != [0; 4]
        {
            return Err(Invalid("unproved exact transfer"));
        }
        return Ok(());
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
    {
        let literal = |register| {
            premises
                .literals
                .iter()
                .find_map(|&(source, bits, _)| (source == register).then_some(bits))
        };
        let bits = literal(*left).ok_or(Invalid("unproven first arm"))?;
        let (maximum, select_cost, literal_cost) = if copy == 3 {
            (u64::from(u32::MAX), 7, 5)
        } else {
            (u64::from(u16::MAX), 4, 4)
        };
        if literal(*right) != Some(bits)
            || bits > maximum
            || select.bytes != Some(select_cost)
            || bytes(before) != Some(select_cost)
            || bytes(after) != Some(copy)
            || placed.kind != "CopyI64"
            || price(placed, copy)? != copy
            || placed.destination != select.destination
            || placed.reads != [*left]
            || incoming.split('~').next() != emitted.split('~').next()
            || format!("{left},{right},") != *external
            || format!("1/,0,0 0 Const({bits})~1@{literal_cost};input~0@0;input~0@0") != *payload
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
            let value = premises
                .literals
                .iter()
                .find_map(|&(input, bits, _)| {
                    (input == source).then_some(Expression::Literal(bits))
                })
                .unwrap_or(Expression::Input(source));
            state.push((source, value));
            sources.push((source, value));
        }
        let value = match row.reads.as_slice() {
            [] => Expression::Literal(0),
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
    // Omit a leaf only when every use is a dead copy. Its row
    // still contributes to the original price and reference list.
    sources.retain(|&(source, _)| {
        !original
            .iter()
            .filter(|row| row.reads.contains(&source))
            .all(|row| row.kind == "CopyI64" && row.uses == 0)
    });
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
            Expression::Input(_) | Expression::Literal(_) => {
                if let Expression::Literal(bits) = value {
                    merged |= alternatives.len() > 1;
                    let cost = match copy {
                        3 if bits <= u64::from(u32::MAX) => 5,
                        4 if bits <= u64::from(u16::MAX) => 4,
                        _ => return Err(Invalid("unsupported transfer literal cost")),
                    };
                    alternatives.push(format!("Const({bits})~1@{cost}"));
                    alternatives.rotate_right(1);
                }
                match (latest, value) {
                    (Some((_, source)), _) => ("CopyI64", vec![source]),
                    // The input price pass admits only zero as an in-region
                    // literal. Without a raw leaf, the primary output must
                    // materialize that literal and own the result instruction.
                    (None, Expression::Literal(0))
                        if original.iter().any(|row| row.reads.is_empty()) =>
                    {
                        ("MaterializeI64{value:Unsigned(0)}", Vec::new())
                    }
                    _ => return Err(Invalid("missing raw input")),
                }
            }
        };
        expected.push(action);
        choices.push(
            usize::from(matches!(value, Expression::Literal(_)) && latest.is_some()).to_string(),
        );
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
pub(super) fn references(
    original: &[Row<'_>],
    retained: &[Row<'_>],
    incoming: &str,
    emitted: &str,
    mixed: bool,
) -> Check<()> {
    // Saving a live raw input in a fresh temporary is not itself a
    // computation or a result. Such a copy has no references. The first
    // computation or result carries the union, even if it is a scratch
    // computation. All subsequent outputs carry their own original lists.
    let carrier = retained
        .iter()
        .position(|row| {
            !mixed
                || row.kind != "CopyI64"
                || original
                    .iter()
                    .any(|prior| prior.destination == row.destination)
        })
        .ok_or(Invalid("missing transfer reference carrier"))?;
    let mut references = incoming
        .split_terminator(';')
        .flat_map(|row| row.split('~').next_back().unwrap().split_terminator(','))
        .collect::<Vec<_>>();
    references.sort_unstable();
    references.dedup();
    for (index, record) in emitted.split_terminator(';').enumerate() {
        let found = record.split('~').next_back().unwrap();
        if index < carrier {
            let [source] = retained[index].reads.as_slice() else {
                return Err(Invalid("malformed saved input"));
            };
            if !found.is_empty()
                || !original.iter().any(|row| row.reads.contains(source))
                || original.iter().any(|row| {
                    row.destination == *source || row.reads.contains(&retained[index].destination)
                })
            {
                return Err(Invalid("invalid saved input"));
            }
        } else if index == carrier {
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
            let prior = originals.next().and_then(|row| row.split('~').next_back());
            if (!mixed && prior.is_none())
                || prior.unwrap_or("") != found
                || originals.next().is_some()
            {
                return Err(Invalid("changed output references"));
            }
        }
    }
    Ok(())
}
pub(super) fn identities(
    original: &[Row<'_>],
    retained: &[Row<'_>],
    incoming: &str,
    emitted: &str,
) -> Check<()> {
    let mut identities = Vec::new();
    for (index, instruction) in retained.iter().enumerate() {
        let id = emitted
            .split_terminator(';')
            .nth(index)
            .unwrap()
            .split('~')
            .next();
        let number = id
            .and_then(|text| text.parse::<u32>().ok())
            .ok_or(Invalid("invalid mixed instruction identity"))?;
        if id != Some(number.to_string().as_str()) || identities.contains(&number) {
            return Err(Invalid("ambiguous mixed instruction identity"));
        }
        identities.push(number);
        let original_index = original
            .iter()
            .position(|item| item.destination == instruction.destination);
        if let Some(position) = original_index {
            if incoming
                .split_terminator(';')
                .nth(position)
                .unwrap()
                .split('~')
                .next()
                != id
            {
                return Err(Invalid("wrong mixed output identity"));
            }
        } else if !retained[index + 1..]
            .iter()
            .any(|later| later.reads.contains(&instruction.destination))
            || incoming
                .split_terminator(';')
                .any(|row| row.split('~').next() == id)
        {
            return Err(Invalid("reused scratch instruction"));
        }
    }
    Ok(())
}
