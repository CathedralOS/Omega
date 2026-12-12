//! Compare each incoming region to every graph alternative and the retained
//! definitions before grouping, independently of graph construction or DP.
//! Inputs and use counts are premises, not derived from the graph being tested.
mod facts;
mod packed;
#[cfg(test)]
mod tests;
pub(crate) mod transfers;
mod values;

use super::{Graph, bytes, graph};
use values::{Algebra, Value};

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Failure {
    Invalid(&'static str),
    Unsupported,
}
use Failure::{Invalid, Unsupported};
type Check<ValueType> = Result<ValueType, Failure>;

struct Row<'row> {
    kind: &'row str,
    reads: Vec<u32>,
    destination: u32,
    uses: usize,
    bytes: Option<u32>,
}

fn rows<'row>(
    text: &'row str,
    class: &str,
    live: &str,
    flags: Option<&str>,
) -> Check<Vec<Row<'row>>> {
    let mut result = Vec::new();
    for row in text.split_terminator(';') {
        let fields = row.split('~').collect::<Vec<_>>();
        let [
            _,
            kind,
            registers,
            uses,
            cost,
            implicit,
            definitions,
            clobbers,
            _,
        ] = fields.as_slice()
        else {
            return Err(Invalid("malformed instruction"));
        };
        if kind.starts_with("SelectI64{") {
            let flags = flags.ok_or(Unsupported)?;
            if *implicit != format!("[{flags}]") || *clobbers != "[]" || !live.contains(flags) {
                return Err(Invalid("wrong flag input"));
            }
        } else if *implicit != "[]" {
            return Err(Unsupported);
        }
        if *definitions != "[]" {
            return Err(Unsupported);
        }
        if *clobbers != "[]" {
            let units = |text: &str| -> Check<Vec<u32>> {
                text.strip_prefix('[')
                    .and_then(|text| text.strip_suffix(']'))
                    .ok_or(Unsupported)?
                    .split_terminator(',')
                    .map(|unit| {
                        unit.strip_prefix("RegisterUnitId(")
                            .and_then(|unit| unit.strip_suffix(')'))
                            .and_then(|unit| unit.parse().ok())
                            .ok_or(Unsupported)
                    })
                    .collect()
            };
            let used = units(live)?;
            if units(clobbers)?.iter().any(|unit| used.contains(unit)) {
                return Err(Unsupported);
            }
        }
        let mut operands = registers.split_terminator(',');
        let register = |operand: &str, access| {
            let mut fields = operand.split('.');
            let number = fields
                .next()
                .unwrap()
                .parse()
                .map_err(|_| Invalid("bad register"))?;
            if fields.next() != Some(class) {
                return Err(Unsupported);
            }
            if fields.next() != Some(access) || fields.next().is_some() {
                return Err(Invalid("wrong operand role"));
            }
            Ok(number)
        };
        let destination = register(
            operands.next_back().ok_or(Invalid("missing definition"))?,
            "Def",
        )?;
        let reads = operands
            .map(|operand| register(operand, "Use"))
            .collect::<Check<Vec<_>>>()?;
        result.push(Row {
            kind,
            reads,
            destination,
            uses: uses.parse().map_err(|_| Invalid("bad use count"))?,
            bytes: bytes(cost),
        });
    }
    Ok(result)
}

type State = Vec<(u32, Value)>;

fn read(state: &State, register: u32) -> Check<Value> {
    state
        .iter()
        .find(|(number, _)| *number == register)
        .map(|(_, value)| value.clone())
        .ok_or(Invalid("unknown operand"))
}

fn execute(
    algebra: &mut Algebra,
    inputs: &State,
    instructions: &[Row<'_>],
    price: &str,
    proofs: &mut Vec<facts::Fact>,
) -> Check<State> {
    let mut state = inputs.clone();
    let mut total = 0u32;
    for row in instructions {
        total = total
            .checked_add(row.bytes.ok_or(Unsupported)?)
            .ok_or(Invalid("byte overflow"))?;
        if state.iter().any(|(number, _)| *number == row.destination) {
            return Err(Invalid("multiple definitions"));
        }
        let arguments = row
            .reads
            .iter()
            .map(|&source| read(&state, source))
            .collect::<Check<Vec<_>>>()?;
        if !row.kind.contains("I64")
            && !row.kind.starts_with("ZeroExtend")
            && !row.kind.starts_with("SignExtend")
            && !row.kind.starts_with("ShiftRightU64Immediate")
            && !row.kind.starts_with("ExtractBitsU64{")
        {
            return Err(Unsupported);
        }
        let value = if row.kind.starts_with("Exact") {
            let fact = facts::decode(row.kind, arguments)?;
            let value = fact.evaluate(algebra)?;
            proofs.push(fact);
            value
        } else {
            algebra.apply(row.kind, &arguments)?
        };
        state.push((row.destination, value));
    }
    if bytes(price) != Some(total) {
        return Err(Invalid("row byte total"));
    }
    Ok(state)
}

fn evaluate(
    algebra: &mut Algebra,
    graph: &Graph,
    inputs: &State,
    leaves: &[(u32, usize)],
    cutoffs: &str,
) -> Check<Vec<Value>> {
    // Bind external occurrences in serialization order, not evaluation order.
    let mut sources = Vec::new();
    let mut cutoffs = cutoffs.split(',');
    if cutoffs.next() != Some("") {
        return Err(Invalid("malformed cutoffs"));
    }
    let mut leaves = leaves.iter();
    for choices in &graph.classes {
        let mut source = None;
        for choice in choices {
            if choice.name.starts_with("input~") {
                if !choice.children.is_empty() {
                    return Err(Invalid("input has children"));
                }
                let &(register, expected) =
                    leaves.next().ok_or(Invalid("missing input identity"))?;
                if cutoffs.next().and_then(|count| count.parse().ok()) != Some(expected) {
                    return Err(Invalid("wrong last use"));
                }
                let value = read(inputs, register)?;
                if source
                    .replace(value.clone())
                    .is_some_and(|prior| prior != value)
                {
                    return Err(Invalid("distinct external operands"));
                }
            }
        }
        sources.push(source);
    }
    if leaves.next().is_some() || cutoffs.next().is_some() {
        return Err(Invalid("surplus input identity"));
    }
    let mut values = vec![None; graph.classes.len()];
    let mut remaining = values.len();
    while remaining != 0 {
        let before = remaining;
        for (index, choices) in graph.classes.iter().enumerate() {
            if values[index].is_some()
                || choices
                    .iter()
                    .flat_map(|choice| &choice.children)
                    .any(|&child| values.get(child).is_none_or(Option::is_none))
            {
                continue;
            }
            let mut result = sources[index].clone();
            for choice in choices {
                let (name, _) = choice.name.split_once('~').unwrap();
                if name == "input" {
                    continue;
                }
                let arguments = choice
                    .children
                    .iter()
                    .map(|&child| values[child].clone().unwrap())
                    .collect::<Vec<_>>();
                if ((name.contains("I64") || name.contains("U64"))
                    && !name.starts_with("Select{transform:None,cond:"))
                    || name.starts_with("ZeroExtend")
                    || name.starts_with("SignExtend")
                {
                    return Err(Unsupported);
                }
                let value = algebra.apply(name, &arguments)?;
                if result
                    .replace(value.clone())
                    .is_some_and(|prior| prior != value)
                {
                    return Err(Invalid("alternative differs"));
                }
            }
            values[index] = Some(result.ok_or(Invalid("empty class"))?);
            remaining -= 1;
        }
        if remaining == before {
            return Err(Invalid("unresolved dependency"));
        }
    }
    Ok(values.into_iter().map(Option::unwrap).collect())
}

#[cfg(test)]
fn check(witness: &str, width: usize, observation: &str) -> Check<()> {
    check_evidence(witness, width, observation).map(|_| ())
}

#[cfg(test)]
pub(crate) fn check_evidence(witness: &str, width: usize, observation: &str) -> Check<[usize; 3]> {
    verify(witness, width, observation, &Premises::default(), false)
}

#[derive(Default)]
pub(crate) struct Premises {
    // Original input, literal bits, unique defining register before copies.
    pub(crate) literals: Vec<(u32, u64, usize)>,
    pub(crate) carriers: Vec<(u32, i128, i128)>,
    pub(crate) entries: Vec<(u32, i128, i128)>,
    pub(crate) flags: Option<&'static str>,
    pub(crate) vector_class: Option<u16>,
}

// A kept copy list is unchanged instruction for instruction. Its graph
// can merge equal values from distinct producers. Rebuild the complete
// leaf order and root membership from the original reads before comparing
// their bits. Never apply this rule to a replacement instruction.
fn verify_kept_copies(
    original: &[Row<'_>],
    external: &str,
    payload: &str,
    premises: &Premises,
    inputs: &mut State,
) -> Check<()> {
    if original.len() < 2
        || original.iter().any(|row| {
            row.kind != "CopyI64"
                || row.reads.len() != 1
                || row.uses == 0
                || !inputs.iter().any(|item| item.0 == row.reads[0])
        })
    {
        return Ok(());
    }
    let literal = |register| {
        premises
            .literals
            .iter()
            .find_map(|&(source, bits, _)| (source == register).then_some(bits))
            .or_else(|| {
                premises.carriers.iter().find_map(|&(source, low, high)| {
                    (source == register && low == high).then_some(low as u64)
                })
            })
    };
    let (_, key) = payload
        .split_once(' ')
        .ok_or(Invalid("missing copy graph"))?;
    let parsed = graph(key);
    let leaf_count = |choices: &[super::Choice]| {
        choices
            .iter()
            .filter(|choice| choice.name.starts_with("input~"))
            .count()
    };
    if !parsed.classes.iter().any(|choices| leaf_count(choices) > 1) {
        return Ok(());
    }
    let mut groups: Vec<Vec<u32>> = Vec::new();
    let mut roots = Vec::new();
    for row in original {
        let source = row.reads[0];
        let index = groups
            .iter()
            .position(|members| {
                members.contains(&source)
                    || literal(source).is_some_and(|bits| literal(members[0]) == Some(bits))
            })
            .unwrap_or(groups.len());
        if index == groups.len() {
            groups.push(Vec::new());
        }
        if !groups[index].contains(&source) {
            groups[index].push(source);
        }
        roots.push(index);
    }
    if parsed.roots != roots || parsed.classes.len() != groups.len() {
        return Err(Invalid("copy root identities"));
    }
    let expected: Vec<_> = groups.iter().flatten().map(u32::to_string).collect();
    if external
        .split_terminator(',')
        .ne(expected.iter().map(String::as_str))
    {
        return Err(Invalid("copy source order"));
    }
    for (members, choices) in groups.iter().zip(&parsed.classes) {
        if choices.iter().any(|choice| {
            !choice.children.is_empty()
                || !(choice.name.starts_with("input~") || choice.name.starts_with("Const("))
        }) || leaf_count(choices) != members.len()
            || (members.len() > 1 && choices.len() != members.len() + 1)
        {
            return Err(Invalid("copy class membership"));
        }
    }
    for (source, value) in inputs {
        if let Some(bits) = literal(*source) {
            *value = Value::literal(bits);
        }
    }
    Ok(())
}

pub(crate) fn verify(
    witness: &str,
    width: usize,
    observation: &str,
    premises: &Premises,
    use_parameter_ranges: bool,
) -> Check<[usize; 3]> {
    let fields = witness.split('!').collect::<Vec<_>>();
    let [class, live, constants, incoming, external, emitted] = fields.as_slice() else {
        return Err(Invalid("missing witness fields"));
    };
    let fields = observation.splitn(4, ' ').collect::<Vec<_>>();
    let [mode, before, after, payload] = fields.as_slice() else {
        return Err(Invalid("bad observation"));
    };
    if *mode == "joined" || *payload == "uncaptured" || width > 256 {
        return Err(Unsupported);
    }
    if let Some(vector_class) = premises.vector_class {
        return packed::verify(vector_class, witness, width, observation);
    }
    // Each select must read the incoming flag unit. The row parser
    // rejects implicit definitions and every clobber of a live unit,
    // so no intervening row in either sequence may change that input.
    let original = rows(incoming, class, live, premises.flags)?;
    if original.len() != width {
        return Err(Invalid("span length"));
    }
    let mut algebra = Algebra::default();
    let mut inputs = Vec::new();
    let mut demands = Vec::new();
    for (position, row) in original.iter().enumerate() {
        let internal = original
            .iter()
            .flat_map(|other| &other.reads)
            .filter(|&&source| source == row.destination)
            .count();
        if row.uses < internal {
            return Err(Invalid("use count below internal uses"));
        }
        if row.uses > internal {
            demands.push((row.destination, position));
        }
        for &register in &row.reads {
            if !original.iter().any(|other| other.destination == register)
                && !inputs.iter().any(|&(number, _)| number == register)
            {
                inputs.push((register, algebra.input(register)));
            }
        }
    }
    // A price-preserving substitution can also replace one known
    // register with another of equal bits. Keep their distinct symbols
    // unless the inventory traces them to the same literal producer.
    let mut known = Vec::new();
    for &(source, _) in &inputs {
        if let Some(&(_, bits, producer)) = premises.literals.iter().find(|item| item.0 == source) {
            known.push((source, bits, Some(producer)));
        } else if use_parameter_ranges
            && let Some(&(_, min, max)) = premises.entries.iter().find(|item| item.0 == source)
        {
            if min == max && (i128::from(i64::MIN)..=i128::from(u64::MAX)).contains(&min) {
                known.push((source, min as u64, None));
            } else {
                algebra.range(source, min, max);
            }
        } else if let Some(&(_, low, high)) = premises.carriers.iter().find(|item| item.0 == source)
        {
            algebra.range(source, low, high);
        }
    }
    for pair in constants.split_terminator(',') {
        let (register, bits) = pair.split_once('=').ok_or(Invalid("constant premise"))?;
        let register = register
            .parse::<u32>()
            .map_err(|_| Invalid("constant source"))?;
        let bits = bits.parse().map_err(|_| Invalid("constant bits"))?;
        if let Some((_, prior, _)) = known.iter().find(|item| item.0 == register) {
            if bits != *prior {
                return Err(Invalid("conflicting constant premises"));
            }
        } else if inputs.iter().any(|item| item.0 == register) {
            known.push((register, bits, None));
        }
    }
    for &(source, bits, producer) in &known {
        if known.iter().any(|&(other, value, origin)| {
            other != source && value == bits && (producer.is_none() || origin != producer)
        }) {
            continue;
        }
        inputs.iter_mut().find(|item| item.0 == source).unwrap().1 = Value::literal(bits);
    }
    if *mode == "keep" && *emitted == "=" {
        verify_kept_copies(&original, external, payload, premises, &mut inputs)?;
    }
    let mut incoming_facts = Vec::new();
    let reference = execute(
        &mut algebra,
        &inputs,
        &original,
        before,
        &mut incoming_facts,
    )?;
    let mut counts = [incoming_facts.len(), incoming_facts.len(), 0];
    let retained = match (*mode, *emitted) {
        ("keep", "=") if before == after => reference.clone(),
        ("rewrite", text) => {
            let rewritten = rows(text, class, live, premises.flags)?;
            // An input whose final read preceded the original result may
            // share its home. A same-row read happens before its write.
            for &(register, _) in &inputs {
                let Some(last) = rewritten
                    .iter()
                    .rposition(|row| row.reads.contains(&register))
                else {
                    continue;
                };
                let original_last = original
                    .iter()
                    .rposition(|row| row.reads.contains(&register))
                    .unwrap();
                for &(output, position) in &demands {
                    if original_last <= position
                        && rewritten[..last]
                            .iter()
                            .any(|row| row.destination == output)
                    {
                        return Err(Invalid("overlapping output precedes last input read"));
                    }
                }
            }
            let mut retained_facts = Vec::new();
            let state = execute(
                &mut algebra,
                &inputs,
                &rewritten,
                after,
                &mut retained_facts,
            )?;
            counts = facts::compare(incoming_facts, retained_facts)?;
            state
        }
        _ => return Err(Invalid("missing retained rows")),
    };
    let (proposal, key) = payload.split_once(' ').ok_or(Invalid("missing graph"))?;
    let (_, cutoffs) = proposal.split_once('/').ok_or(Invalid("missing cutoffs"))?;
    let region = graph(key);
    if region.classes.len() > 512 {
        return Err(Unsupported);
    }
    if demands.len() != region.roots.len() {
        return Err(Invalid("wrong output count"));
    }
    let mut leaves = Vec::new();
    for leaf in external.split_terminator(',') {
        let register = leaf.parse().map_err(|_| Invalid("bad leaf"))?;
        if leaves.iter().any(|&(prior, _)| prior == register) {
            return Err(Invalid("repeated external identity"));
        }
        let last = original
            .iter()
            .rposition(|row| row.reads.contains(&register))
            .ok_or(Invalid("foreign input"))?;
        leaves.push((
            register,
            demands.partition_point(|&(_, position)| position < last),
        ));
    }
    let values = evaluate(&mut algebra, &region, &inputs, &leaves, cutoffs)?;
    for (&root, (register, _)) in region.roots.iter().zip(demands) {
        let expected = read(&reference, register)?;
        if values.get(root) != Some(&expected) {
            return Err(Invalid("graph output differs"));
        }
        if read(&retained, register)? != expected {
            return Err(Invalid("retained output differs"));
        }
    }
    Ok(counts)
}
