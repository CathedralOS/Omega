// Verifies AArch64 flat mixed scalar/vector copy rewrites that carry direct scalar literal
// premises. Before this replay runs, the site inventory has already checked the direct
// literal list against unique materialization definitions; here we rebuild each literal
// occurrence against the actual incoming rows, group equal-bit classes, and enforce that
// placement forwards only the unique latest-surviving leaf to the primary output and fans
// secondary outputs out from that primary copy.
//
// Scope boundary: admits only single-halfword AArch64 `MOVZ` literals (`u16`) alongside
// `CopyI64`, `PackedCopy128Reg`, and `PackedMaterializeZero`; larger constants and vector
// lane arithmetic are outside this proof. Equal bits authorize class sharing, never
// arbitrary operand substitution.
use super::{Check, Invalid, Row, Term, Unsupported};
use std::fmt::Write;

#[cfg(test)]
#[path = "literal_transfers/tests.rs"]
mod tests;

struct Class {
    value: Term,  // Canonical value (scalar inputs mapped to `Term::Scalar` if direct).
    primary: u32, // First demanded output register for this class; feeds all duplicates.
    leaves: Vec<(u32, usize, usize)>, // (register, lifetime_cutoff, original_term_index) in first-read order.
}

// Materialization uses MOVZ with a single low halfword. Larger constants
// and vector lane arithmetic are outside this proof.
fn literal(kind: &str) -> Option<u16> {
    kind.strip_prefix("MaterializeI64{value:Unsigned(")?
        .strip_suffix(")}")?
        .parse()
        .ok()
}

fn direct_literals(
    constants: &str,
    incoming: &[Row<'_>],
    inputs: &[(u32, usize)],
    terms: &[Term],
) -> Check<Vec<(u32, u16)>> {
    let mut supplied = Vec::new();
    for pair in constants.split_terminator(',') {
        let (source, bits) = pair
            .split_once('=')
            .ok_or(Invalid("mixed literal premise"))?;
        let source = source
            .parse::<u32>()
            .map_err(|_| Invalid("mixed literal source"))?;
        let bits = bits.parse::<u16>().map_err(|_| Unsupported)?;
        supplied.push((source, bits));
    }
    let mut expected = String::new();
    for row in incoming {
        if !matches!(
            row.kind,
            "PackedCopy128Reg" | "PackedMaterializeZero" | "CopyI64"
        ) && literal(row.kind).is_none()
        {
            return Err(Unsupported);
        }
        for &source in &row.reads {
            let bits = match incoming.iter().find(|prior| prior.destination == source) {
                Some(producer) => literal(producer.kind),
                None => supplied
                    .iter()
                    .find_map(|&(register, bits)| (register == source).then_some(bits)),
            };
            if let Some(bits) = bits {
                if row.kind != "CopyI64" {
                    return Err(Invalid("literal in vector bank"));
                }
                write!(expected, "{source}={bits},").unwrap();
            }
        }
    }
    if expected != constants {
        return Err(Invalid("wrong mixed literal inventory"));
    }
    supplied.retain(|&(source, _)| {
        inputs.iter().any(|&(register, index)| {
            register == source && terms[index] == Term::Input(source, false)
        })
    });
    Ok(supplied)
}

pub(super) fn verify(
    constants: &str,
    serialized: (&str, &str),
    incoming: &[Row<'_>],
    retained: &[Row<'_>],
    terms: &[Term],
    inputs: &[(u32, usize)],
    outputs: &mut [(usize, u32, usize)],
) -> Check<()> {
    let direct = direct_literals(constants, incoming, inputs, terms)?;
    let canonical = |value: Term| {
        direct
            .iter()
            .find_map(|&(source, bits)| {
                (value == Term::Input(source, false)).then_some(Term::Scalar(bits))
            })
            .unwrap_or(value)
    };
    let mut classes: Vec<Class> = Vec::new();
    let mut roots = Vec::new();
    for &(_, destination, index) in outputs.iter() {
        let value = canonical(terms[index]);
        let root = classes
            .iter()
            .position(|class| class.value == value)
            .unwrap_or(classes.len());
        if root == classes.len() {
            classes.push(Class {
                value,
                primary: destination,
                leaves: Vec::new(),
            });
        }
        roots.push(root);
    }
    for &(source, index) in inputs {
        // An external read may be absent only when every use is a dead copy.
        let Some(last) = incoming.iter().rposition(|row| row.reads.contains(&source)) else {
            return Err(Invalid("unread mixed input"));
        };
        if incoming
            .iter()
            .all(|row| !row.reads.contains(&source) || (row.kind == "CopyI64" && row.uses == 0))
        {
            continue;
        }
        let value = canonical(terms[index]);
        let class = classes
            .iter_mut()
            .find(|class| class.value == value)
            .ok_or(Invalid("unrooted mixed leaf"))?;
        class
            .leaves
            .push((source, outputs.partition_point(|item| item.0 < last), index));
    }
    let mut leaves = String::new();
    let mut limits = String::new();
    let mut choices = Vec::new();
    let mut actions = Vec::new();
    if retained.len() != outputs.len() {
        return Err(Invalid("mixed transfer result count"));
    }
    for class in classes {
        let mut forms = Vec::new();
        let mut winner = None;
        for &(source, limit, index) in &class.leaves {
            write!(leaves, "{source},").unwrap();
            write!(limits, ",{limit}").unwrap();
            forms.push(
                if class.value.vector() {
                    "vector~0@0"
                } else {
                    "input~0@0"
                }
                .to_string(),
            );
            if winner.is_none_or(|(_, best, _)| limit > best) {
                winner = Some((source, limit, index));
            }
        }
        // The proposal represents the first input in this class. Placement
        // may forward only the unique survivor, then its first result.
        if let Some((_, best, _)) = winner
            && class.leaves.iter().filter(|item| item.1 == best).count() != 1
        {
            return Err(Invalid("ambiguous mixed survivor"));
        }
        let pick = match class.value {
            Term::Scalar(bits) => {
                forms.push(format!("Const({bits})~1@4"));
                forms.rotate_right(1);
                if winner.is_some() { "1" } else { "0" }
            }
            Term::VectorZero => {
                forms.push("VecZero~1@4".into());
                "0"
            }
            Term::Input(..) => "0",
            Term::Lanes(..) => return Err(Unsupported),
        };
        choices.push(pick);
        actions.push(forms.join(";"));
        for (_, destination, index) in outputs.iter_mut() {
            if canonical(terms[*index]) != class.value {
                continue;
            }
            let row = retained
                .iter()
                .find(|row| row.destination == *destination)
                .ok_or(Invalid("missing mixed result"))?;
            let copy = if class.value.vector() {
                "PackedCopy128Reg"
            } else {
                "CopyI64"
            };
            let authorized = if *destination != class.primary {
                row.kind == copy && row.reads == [class.primary]
            } else if let Some((source, _, _)) = winner {
                row.kind == copy && row.reads == [source]
            } else {
                match class.value {
                    Term::VectorZero => row.kind == "PackedMaterializeZero",
                    Term::Scalar(bits) => literal(row.kind) == Some(bits),
                    Term::Input(..) | Term::Lanes(..) => false,
                }
            };
            if !authorized {
                return Err(Invalid("wrong mixed operand transfer"));
            }
            if let Some((_, _, survivor)) = winner {
                *index = survivor;
            }
        }
    }
    let roots = roots
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",");
    if leaves != serialized.0
        || format!(
            "{}/{limits} {roots} {}",
            choices.join(","),
            actions.join("|")
        ) != serialized.1
    {
        return Err(Invalid("wrong mixed graph or cutoffs"));
    }
    Ok(())
}
