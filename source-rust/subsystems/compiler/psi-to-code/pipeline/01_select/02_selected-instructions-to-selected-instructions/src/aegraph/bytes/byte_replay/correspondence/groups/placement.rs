// Enforces the restricted virtual-register realization of a shared literal group in the
// retained instruction stream (not a physical register-allocation proof).
use super::{Check, Invalid, Row, State, Word, condition, literal, lookup};

fn latest(original: &[Row<'_>], demands: &State, members: &[u32]) -> Option<u32> {
    let mut cutoffs = members
        .iter()
        .map(|&member| {
            let last = original
                .iter()
                .rposition(|row| row.reads.contains(&member))
                .unwrap();
            let limit = original[..last]
                .iter()
                .filter(|row| demands.iter().any(|item| item.0 == row.destination))
                .count();
            (limit, member)
        })
        .collect::<Vec<_>>();
    cutoffs.sort_unstable();
    let (limit, source) = cutoffs.pop()?;
    (!cutoffs.last().is_some_and(|prior| prior.0 == limit)).then_some(source)
}

pub(super) fn check(
    original: &[Row<'_>],
    retained: &[Row<'_>],
    demands: &State,
    placed: &State,
    members: &[u32],
    bits: u64,
) -> Check<()> {
    let group = Word::Bits(bits);
    let outputs = demands
        .iter()
        .filter_map(|&(destination, word)| (word == group).then_some(destination))
        .collect::<Vec<_>>();
    let primary = outputs.first().copied();
    let winner = latest(original, demands, members);
    let mut source = winner;
    let mut select = matches!(outputs.len(), 0 | 1);
    if select {
        // One unchanged select may consume the group in its original
        // arm. Require the distinct arm, never a tie between both arms.
        let first = &original[0];
        if condition(first.kind).is_none()
            || first
                .reads
                .iter()
                .filter(|item| members.contains(item))
                .count()
                != 1
        {
            return Err(Invalid("missing mixed select arm"));
        }
        if winner.is_none() {
            if members.len() != 2 || !first.reads.contains(&members[0]) {
                return Err(Invalid("ambiguous select leaves"));
            }
            // Without a root the select keeps its original leaf.
            // With a root, its materialization can replace both raw
            // inputs. Before that definition a zero-extension source
            // can feed the select itself.
            source = if primary.is_none() {
                Some(members[0])
            } else if original[1].kind == "ZeroExtendU8"
                && original[1].reads == [members[1]]
                && bits <= 255
            {
                Some(members[1])
            } else {
                None
            };
        }
    } else if winner.is_none() {
        return Err(Invalid("ambiguous surviving copy"));
    }
    for row in retained {
        if row.kind.starts_with("Exact")
            && !original
                .iter()
                .any(|prior| prior.kind == row.kind && prior.reads == row.reads)
        {
            return Err(Invalid("changed exact transfer operands"));
        }
        let word = lookup(placed, row.destination)?;
        if word == group {
            if Some(row.destination) == primary {
                match winner {
                    Some(register) if row.kind == "CopyI64" && row.reads == [register] => (),
                    None if literal(row.kind) == Some(bits) => (),
                    _ => return Err(Invalid("wrong primary literal realization")),
                }
                source = primary;
            } else if !outputs.contains(&row.destination)
                || row.kind != "CopyI64"
                || row.reads.len() != 1
                || Some(row.reads[0]) != primary
            {
                return Err(Invalid("wrong shared output copy"));
            }
            continue;
        }
        for (index, &register) in row.reads.iter().enumerate() {
            if lookup(placed, register)? != group {
                continue;
            }
            if !select
                || row.kind != original[0].kind
                || !members.contains(&original[0].reads[index])
                || Some(register) != source
            {
                return Err(Invalid("unjustified shared operand substitution"));
            }
            select = false;
        }
    }
    if select {
        return Err(Invalid("missing retained select"));
    }
    Ok(())
}
