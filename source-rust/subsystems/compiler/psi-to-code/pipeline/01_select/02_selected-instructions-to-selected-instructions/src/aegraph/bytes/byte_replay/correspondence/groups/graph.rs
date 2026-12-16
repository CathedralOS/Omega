//! Canonical root numbering first, then operands in discovery order.
//! Only the scalar operations proved by the mixed-region evaluator can
//! introduce actions here. A literal input always retains its literal form.
use super::{Check, Invalid, Node, Operation, State, Target, Terms, Word, Write};

fn intern(classes: &mut Vec<Word>, word: Word) -> usize {
    if let Some(index) = classes.iter().position(|&entry| entry == word) {
        return index;
    }
    classes.push(word);
    classes.len() - 1
}

fn action(target: Target, node: Node, classes: &mut Vec<Word>) -> Check<(String, usize)> {
    let Node(operation, left, right) = node;
    let first = intern(classes, left);
    let second = intern(classes, right);
    // Keep both a register-register and an immediate form even when
    // the latter is cheaper. For AArch64 subtraction, the negative
    // addition also has an unshifted immediate encoding.
    let form = match (operation, right) {
        (Operation::Add, Word::Bits(offset @ 1..=127)) => (
            format!("Add(_,_)~1@4,{first},{second};AddImm(_,{offset})~1@4,{first}"),
            1,
        ),
        (Operation::Subtract, Word::Bits(offset @ 1..=127)) if !target.x86 => (
            format!(
                "AddImm(_,-{offset})~1@4,{first};Sub(_,_)~1@4,{first},{second};SubImm(_,{offset})~1@4,{first}"
            ),
            2,
        ),
        (Operation::Subtract, Word::Input(_)) => (
            format!("Sub(_,_)~1@{},{first},{second}", target.subtract()),
            0,
        ),
        (Operation::Select(test), _) => {
            let latency = if target.x86 { 2 } else { 1 };
            (
                format!(
                    "Select{{transform:None,cond:{test},true_val:_,false_val:_}}~{latency}@{},{first},{second}",
                    target.select()
                ),
                0,
            )
        }
        (Operation::OrShift(shift), _) if !target.x86 => (
            format!(
                "ShiftedAlu{{op:BitwiseOr,dir:Left,lhs:_,rhs:_,shift:{shift}}}~1@4,{first},{second}"
            ),
            0,
        ),
        _ => return Err(Invalid("unknown mixed graph action")),
    };
    Ok(form)
}

pub(super) fn verify(
    target: Target,
    terms: &Terms,
    inputs: &State,
    demands: &[(u32, Word)],
    group: &[u32],
    external: &str,
    payload: &str,
) -> Check<()> {
    let mut classes = Vec::new();
    let roots = demands
        .iter()
        .map(|&(_, word)| intern(&mut classes, word).to_string())
        .collect::<Vec<_>>();
    let mut live = vec![true; classes.len()];
    let mut actions = Vec::new();
    let mut picks = Vec::new();
    let mut leaves = String::new();
    let mut shared = false;
    while actions.len() < classes.len() {
        let index = actions.len();
        let word = classes[index];
        let (action, pick) = match word {
            Word::Operation(node) => {
                let (action, pick) = action(target, terms.0[node], &mut classes)?;
                live.resize(classes.len(), false);
                let Node(_, left, right) = terms.0[node];
                live[intern(&mut classes, left)] = true;
                if pick == 0 {
                    live[intern(&mut classes, right)] = true
                }
                (action, pick)
            }
            Word::Input(number) => {
                write!(leaves, "{number},").unwrap();
                ("input~0@0".to_owned(), 0)
            }
            Word::Bits(bits) => {
                let mut form = format!("Const({bits})~1@{}", target.literal(bits)?);
                let sources = inputs
                    .iter()
                    .filter(|item| item.1 == word)
                    .map(|item| item.0)
                    .collect::<Vec<_>>();
                let members = if sources.len() > 1 {
                    if shared
                        || sources.len() != group.len()
                        || group.iter().any(|source| !sources.contains(source))
                    {
                        return Err(Invalid("multiple shared groups"));
                    }
                    shared = true;
                    group
                } else {
                    &sources
                };
                for source in members {
                    write!(leaves, "{source},").unwrap();
                    form.push_str(";input~0@0");
                }
                (form, usize::from(!sources.is_empty()))
            }
        };
        actions.push(action);
        picks.push(pick);
    }
    let proposed = picks
        .iter()
        .zip(live)
        .map(|(pick, used)| {
            if used {
                pick.to_string()
            } else {
                "-".to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let (plan, key) = payload
        .split_once(' ')
        .ok_or(Invalid("missing mixed graph"))?;
    if !shared
        || leaves != external
        || plan.split_once('/').map(|pair| pair.0) != Some(proposed.as_str())
        || key != format!("{} {}", roots.join(","), actions.join("|"))
    {
        return Err(Invalid("changed mixed graph, picks or leaf identity"));
    }
    // The ordinary graph replay checks raw last-use cutoffs separately.
    Ok(())
}
