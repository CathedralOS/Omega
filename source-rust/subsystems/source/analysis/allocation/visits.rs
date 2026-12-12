//! A site cannot recur without completing a cycle. The checked rank never
//! increases and falls strictly on every complete cycle (Psi control_flow.md).
use semantic_vocabulary::{BlockId, IntegerSign, IntegerValue, Proposition, ScalarTerm, ValueId};
use terminal_psi::{TerminalMachine, TerminalRankedScc};

pub(super) fn upper_bound(machine: &TerminalMachine, cycle: &[BlockId]) -> Option<u64> {
    if cycle.binary_search(&machine.entry).is_ok() {
        return None;
    }
    let TerminalRankedScc::Natural(components) = machine.ranked_scc.as_ref()?;
    let component = components.iter().find(|component| {
        component
            .ranks
            .iter()
            .map(|row| row.block)
            .eq(cycle.iter().copied())
    })?;
    for row in &component.ranks {
        if component.scalar_rank_value(row.values)?.integer_type.sign() != IntegerSign::Unsigned {
            return None;
        }
    }

    let mut maximum = None;
    for block in &machine.blocks {
        if cycle.binary_search(&block.id).is_ok() {
            continue;
        }
        for target in block.terminator.successor_target_iter() {
            let Ok(index) = cycle.binary_search(&target) else {
                continue;
            };
            let rank = component.scalar_rank_value(component.ranks[index].values)?;
            let position = machine
                .block(&target)?
                .parameters
                .iter()
                .position(|parameter| parameter.id == rank.value)?;
            for arguments in block.terminator.scalar_arguments_to(target) {
                let actual = *arguments.get(position)?;
                let initial =
                    super::literal(machine, actual).or_else(|| formal_limit(machine, actual))?;
                maximum = maximum.max(Some(initial));
            }
        }
    }
    maximum?.checked_add(1)
}

// Only consume a direct literal upper bound on the exact machine parameter.
// Looking at a sample call site would miss other possible callers.
fn formal_limit(machine: &TerminalMachine, value: ValueId) -> Option<u64> {
    if !machine
        .parameters
        .iter()
        .any(|parameter| parameter.id == value)
    {
        return None;
    }
    machine
        .requires
        .iter()
        .filter_map(|requirement| match requirement {
            Proposition::LessOrEqual(
                ScalarTerm::Value { id, .. },
                ScalarTerm::Integer {
                    value: IntegerValue::Unsigned(limit),
                    ..
                },
            ) if *id == value => u64::try_from(*limit).ok(),
            _ => None,
        })
        .min()
}
