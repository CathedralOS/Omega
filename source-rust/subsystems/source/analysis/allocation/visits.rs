// Computes a sound upper bound on visits to a ranked cyclic component per machine invocation.
//
// A site inside `cycle` cannot execute again without completing a cycle, and
// a checked natural-number SCC rank never increases and falls strictly on
// every complete cycle (see Psi `control_flow.md`). Therefore, if every rank
// in the component is unsigned and every external entry edge supplies an
// initial rank at most `maximum`, the cycle can be visited at most
// `maximum + 1` times.
use semantic_vocabulary::{BlockId, IntegerSign, ValueId};
use std::cell::OnceCell;
use terminal_psi::{TerminalMachine, TerminalRankedScc};
use terminal_semantics::MachineScalarIndex;

pub(super) fn upper_bound<'machine>(
    machine: &'machine TerminalMachine,
    scalar_index: &OnceCell<MachineScalarIndex<'machine>>,
    cycle: &[BlockId],
) -> Option<u64> {
    // If the machine entry block is inside the cycle, there is no external
    // entry edge from which to bound the initial rank.
    if cycle.binary_search(&machine.entry).is_ok() {
        return None;
    }
    let TerminalRankedScc::Natural(components) = machine.ranked_scc.as_ref()? else {
        return None;
    };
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
                let initial = super::unsigned_literal(machine, scalar_index, actual)
                    .or_else(|| formal_limit(machine, actual))?;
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
    crate::requires::literal_scalar_upper_bound(&machine.requires, value)
}
