// Admits producer-supplied scalar block invariants and checks that every incoming edge carries a matching arrival obligation.

use semantic_vocabulary::{BlockId, MachineId};
use terminal_check_tables::edges::Destination;
use terminal_check_tables::values::ValueOrigin;
use terminal_check_tables::{Checked, Construct, MachineTables, RefusalReason};
use terminal_psi::{ScalarBlockInvariant, TerminalMachine};

use crate::refusal;

/// The block `id` names, at its dense position in the machine.
pub(crate) fn block(lowered: &TerminalMachine, id: BlockId) -> Option<&terminal_psi::Block> {
    usize::try_from(id.get() - 1)
        .ok()
        .and_then(|position| lowered.blocks.get(position))
        .filter(|block| block.id == id)
}

// Admits one producer-supplied invariant row before its predicate is exposed
// as a BlockInvariant hypothesis. We never infer or weaken declared invariants:
// the predicate may name only machine formals and the head block's own
// parameters, and every incoming edge must appear exactly once with a matching
// ArrivalInvariant obligation, otherwise an unproved hypothesis would enter
// the loop (wiki/spec/terminal-psi/control_flow.md).
pub(crate) fn admit(
    machine: MachineId,
    lowered: &TerminalMachine,
    tables: &MachineTables,
    invariant: &ScalarBlockInvariant,
    graph: &crate::graph::Graph,
) -> Checked<()> {
    let header = invariant.header;
    let refuse = |detail: &str| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Block(header),
            detail,
        )
    };
    if block(lowered, header).is_none() || header == lowered.entry {
        return Err(refuse("a block invariant names no block it may stand on"));
    }
    let mut scoped = true;
    invariant.predicate.visit_value_ids(|value| {
        if !scoped {
            return;
        }
        scoped = match tables.values.get(value).map(|row| row.origin) {
            Some(ValueOrigin::MachineParameter { .. }) => true,
            Some(ValueOrigin::BlockParameter { block, .. }) => block == header,
            _ => false,
        };
    });
    if !scoped {
        return Err(refuse("a block invariant names a value outside its scope"));
    }
    // Lowering issues arrivals in edge order. Accept any ordering that names
    // every actual incoming edge exactly once, including independently formed rows.
    let incoming = graph.incoming_edges(header)?;
    if invariant.arrivals.len() < incoming.len() {
        return Err(refuse(
            "an edge into a block owes its invariant not exactly once",
        ));
    }
    if !invariant
        .arrivals
        .iter()
        .map(|row| row.edge)
        .eq(incoming.iter().copied())
    {
        let mut declared = invariant
            .arrivals
            .iter()
            .map(|row| row.edge)
            .collect::<Vec<_>>();
        declared.sort_unstable();
        for edge in incoming {
            let start = declared.partition_point(|candidate| candidate < edge);
            if declared.get(start) != Some(edge) || declared.get(start + 1) == Some(edge) {
                return Err(refuse(
                    "an edge into a block owes its invariant not exactly once",
                ));
            }
        }
    }
    for arrival in &invariant.arrivals {
        let kind = tables
            .obligations
            .get(arrival.obligation)
            .map(|row| row.kind);
        let enters = tables.edges.get(arrival.edge).map(|row| row.destination);
        if kind
            != Some(
                terminal_check_tables::obligations::ObligationKind::ArrivalInvariant {
                    edge: arrival.edge,
                },
            )
            || enters != Some(Destination::Block(header))
        {
            return Err(refuse(
                "internal compiler error: block invariant arrival references a mismatched edge or proof check",
            ));
        }
    }
    Ok(())
}
