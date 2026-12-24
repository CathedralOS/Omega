// Records the incoming virtual interference graph and equality operations in
// producer order to `graphs.csv`; empty live ranges have no allocation domain
// and are omitted.

use super::{FunctionAllocationLegality, FunctionLiveRanges};

pub(super) fn record(
    attempt: u64,
    legality: &FunctionAllocationLegality,
    ranges: &FunctionLiveRanges,
    depths: &[u32],
) {
    let join = |entries: Vec<String>| entries.join(" ");
    let mut vertices = Vec::new();
    let mut candidates = Vec::new();
    for register in &legality.virtual_registers {
        let reg_spans = legality.spans(register);
        let Some(first) = reg_spans.first() else {
            continue;
        };
        vertices.push(register.virtual_register.0.to_string());
        let views = legality
            .span_candidates(first)
            .iter()
            .filter(|view| {
                reg_spans
                    .iter()
                    .all(|span| legality.span_candidates(span).contains(view))
                    && register
                        .early_clobber_points
                        .iter()
                        .all(|point| point.candidates.contains(view))
            })
            .map(|view| view.0.to_string())
            .collect::<Vec<_>>();
        candidates.push(if views.is_empty() {
            "-".to_owned()
        } else {
            views.join(".")
        });
    }
    let edges = join(
        ranges
            .interference
            .iter()
            .map(|edge| format!("{}.{}", edge.lower.0, edge.higher.0))
            .collect(),
    );
    let ties = join(
        ranges
            .tied_pairs
            .iter()
            .map(|tie| {
                format!(
                    "{}.{}.{}",
                    tie.use_virtual_register.0, tie.def_virtual_register.0, tie.instruction.0
                )
            })
            .collect(),
    );
    let transfers = join(
        ranges
            .edge_transfers
            .iter()
            .map(|edge| {
                format!(
                    "{}.{}.{}",
                    edge.argument.0,
                    edge.parameter.0,
                    edge.psi_edge.get()
                )
            })
            .collect(),
    );
    let early = join(
        ranges
            .early_clobbers
            .iter()
            .flat_map(|event| {
                event.uses.iter().map(move |operand| {
                    format!(
                        "{}.{}",
                        event.def_virtual_register.0, operand.virtual_register.0
                    )
                })
            })
            .collect(),
    );
    let copies = join(
        super::weighted_copies(ranges, depths)
            .map(|copy| format!("{}.{}", copy.source.0, copy.destination.0))
            .collect(),
    );
    crate::record(
        "graphs.csv",
        "machine,attempt,vertices,candidates,edges,ties,transfers,early,copies",
        &format!(
            "{},{attempt},{},{},{edges},{ties},{transfers},{early},{copies}",
            ranges.machine.get(),
            join(vertices),
            join(candidates)
        ),
    );
}
