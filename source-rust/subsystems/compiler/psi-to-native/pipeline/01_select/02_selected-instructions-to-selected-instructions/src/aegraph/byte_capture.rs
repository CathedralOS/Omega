//! A self-contained, single-line snapshot per production region. Keep the
//! extractor's choice separate from the profitability and emission decision.
use super::*;
use byte_cost::encoded_bytes;
use std::fmt::Write;

#[derive(Default)]
pub(super) struct Capture {
    graph: Option<String>,
    pub(super) joined: bool,
}

fn cost(value: Option<u32>) -> String {
    value.map_or_else(|| "?".into(), |bytes| bytes.to_string())
}

fn sequence(arch: Architecture, rows: &[SelectedInstruction]) -> String {
    cost(rows.iter().try_fold(0u32, |total, row| {
        total.checked_add(encoded_bytes(arch, row)?)
    }))
}

// Alpha-rename by first visit from ordered outputs. Class IDs and virtual
// register numbers are local to a compilation and must not enter the key.
fn intern(class: EClassId, pending: &mut Vec<EClassId>, ids: &mut [Option<usize>]) -> usize {
    *ids[class.0 as usize].get_or_insert_with(|| {
        pending.push(class);
        pending.len() - 1
    })
}

impl Capture {
    pub(super) fn empty(&mut self) {
        self.graph = Some("empty/ empty".into());
    }

    pub(super) fn record(
        &mut self,
        graph: &AeGraph,
        roots: &[EClassId],
        plan: &DpExtraction,
        schedule: &[EClassId],
        rows: &EmitRows<'_>,
        scratch: &RegionScratch,
    ) {
        let mut ids = vec![None; graph.class_count()];
        let mut pending = Vec::new();
        let outputs = roots
            .iter()
            .map(|&root| intern(graph.find_const(root), &mut pending, &mut ids).to_string())
            .collect::<Vec<_>>()
            .join(",");
        let mut selected = vec![None; graph.class_count()];
        for &class in schedule {
            let slot = &mut selected[graph.find_const(class).0 as usize];
            let Some(entry) = plan.class_cost(graph, class) else {
                return;
            };
            if slot.replace(entry.best_node).is_some() {
                return;
            }
        }
        let mut decisions = String::new();
        let mut table = String::new();
        let mut cursor = 0;
        let mut eligible = true;
        let mut cutoffs = String::new();
        while cursor < pending.len() {
            if cursor != 0 {
                decisions.push(',');
                table.push('|');
            }
            let class = pending[cursor];
            let chosen = selected[class.0 as usize];
            let mut winner = None;
            let mut alternatives = Vec::new();
            for &node_id in graph.class_nodes(class) {
                let node = graph.node(node_id);
                if !rows.can_emit_node(node, &scratch.region_live_units) {
                    continue;
                }
                let (name, bytes) = if let ENode::External(_) = node {
                    ("input".into(), Some(0))
                } else if let ENode::ExternalVec(_) = node {
                    ("vector".into(), Some(0))
                } else {
                    let row = rows.build_instruction(
                        node,
                        VirtualRegisterId(u32::MAX),
                        SelectedInstructionId(0),
                        SelectedInstructionProvenance::default(),
                        |child| Some(VirtualRegisterId(graph.find_const(child).0)),
                    );
                    let bytes = row.as_ref().and_then(|row| encoded_bytes(rows.arch, row));
                    // Keep opcode, transforms and immediate bits. Edges are
                    // stored separately, with sharing and operand order.
                    let shape = node.canonicalize(|_| EClassId(0));
                    let name = format!("{shape:?}")
                        .replace("EClassId(0)", "_")
                        .replace(' ', "");
                    (name, bytes)
                };
                let latency = TargetCostModel::for_architecture(rows.arch).node_latency(node);
                alternatives.push((format!("{name}~{latency}"), bytes, node_id, node));
            }
            alternatives.sort_by(|left, right| left.0.cmp(&right.0));
            if alternatives.is_empty() {
                return;
            }
            for (position, (name, bytes, node_id, node)) in alternatives.into_iter().enumerate() {
                if let ENode::External(source) | ENode::ExternalVec(source) = node {
                    let Some(last) = scratch.orig_last_ext_use[source.0 as usize] else {
                        return;
                    };
                    let cutoff = scratch
                        .live_out_vregs
                        .partition_point(|&(_, position)| position < last);
                    write!(cutoffs, ",{cutoff}").unwrap();
                }
                if position != 0 {
                    table.push(';');
                }
                if Some(node_id) == chosen {
                    winner = Some(position);
                }
                write!(table, "{name}@{}", cost(bytes)).unwrap();
                let (children, count) = node.children();
                for &child in &children[..count] {
                    let index = intern(graph.find_const(child), &mut pending, &mut ids);
                    write!(table, ",{index}").unwrap();
                }
            }
            if let Some(index) = winner {
                write!(decisions, "{index}").unwrap();
            } else {
                eligible &= chosen.is_none();
                decisions.push('-');
            }
            cursor += 1;
        }
        if !eligible {
            decisions = "!".into();
        }
        if !outputs.is_empty() {
            self.graph = Some(format!("{decisions}/{cutoffs} {outputs} {table}"));
        }
    }

    pub(super) fn row(
        self,
        arch: Architecture,
        original: &[SelectedInstruction],
        rewrite: Option<&[SelectedInstruction]>,
    ) -> String {
        let mode = if self.joined {
            "joined"
        } else if rewrite.is_some() {
            "rewrite"
        } else {
            "keep"
        };
        let before = sequence(arch, original);
        let after = rewrite.map_or_else(|| before.clone(), |rows| sequence(arch, rows));
        let payload = self.graph.as_deref().unwrap_or("uncaptured");
        format!("{mode} {before} {after} {payload}")
    }

    pub(super) fn finish(
        self,
        arch: Architecture,
        original: &[SelectedInstruction],
        rewrite: Option<&[SelectedInstruction]>,
    ) {
        if rewrite.is_none() && std::env::var_os("OMEGA_DAG_EXPLAIN").is_some() {
            eprintln!(
                "DAG original {:?}",
                original.iter().map(|row| &row.kind).collect::<Vec<_>>()
            );
        }
        eprintln!("DAGBYTES2 {arch:?} {}", self.row(arch, original, rewrite));
    }
}
