// Capture alpha-renamed e-graph extraction choices and concrete instruction witnesses as single-line `DAGBYTES5` records when `dag-bytes` tracing is enabled.

use super::*;
use byte_cost::node_bytes;
use std::fmt::Write;

#[derive(Default)]
pub(super) struct Capture {
    graph: Option<std::sync::Arc<str>>, // Serialized decisions, cutoffs, outputs, and alpha-renamed class table.
    pub(super) exact_positions: Vec<usize>, // Sorted indices of original exact-arithmetic rows in the region.
    exact_origins: Vec<usize>, // Ordinals into `exact_positions` carried onto emitted exact rows.
    incoming: Option<std::sync::Arc<str>>, // Encoded scalar class, live units, constants, and original instruction witness.
    leaves: Option<std::sync::Arc<str>>, // Comma-separated external virtual register IDs in table visit order.
    pub(super) joined: bool, // True when a cross-separator lookback fold won, suppressing local lineage.
}

// Record selected rows independently of the e-graph. Keep the signed
// IntegerValue, exact arithmetic obligation and accepted fact in the kind.
// The cost key remains alpha-renamed, but this witness never is.
// Traces cross function boundaries. Preserve the original evidence in the
// witness even though the selected row itself only owns a local index.
pub(super) struct Witness<'a>(
    pub SelectedInstructionKind,
    pub &'a selected_instructions::SelectedPayloads,
);
impl std::fmt::Debug for Witness<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use SelectedInstructionKind as Kind;
        macro_rules! exact {
            ($($variant:ident $(($extra:ident))?),+ ) => {
                match self.0 {
                    $(Kind::$variant { $($extra,)? obligation, accepted_fact } => formatter
                        .debug_struct(stringify!($variant))
                        $(.field(stringify!($extra), &$extra))?
                        .field("obligation", &obligation)
                        .field("accepted_fact", self.1.exact_facts.get(accepted_fact).expect("selected exact fact"))
                        .finish(),)+
                    Kind::ImageAddress {reference} => formatter.debug_struct("ImageAddress")
                        .field("reference", &self.1.image(reference).expect("selected image reference")).finish(),
                    Kind::AccessorScalarAccess {form,contract,byte_offset} => formatter.debug_struct("AccessorScalarAccess")
                        .field("form",&form).field("contract",self.1.accessor_contracts.get(contract).expect("selected accessor contract"))
                        .field("byte_offset",&byte_offset).finish(),
                    other => other.fmt(formatter),
                }
            };
        }
        exact!(
            ExactDivideU64,
            ExactRemainderU64,
            WrappingRemainderI64,
            WrappingDivideI64,
            ExactDivideI64,
            ExactRemainderI64,
            SaturatingDivide(carrier),
            SaturatingRemainder(carrier),
            Bmi2ExactShiftI64(direction),
            ExactShiftLeftI64,
            ExactShiftRightI64,
            ExactShiftRightU64,
            ExactAddI64,
            ExactSubtractI64,
            ExactMultiplyI64,
            ExactAddI64Immediate(immediate),
            ExactMultiplyI64Immediate(immediate),
            ExactSubtractI64Immediate(immediate)
        )
    }
}

fn instructions(
    payloads: &selected_instructions::SelectedPayloads,
    architecture: Architecture,
    rows: &[SelectedInstruction],
    totals: &[u32],
) -> String {
    let mut result = String::new();
    for row in rows {
        let destination = row.operands.last().expect("pure definition");
        let uses = totals
            .get(destination.virtual_register.0 as usize)
            .copied()
            .unwrap_or(0);
        write!(result, "{}~{:?}~", row.id.0, Witness(row.kind, payloads)).unwrap();
        for operand in &row.operands {
            write!(
                result,
                "{}.{}.{:?},",
                operand.virtual_register.0, operand.class.0, operand.access
            )
            .unwrap();
        }
        write!(
            result,
            "~{uses}~{}~{:?}~{:?}~{:?}~",
            cost(byte_cost::encoded_bytes(architecture, row)),
            row.implicit_uses,
            row.implicit_defs,
            row.clobbers
        )
        .unwrap();
        for operation in row.provenance.operations_slice() {
            write!(result, "{},", operation.get()).unwrap();
        }
        for value in row.provenance.values_slice() {
            write!(result, "v{},", value.get()).unwrap();
        }
        for obligation in row.provenance.obligations_slice() {
            write!(result, "o{},", obligation.get()).unwrap();
        }
        result.push(';');
    }
    result.replace(' ', "")
}

fn cost(value: Option<u32>) -> String {
    value.map_or_else(|| "?".into(), |bytes| bytes.to_string())
}

fn sequence(architecture: Architecture, rows: &[SelectedInstruction]) -> String {
    cost(byte_cost::sequence_bytes(architecture, rows).and_then(|bytes| bytes.try_into().ok()))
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
    // Normalize the original row position to its ordinal in the ordered
    // exact-operation roster, before any commutation or class merging.
    pub(super) fn transport(&mut self, position: usize) {
        self.exact_origins.push(
            self.exact_positions
                .binary_search(&position)
                .expect("original exact operation"),
        );
    }

    fn lineage(&self, rewritten: bool) -> String {
        if self.joined || !rewritten || self.exact_origins.is_empty() {
            return "-".into();
        }
        self.exact_origins
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }

    pub(super) fn begin(
        &mut self,
        payloads: &selected_instructions::SelectedPayloads,
        architecture: Architecture,
        original: &[SelectedInstruction],
        totals: &[u32],
        constants: &[Option<u64>],
        live: &[RegisterUnitId],
        scalar: RegisterClassId,
    ) {
        let mut incoming = format!("{}!{:?}!", scalar.0, live).replace(' ', "");
        for source in original.iter().flat_map(SelectedInstruction::vreg_uses) {
            if let Some(value) = constants[source.0 as usize] {
                write!(incoming, "{}={value},", source.0).unwrap();
            }
        }
        incoming.push('!');
        incoming.push_str(&instructions(payloads, architecture, original, totals));
        self.incoming = Some(std::sync::Arc::from(incoming));
    }

    pub(super) fn empty(&mut self) {
        self.graph = Some(std::sync::Arc::from("empty/ empty"));
    }

    pub(super) fn record(
        &mut self,
        graph: &AeGraph,
        model: &TargetCostModel,
        plan: &DpExtraction,
        schedule: &[EClassId],
        rows: &EmitRows<'_>,
        scratch: &RegionScratch,
    ) {
        let mut ids = vec![None; graph.class_count()];
        let mut pending = Vec::new();
        let outputs = scratch
            .root_classes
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
        let mut leaves = self.leaves.as_deref().unwrap_or_default().to_owned();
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
                if !rows.can_emit_form(&graph.forms, node, &scratch.region_live_units) {
                    continue;
                }
                let (name, bytes) = if let ENode::External(_) = node {
                    ("input".into(), Some(0))
                } else if let ENode::ExternalVec(_) = node {
                    ("vector".into(), Some(0))
                } else if let ENode::ExternalBank(_, bank) = node {
                    let name = match bank {
                        RegFileClass::Gpr => "input",
                        RegFileClass::Float32 => "float32",
                        RegFileClass::Float64 => "float64",
                        RegFileClass::Vec128 => "vector",
                        RegFileClass::Vec256 => "vector256",
                        RegFileClass::Vec512 => "vector512",
                    };
                    (name.into(), Some(0))
                } else if let ENode::PureOp(operation, _) = node {
                    let name =
                        format!("{:?}({:?})", operation.result, operation.kind(&graph.forms))
                            .replace(' ', "");
                    (name, node_bytes(graph, rows, node))
                } else {
                    let bytes = node_bytes(graph, rows, node);
                    let shape = node.canonicalize(|_| EClassId(0));
                    let name = format!("{shape:?}")
                        .replace("EClassId(0)", "_")
                        .replace(' ', "");
                    (name, bytes)
                };
                let latency = model.node_latency(node);
                alternatives.push((format!("{name}~{latency}"), bytes, node_id, node));
            }
            alternatives.sort_by(|left, right| left.0.cmp(&right.0));
            if alternatives.is_empty() {
                return;
            }
            for (position, (name, bytes, node_id, node)) in alternatives.into_iter().enumerate() {
                if let ENode::External(source)
                | ENode::ExternalVec(source)
                | ENode::ExternalBank(source, _) = node
                {
                    let Some(last) = scratch.orig_last_ext_use_at(source.0 as usize) else {
                        return;
                    };
                    let cutoff = scratch
                        .live_out_vregs
                        .partition_point(|&(_, position)| position < last);
                    write!(cutoffs, ",{cutoff}").unwrap();
                    write!(leaves, "{},", source.0).unwrap();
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
        if !leaves.is_empty() {
            self.leaves = Some(std::sync::Arc::from(leaves));
        }
        if !eligible {
            decisions = "!".into();
        }
        if !outputs.is_empty() {
            self.graph = Some(std::sync::Arc::from(format!(
                "{decisions}/{cutoffs} {outputs} {table}"
            )));
        }
    }

    pub(super) fn row(
        self,
        architecture: Architecture,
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
        let before = sequence(architecture, original);
        let after = rewrite.map_or_else(|| before.clone(), |rows| sequence(architecture, rows));
        let payload = self.graph.as_deref().unwrap_or("uncaptured");
        format!("{mode} {before} {after} {payload}")
    }

    pub(super) fn finish(
        self,
        payloads: &selected_instructions::SelectedPayloads,
        arch: Architecture,
        (visit, block, start): (usize, usize, usize),
        original: &[SelectedInstruction],
        rewrite: Option<&[SelectedInstruction]>,
    ) {
        if rewrite.is_none() && std::env::var_os("OMEGA_DAG_EXPLAIN").is_some() {
            eprintln!(
                "DAG original {:?}",
                original.iter().map(|row| &row.kind).collect::<Vec<_>>()
            );
        }
        let width = original.len();
        let retained = rewrite.map_or_else(
            || "=".into(),
            |rows| instructions(payloads, arch, rows, &[]),
        );
        let witness = format!(
            "{}!{}!{retained}",
            self.incoming.as_deref().unwrap_or_default(),
            self.leaves.as_deref().unwrap_or_default()
        );
        let lineage = self.lineage(rewrite.is_some());
        let row = self.row(arch, original, rewrite);
        eprintln!("DAGBYTES5 {arch:?} {visit} {block} {start} {width} {lineage} {witness} {row}");
    }
}

#[cfg(test)]
mod tests {
    use super::Capture;

    #[test]
    fn only_committed_local_rewrites_report_exact_origins() {
        let mut capture = Capture::default();
        capture.exact_positions.extend([2, 4, 7]);
        capture.transport(7);
        capture.transport(2);
        assert_eq!(capture.lineage(true), "2,0");
        assert_eq!(capture.lineage(false), "-");
        capture.joined = true;
        assert_eq!(capture.lineage(true), "-");
    }
}
