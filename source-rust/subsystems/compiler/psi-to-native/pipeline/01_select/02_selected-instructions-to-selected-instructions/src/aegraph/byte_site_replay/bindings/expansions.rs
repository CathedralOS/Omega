//! Compare selected loop bodies when a nested call to a retained leaf
//! disappears. The caller's tags identify the outer site only. Require
//! the same ordered branch graph and a bijection on computation operands.
use super::{Input, Site};

#[derive(Default)]
pub(in crate::aegraph::byte_site_replay) struct Audit(Vec<Snapshot>);
struct Snapshot {
    literals: Vec<LiteralCopy>,
    serial: usize,
    machine: u64,
    graph: Graph,
}
struct Graph {
    entry: usize,
    registers: Vec<String>,
    blocks: Vec<Block>,
}
struct Block {
    tag: Option<u64>,
    next: [Option<usize>; 2],
    branch: String,
    rows: Vec<Row>,
}
struct Row {
    kind: String,
    reads: Vec<usize>,
    writes: Vec<usize>,
}

fn tag(row: &Site) -> Option<u64> {
    row.operations.strip_suffix(',')?.parse().ok()
}

fn computation(row: &Site, input: &Input) -> Option<Row> {
    if row.kind == "CopyI64" {
        return None;
    }
    // Frame folding can replace an unused address calculation. Keep its
    // offset but give no credit for the address base or the unused result.
    if let [destination] = row.writes.as_slice()
        && input.registers[*destination].uses == 0
        && (row.kind.starts_with("AddressOffset{") || row.kind.starts_with("FrameAddress{"))
        && let Some((_, tail)) = row.kind.rsplit_once("byte_offset:")
        && let Some((offset, _)) = tail.split_once('}')
    {
        return Some(Row {
            kind: format!("unused address offset {offset}"),
            reads: Vec::new(),
            writes: Vec::new(),
        });
    }
    Some(Row {
        kind: row.kind.clone(),
        reads: row.reads.clone(),
        writes: row.writes.clone(),
    })
}

impl Audit {
    pub(in crate::aegraph::byte_site_replay) fn record(
        &mut self,
        machine: u64,
        input: &Input,
        stream: &str,
    ) {
        let edges = input.flow.outgoing();
        if edges.is_empty() {
            return;
        }
        let blocks = input
            .blocks
            .windows(2)
            .zip(edges)
            .map(|(range, &next)| {
                let (branch, body) = input.rows[range[0]..range[1]].split_last().unwrap();
                let owner =
                    tag(branch).filter(|owner| body.iter().all(|row| tag(row) == Some(*owner)));
                Block {
                    tag: owner,
                    next,
                    branch: branch.kind.clone(),
                    rows: body
                        .iter()
                        .filter_map(|row| computation(row, input))
                        .collect(),
                }
            })
            .collect();
        let registers = stream
            .split_once('!')
            .unwrap()
            .0
            .split_terminator(';')
            .map(|declaration| {
                let mut fields = declaration.split('~').skip(1);
                let class = fields.next().unwrap();
                let kind = fields.next().unwrap();
                let origin = fields.next().unwrap();
                let definition = fields.next().unwrap();
                let value = origin
                    .split_once("source_value:ValueId(")
                    .map(|(_, tail)| tail.split_once(')').unwrap().0)
                    .unwrap_or("");
                format!("{class}~{kind}~{value}~{definition}")
            })
            .collect::<Vec<_>>();
        assert_eq!(registers.len(), input.registers.len());
        self.0.push(Snapshot {
            literals: literal_copies(input, stream),
            serial: input.serial,
            machine,
            graph: Graph {
                entry: input.flow.entry_block(),
                registers,
                blocks,
            },
        });
    }

    pub(in crate::aegraph::byte_site_replay) fn check_literal(
        &self,
        stage: (usize, usize),
        machine: u64,
        literal: &Literal,
    ) {
        let mut counts = [0, 0];
        for snapshot in self
            .0
            .iter()
            .filter(|row| row.machine == machine && row.serial > stage.0 && row.serial <= stage.1)
        {
            counts[usize::from(snapshot.serial == stage.1)] += 1;
            assert_eq!(
                snapshot
                    .literals
                    .iter()
                    .filter(|copy| copy.agrees(literal))
                    .count(),
                1,
                "missing or ambiguous selected literal copy in snapshot {}",
                snapshot.serial
            );
        }
        assert!(counts[0] > 0 && counts[1] == 1, "missing literal snapshot");
    }
    pub(in crate::aegraph::byte_site_replay) fn check(
        &self,
        stage: (usize, usize),
        caller: u64,
        operation: u64,
        leaf: u64,
    ) {
        let mut counts = Vec::new();
        for published in [false, true] {
            let graph = |machine| {
                let mut graphs = self.0.iter().filter(|row| {
                    row.machine == machine
                        && if published {
                            row.serial == stage.1
                        } else {
                            row.serial > stage.0 && row.serial < stage.1
                        }
                });
                let result = &graphs.next().expect("missing expansion snapshot").graph;
                assert!(graphs.next().is_none(), "ambiguous expansion snapshot");
                result
            };
            let reference = graph(leaf);
            let candidate = graph(caller);
            let found = reference.locate(candidate, operation);
            assert_eq!(
                found.len(),
                1,
                "missing or ambiguous nested leaf caller {caller} operation {operation} leaf {leaf} published {published}"
            );
            counts.push(found[0]);
        }
        eprintln!(
            "DAG nested leaf caller={caller} operation={operation} leaf={leaf} visit_rows={} exact={} published_rows={}",
            counts[0].0, counts[0].1, counts[1].0
        );
    }
}

struct Mapping {
    forward: Vec<Option<usize>>,
    reverse: Vec<Option<usize>>,
}
impl Mapping {
    fn new(left: usize, right: usize) -> Self {
        Self {
            forward: vec![None; left],
            reverse: vec![None; right],
        }
    }
    fn bind(&mut self, left: usize, right: usize) -> bool {
        *self.forward[left].get_or_insert(right) == right
            && *self.reverse[right].get_or_insert(left) == left
    }
    fn operands(&mut self, left: &[usize], right: &[usize]) -> bool {
        left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|(&original, &copy)| self.bind(original, copy))
    }
}
impl Graph {
    // Entry setup is outside the comparison. Start at the first branch
    // after a straight-line prologue. Bound all walks even for bad traces.
    fn header(&self) -> Option<usize> {
        let mut block = self.entry;
        for _ in &self.blocks {
            match self.blocks[block].next {
                [Some(next), None] => block = next,
                [Some(_), Some(_)] => return Some(block),
                _ => return None,
            }
        }
        None
    }
    fn skip_moves(&self, mut block: usize, owner: Option<u64>) -> Option<usize> {
        for _ in &self.blocks {
            let current = &self.blocks[block];
            if owner.is_some() && current.tag != owner {
                return None;
            }
            if current.rows.is_empty()
                && let [Some(next), None] = current.next
            {
                block = next;
            } else {
                return Some(block);
            }
        }
        None
    }
    fn locate(&self, candidate: &Self, operation: u64) -> Vec<(usize, usize)> {
        let Some(header) = self.header() else {
            return Vec::new();
        };
        let mut reachable = vec![false; candidate.blocks.len()];
        let mut pending = vec![candidate.entry];
        while let Some(block) = pending.pop() {
            if !std::mem::replace(&mut reachable[block], true) {
                pending.extend(candidate.blocks[block].next.iter().flatten().copied());
            }
        }
        candidate
            .blocks
            .iter()
            .enumerate()
            .filter(|(index, block)| {
                reachable[*index]
                    && block.tag == Some(operation)
                    && block.next[1].is_some()
                    && block.branch == self.blocks[header].branch
                    && block.rows.len() == self.blocks[header].rows.len()
            })
            .filter_map(|(start, _)| self.compare(header, candidate, start, operation))
            .collect()
    }
    fn compare(
        &self,
        header: usize,
        candidate: &Self,
        start: usize,
        operation: u64,
    ) -> Option<(usize, usize)> {
        let mut blocks = Mapping::new(self.blocks.len(), candidate.blocks.len());
        let mut registers = Mapping::new(self.registers.len(), candidate.registers.len());
        let mut pending = vec![(header, start)];
        let mut join = None;
        let mut rows = 0;
        let mut exact = 0;
        let mut loop_edge = false;
        while let Some((original, copy)) = pending.pop() {
            let seen = blocks.forward[original].is_some();
            if !blocks.bind(original, copy) {
                return None;
            }
            if seen {
                loop_edge |= original == header;
                continue;
            }
            let left = &self.blocks[original];
            let right = &candidate.blocks[copy];
            if right.tag != Some(operation)
                || left.rows.len() != right.rows.len()
                || left.branch != right.branch
            {
                return None;
            }
            for (before, after) in left.rows.iter().zip(&right.rows) {
                if before.kind != after.kind
                    || !registers.operands(&before.reads, &after.reads)
                    || !registers.operands(&before.writes, &after.writes)
                {
                    return None;
                }
                rows += 1;
                exact += usize::from(
                    before
                        .kind
                        .contains("accepted_fact:AcceptedObligationFactIdentity("),
                );
            }
            if left.next == [None, None] {
                let [Some(exit), None] = right.next else {
                    return None;
                };
                if *join.get_or_insert(exit) != exit {
                    return None;
                }
                continue;
            }
            for (source, target) in left.next.into_iter().zip(right.next) {
                match (source, target) {
                    (Some(source), Some(target)) => pending.push((
                        self.skip_moves(source, None)?,
                        candidate.skip_moves(target, Some(operation))?,
                    )),
                    (None, None) => {}
                    _ => return None,
                }
            }
        }
        let exit = join?;
        let continuation = &candidate.blocks[exit];
        if !loop_edge
            || blocks.reverse[exit].is_some()
            || !continuation.rows.is_empty()
            || continuation.tag != Some(operation)
            || !matches!(continuation.next, [Some(_), None])
        {
            return None;
        }
        let resume = continuation.next[0]?;
        if resume == exit || blocks.reverse[resume].is_some() {
            return None;
        }
        // External control flow may only enter the matched loop at its
        // header. A jump into the middle could bypass a check.
        for (index, block) in candidate.blocks.iter().enumerate() {
            if blocks.reverse[index].is_some() {
                continue;
            }
            for &target in block.next.iter().flatten() {
                if target == exit || (target != start && blocks.reverse[target].is_some()) {
                    return None;
                }
            }
        }
        for (source, destination) in registers.forward.iter().enumerate() {
            if let Some(destination) = destination
                && self.registers[source] != candidate.registers[*destination]
            {
                return None;
            }
        }
        Some((rows, exact))
    }
}

pub(in crate::aegraph::byte_site_replay) struct Literal {
    pub(in crate::aegraph::byte_site_replay) call: u64,
    pub(in crate::aegraph::byte_site_replay) slot: usize,
    pub(in crate::aegraph::byte_site_replay) actual: u64,
    pub(in crate::aegraph::byte_site_replay) formal: u64,
    pub(in crate::aegraph::byte_site_replay) scalar: String,
    pub(in crate::aegraph::byte_site_replay) value: u128,
    pub(in crate::aegraph::byte_site_replay) definition: u64,
    pub(in crate::aegraph::byte_site_replay) block: u64,
    pub(in crate::aegraph::byte_site_replay) node: usize,
}

struct LiteralCopy {
    call: u64,
    constant: String,
    references: String,
    source: String,
    destination: String,
}

fn declaration(text: &str, register: usize, instruction: u32) -> Option<String> {
    let fields = text.strip_prefix(&format!("{register}~0~"))?;
    let (kind, tail) = fields.split_once(&format!(
        "~InstructionResult{{instruction:SelectedInstructionId({instruction}),source_value:ValueId("
    ))?;
    let (value, tail) = tail.split_once(")}~")?;
    let site = tail.strip_suffix("~None~")?;
    Some(format!("{kind}~{value}~{site}"))
}

fn literal_copies(input: &Input, stream: &str) -> Vec<LiteralCopy> {
    let declarations = stream
        .split_once('!')
        .unwrap()
        .0
        .split_terminator(';')
        .collect::<Vec<_>>();
    let mut copies = Vec::new();
    let mut reached = vec![false; input.flow.outgoing().len()];
    let mut pending = vec![input.flow.entry_block()];
    while let Some(block) = pending.pop() {
        if !std::mem::replace(&mut reached[block], true) {
            pending.extend(input.flow.outgoing()[block].iter().flatten().copied());
        }
    }
    for (bounds, reachable) in input.blocks.windows(2).zip(reached) {
        if !reachable {
            continue;
        }
        let (branch, body) = input.rows[bounds[0]..bounds[1]].split_last().unwrap();
        let Some(call) = tag(branch) else {
            continue;
        };
        for (offset, row) in body.iter().enumerate() {
            let ([source], [destination]) = (row.reads.as_slice(), row.writes.as_slice()) else {
                continue;
            };
            if row.kind != "CopyI64"
                || tag(row) != Some(call)
                || input.registers[*source].definitions != 1
                || input.registers[*destination].definitions != 1
            {
                continue;
            }
            let Some(writer) = input.registers[*source].producer else {
                continue;
            };
            if !(bounds[0]..bounds[0] + offset).contains(&writer) {
                continue;
            }
            let producer = &input.rows[writer];
            if !producer.kind.starts_with("MaterializeI64{value:Unsigned(")
                || !producer.reads.is_empty()
                || producer.writes != [*source]
            {
                continue;
            }
            if let (Some(source), Some(destination)) = (
                declaration(declarations[*source], *source, producer.id),
                declaration(declarations[*destination], *destination, row.id),
            ) {
                copies.push(LiteralCopy {
                    call,
                    constant: producer.kind.clone(),
                    references: producer.operations.clone(),
                    source,
                    destination,
                });
            }
        }
    }
    copies
}

impl LiteralCopy {
    fn agrees(&self, literal: &Literal) -> bool {
        let Literal {
            call,
            slot,
            actual,
            formal,
            scalar,
            value,
            definition,
            block,
            node,
        } = literal;
        self.call == *call
            && self.constant == format!("MaterializeI64{{value:Unsigned({value})}}")
            && self
                .references
                .split_terminator(',')
                .any(|id| id == definition.to_string())
            && self
                .references
                .split_terminator(',')
                .any(|id| id == format!("v{actual}"))
            && self.source
                == format!("{scalar}~{actual}~Some(Node{{block:BlockId({block}),node:{node}}})")
            && self.destination == format!("{scalar}~{formal}~Some(FunctionParameter({slot}))")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn branch(tag: Option<u64>, next: [Option<usize>; 2], reads: Vec<usize>) -> Block {
        Block {
            tag,
            next,
            branch: String::new(),
            rows: vec![Row {
                kind: "CompareI64".into(),
                reads,
                writes: vec![],
            }],
        }
    }
    #[test]
    fn scalar_literal_copy_requires_both_identities_and_the_original_definition() {
        let expected = Literal {
            call: 6,
            slot: 0,
            actual: 2,
            formal: 1,
            scalar: "word".into(),
            value: 7,
            definition: 3,
            block: 1,
            node: 2,
        };
        let record = || LiteralCopy {
            call: 6,
            constant: "MaterializeI64{value:Unsigned(7)}".into(),
            references: "3,4,v2,v3,".into(),
            source: "word~2~Some(Node{block:BlockId(1),node:2})".into(),
            destination: "word~1~Some(FunctionParameter(0))".into(),
        };
        assert!(record().agrees(&expected));
        for altered in [
            LiteralCopy {
                call: 7,
                ..record()
            },
            LiteralCopy {
                constant: "MaterializeI64{value:Unsigned(8)}".into(),
                ..record()
            },
            LiteralCopy {
                references: "4,v2,".into(),
                ..record()
            },
            LiteralCopy {
                references: "3,v3,".into(),
                ..record()
            },
            LiteralCopy {
                source: "word~2~Some(Node{block:BlockId(1),node:3})".into(),
                ..record()
            },
            LiteralCopy {
                destination: "word~1~Some(FunctionParameter(1))".into(),
                ..record()
            },
        ] {
            assert!(!altered.agrees(&expected));
        }
    }
    fn reference() -> Graph {
        Graph {
            entry: 0,
            registers: vec!["first".into(), "second".into()],
            blocks: vec![
                branch(None, [Some(0), Some(1)], vec![0, 1]),
                branch(None, [None, None], vec![1, 0]),
            ],
        }
    }
    fn copy() -> Graph {
        let mut graph = reference();
        graph.registers.swap(0, 1);
        for block in &mut graph.blocks {
            block.tag = Some(9);
            block.rows[0].reads.reverse();
        }
        graph.blocks[1].next = [Some(2), None];
        graph.blocks.push(Block {
            tag: Some(9),
            next: [Some(3), None],
            branch: String::new(),
            rows: vec![],
        });
        graph.blocks.push(branch(None, [None, None], vec![1, 0]));
        graph
    }

    #[test]
    fn loop_matches_only_with_ordered_edges_and_consistent_values() {
        let source = reference();
        assert_eq!(source.locate(&copy(), 9), [(2, 0)]);
        let mutations: [fn(&mut Graph); 9] = [
            |graph| graph.blocks[0].next.reverse(),
            |graph| graph.blocks[1].rows[0].reads.reverse(),
            |graph| graph.blocks[0].rows[0].reads[0] = 0,
            |graph| graph.blocks[0].rows[0].kind = "CompareI64Zero".into(),
            |graph| graph.blocks[1].tag = Some(10),
            |graph| graph.blocks[2].next = [Some(0), None],
            |graph| graph.registers[0] = "changed".into(),
            |graph| graph.entry = 3,
            |graph| graph.blocks[3].next = [Some(1), None],
        ];
        for mutate in mutations {
            let mut changed = copy();
            mutate(&mut changed);
            assert!(source.locate(&changed, 9).is_empty());
        }
    }

    #[test]
    fn empty_copy_cycle_fails_closed() {
        let mut changed = copy();
        changed.blocks[1].rows.clear();
        changed.blocks[1].next = [Some(1), None];
        assert!(reference().locate(&changed, 9).is_empty());
    }
}
