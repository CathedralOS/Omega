// Structural isomorphism verifier for inlined loop bodies when a nested call to a retained
// leaf machine disappears. We snapshot each function's selected CFG (`Graph`)—stripping
// interior `CopyI64` noise into edge `Moves` (`transfers`) and boundary `Transfers`—then
// locate the unique inlined copy of the leaf's loop inside the caller for both the visit
// snapshot and the published snapshot. A match requires an ordered branch-graph bijection,
// a bijection on all computation operands (`Mapping`), single-entry control flow into the
// loop header, matching initial scalar setups (`entry`), matching structural pointer places
// (`places`), and matching loop-carried edge moves (`transfers`). We also verify standalone
// scalar literal argument copies (`check_literal`).
//
// Scope boundary: caller tags identify only the outer invocation site, so we never rely on
// tag equality alone to claim equivalence; unused frame-address offsets are normalized to
// their byte offset with no credit for the base register or unused destination.
#[path = "expansions/entry.rs"]
mod entry;
#[path = "expansions/places.rs"]
mod places;
pub(in crate::aegraph::byte_site_replay) use places::Place;
pub(in crate::aegraph::byte_site_replay) struct Setup {
    pub(in crate::aegraph::byte_site_replay) scalars: Vec<Initial>, // Expected initial scalar literal setups.
    pub(in crate::aegraph::byte_site_replay) places: Vec<Place>, // Expected structural pointer arguments.
}
pub(in crate::aegraph::byte_site_replay) use entry::Initial;
#[path = "expansions/transfers.rs"]
mod transfers;
use super::{Input, Site};
use std::sync::Arc;
use transfers::Moves;

#[derive(Default)]
pub(in crate::aegraph::byte_site_replay) struct Audit(Vec<Snapshot>);
struct Snapshot {
    literals: Vec<LiteralCopy>, // Reachable local literal-to-parameter copies in this snapshot.
    serial: usize,              // `DAGPASS2` snapshot serial (distinguishes visit vs published).
    machine: u64,               // Machine ID for this snapshot.
    graph: Graph,               // Stripped CFG and register metadata used for loop isomorphism.
}
struct Graph {
    pointers: Vec<Option<places::Pointer>>, // Per-register pointer provenance parsed by `places`.
    formals: Vec<bool>, // True for uniquely defined ABI `EntryParameter` registers.
    private: Vec<bool>, // True for single-def, single-use, non-edge-written registers.
    entry: usize,       // Entry block index from `Input::flow`.
    registers: Vec<Arc<str>>, // Canonical `class~kind~value~definition` per register.
    blocks: Vec<Block>, // CFG blocks in layout order.
}
// Retain only the boundary moves needed to check scalar result delivery;
// interior copies are checked separately against the edge assignments.
#[derive(Default)]
struct Transfers {
    returned: Option<usize>,  // Register returned directly by a leaf exit block.
    delivered: Option<usize>, // Register copied out of an inlined exit block into the join.
    empty_jump: bool,         // True when a block has no body rows and no terminator reads.
    first: Option<(usize, usize)>, // First `(src, dst)` `CopyI64` in the block, for resume checks.
}
fn scalar_copy(row: &Site) -> Option<(usize, usize)> {
    let ([source], [destination]) = (row.reads.as_slice(), row.writes.as_slice()) else {
        return None;
    };
    (row.kind.as_ref() == "CopyI64" && source != destination).then_some((*source, *destination))
}

impl Transfers {
    fn read(body: &[Site], branch: &Site, input: &Input) -> Self {
        let mut result = Self {
            first: body.first().and_then(scalar_copy),
            ..Self::default()
        };
        if !branch.writes.is_empty() {
            return result;
        }
        result.empty_jump = body.is_empty() && branch.reads.is_empty();
        let Some((last, prefix)) = body.split_last() else {
            return result;
        };
        if prefix.iter().any(|row| row.kind.as_ref() == "CopyI64") {
            return result;
        }
        let (source, destination) = if last.kind.as_ref() == "CopyI64" {
            let Some((source, destination)) = scalar_copy(last) else {
                return result;
            };
            if prefix
                .last()
                .is_none_or(|producer| producer.writes != [source])
            {
                return result;
            }
            (source, destination)
        } else {
            let [source] = last.writes.as_slice() else {
                return result;
            };
            (*source, *source)
        };
        // The final computation is paired by the register bijection. The
        // retained body may copy its result once before returning it.
        if branch.reads == [destination] {
            result.returned = Some(destination);
        } else if branch.reads.is_empty()
            && source != destination
            && input.registers[destination].edge_writes == 0
        {
            result.delivered = Some(destination);
        }
        result
    }
}
struct Block {
    moves: Option<Moves>, // Sequential + parallel edge copy summary (`None` if unverified).
    transfers: Transfers, // Boundary copy summary for return/delivery/resume matching.
    tag: Option<u64>,     // Uniform Psi operation ID shared by every row and branch, if any.
    next: [Option<usize>; 2], // Ordered outgoing CFG edges (`[fallthrough/true, false]`).
    branch: Arc<str>,     // Terminator opcode name.
    rows: Vec<Row>,       // Non-copy computation rows in execution order.
}
struct Row {
    kind: Arc<str>,     // Opcode name (or normalized unused address offset string).
    reads: Vec<usize>,  // Read virtual register indices.
    writes: Vec<usize>, // Written virtual register indices.
}

fn tag(row: &Site) -> Option<u64> {
    row.operations.strip_suffix(',')?.parse().ok()
}

fn computation(row: &Site, input: &Input) -> Option<Row> {
    if row.kind.as_ref() == "CopyI64" {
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
            kind: Arc::from(format!("unused address offset {offset}")),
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
            .enumerate()
            .map(|(index, (range, &next))| {
                let (branch, body) = input.rows[range[0]..range[1]].split_last().unwrap();
                let owner =
                    tag(branch).filter(|owner| body.iter().all(|row| tag(row) == Some(*owner)));
                Block {
                    moves: Moves::read(input, index, body, branch),
                    transfers: Transfers::read(body, branch, input),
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
        let mut pointers = Vec::new();
        let mut formals = Vec::new();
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
                let register = &input.registers[formals.len()];
                pointers.push(places::pointer(input, formals.len(), declaration));
                let value = origin
                    .split_once("source_value:ValueId(")
                    .map(|(_, tail)| tail.split_once(')').unwrap().0)
                    .unwrap_or("");
                let slot = definition
                    .strip_prefix("Some(FunctionParameter(")
                    .and_then(|tail| tail.strip_suffix("))"))
                    .and_then(|number| number.parse::<usize>().ok());
                let bound = fields
                    .next()
                    .is_some_and(|binding| binding.starts_with("Some(RegisterViewId("));
                let formal = slot.is_some_and(|slot| {
                    origin
                        == format!(
                            "EntryParameter{{source_value:ValueId({value}),parameter_index:{slot}}}"
                        )
                });
                formals.push(
                    bound && formal && register.definitions == 1 && register.producer.is_none(),
                );
                Arc::from(format!("{class}~{kind}~{value}~{definition}"))
            })
            .collect::<Vec<_>>();
        assert_eq!(registers.len(), input.registers.len());
        self.0.push(Snapshot {
            literals: literal_copies(input, stream),
            serial: input.serial,
            machine,
            graph: Graph {
                pointers,
                formals,
                private: input
                    .registers
                    .iter()
                    .map(|row| row.definitions == 1 && row.uses == 1 && row.edge_writes == 0)
                    .collect(),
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
        expected: &str,
        initial: &Setup,
    ) {
        assert!(
            !initial.scalars.is_empty(),
            "missing initial loop arguments"
        );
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
            let found = reference.locate(candidate, operation, expected, initial);
            assert_eq!(
                found.len(),
                1,
                "missing or ambiguous nested leaf caller {caller} operation {operation} leaf {leaf} published {published}"
            );
            counts.push(found[0]);
        }
        eprintln!(
            "DAG nested leaf caller={caller} operation={operation} leaf={leaf} visit_rows={} exact={} published_rows={} visit_returns={} published_returns={} visit_assignments={} published_assignments={} initial_scalars={} structural_arguments={}",
            counts[0].0,
            counts[0].1,
            counts[1].0,
            counts[0].2,
            counts[1].2,
            counts[0].3,
            counts[1].3,
            initial.scalars.len(),
            initial.places.len()
        );
    }
}

// Partial bijection between reference indices (`left`) and inlined candidate indices (`right`).
struct Mapping {
    forward: Vec<Option<usize>>, // `forward[left] == Some(right)` iff `reverse[right] == Some(left)`.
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
    // Pair computations starting at the first branch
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
    fn locate(
        &self,
        candidate: &Self,
        operation: u64,
        expected: &str,
        initial: &Setup,
    ) -> Vec<(usize, usize, usize, usize)> {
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
            .filter_map(|(start, _)| {
                self.compare(header, candidate, start, operation, expected, initial)
            })
            .collect()
    }
    fn compare(
        &self,
        header: usize,
        candidate: &Self,
        start: usize,
        operation: u64,
        expected: &str,
        initial: &Setup,
    ) -> Option<(usize, usize, usize, usize)> {
        let mut blocks = Mapping::new(self.blocks.len(), candidate.blocks.len());
        let mut registers = Mapping::new(self.registers.len(), candidate.registers.len());
        let mut pending = vec![(header, start)];
        let mut join = None;
        let mut returns = 0;
        let mut result = None;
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
                let [source] = left.rows.last()?.writes.as_slice() else {
                    return None;
                };
                let delivered = right.transfers.delivered?;
                let scalar = expected.split('~').nth(1)?;
                if *join.get_or_insert(exit) != exit
                    || self.registers[*source] != self.registers[left.transfers.returned?]
                    || !self.registers[*source].starts_with(&format!("0~{scalar}~"))
                    || candidate.registers[delivered].as_ref() != expected
                    || *result.get_or_insert(delivered) != delivered
                {
                    return None;
                }
                returns += 1;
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
            || !continuation.transfers.empty_jump
            || continuation.tag != Some(operation)
            || !matches!(continuation.next, [Some(_), None])
        {
            return None;
        }
        let resume = continuation.next[0]?;
        let (input, output) = candidate.blocks[resume].transfers.first?;
        if resume == exit
            || blocks.reverse[resume].is_some()
            || input != result?
            || candidate.registers[output].as_ref() != expected
        {
            return None;
        }
        let mut setup = None;
        // External control flow may only enter the matched loop at its
        // header. A jump into the middle could bypass a check.
        for (index, block) in candidate.blocks.iter().enumerate() {
            if blocks.reverse[index].is_some() {
                continue;
            }
            for &target in block.next.iter().flatten() {
                if target == start
                    && (block.next != [Some(start), None]
                        || block.tag != Some(operation)
                        || setup.replace(index).is_some())
                {
                    return None;
                }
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
        if initial.scalars.is_empty()
            || blocks.reverse[candidate.entry].is_some()
            || candidate.entry == exit
        {
            return None;
        }
        self.initial_values(candidate, &registers, header, setup?, &initial.scalars)?;
        self.check_places(candidate, &registers, setup?, initial)?;
        let assignments = self.compare_moves(candidate, &blocks, &registers)?;
        Some((rows, exact, returns, assignments))
    }
}

pub(in crate::aegraph::byte_site_replay) struct Literal {
    pub(in crate::aegraph::byte_site_replay) call: u64,
    pub(in crate::aegraph::byte_site_replay) slot: usize,
    pub(in crate::aegraph::byte_site_replay) actual: u64,
    pub(in crate::aegraph::byte_site_replay) formal: u64,
    pub(in crate::aegraph::byte_site_replay) scalar: Arc<str>,
    pub(in crate::aegraph::byte_site_replay) value: u128,
    pub(in crate::aegraph::byte_site_replay) definition: u64,
    pub(in crate::aegraph::byte_site_replay) block: u64,
    pub(in crate::aegraph::byte_site_replay) node: usize,
}

struct LiteralCopy {
    call: u64,
    constant: Arc<str>,
    references: Arc<str>,
    source: Arc<str>,
    destination: Arc<str>,
}

fn declaration(text: &str, register: usize, instruction: u32) -> Option<Arc<str>> {
    let fields = text.strip_prefix(&format!("{register}~0~"))?;
    let (kind, tail) = fields.split_once(&format!(
        "~InstructionResult{{instruction:SelectedInstructionId({instruction}),source_value:ValueId("
    ))?;
    let (value, tail) = tail.split_once(")}~")?;
    let site = tail.strip_suffix("~None~")?;
    Some(Arc::from(format!("{kind}~{value}~{site}")))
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
            if row.kind.as_ref() != "CopyI64"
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
            && self.constant.as_ref() == format!("MaterializeI64{{value:Unsigned({value})}}")
            && self
                .references
                .split_terminator(',')
                .any(|id| id == definition.to_string())
            && self
                .references
                .split_terminator(',')
                .any(|id| id == format!("v{actual}"))
            && self.source.as_ref()
                == format!("{scalar}~{actual}~Some(Node{{block:BlockId({block}),node:{node}}})")
            && self.destination.as_ref()
                == format!("{scalar}~{formal}~Some(FunctionParameter({slot}))")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn branch(tag: Option<u64>, next: [Option<usize>; 2], reads: Vec<usize>) -> Block {
        Block {
            moves: Some(Moves::default()),
            transfers: Transfers::default(),
            tag,
            next,
            branch: Arc::from(""),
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
    #[test]
    fn exit_requires_the_last_computation_and_an_unclobbered_copy() {
        let check = |source: usize, returned: &str, edges: &str| {
            let stream = format!(
                "0~0~BooleanBits(BooleanWidth(8))~Result~None~None;1~0~BooleanBits(BooleanWidth(8))~Result~None~None;2~0~BooleanBits(BooleanWidth(8))~Result~None~None;!MaterializeI64{{value:Unsigned(1)}}~~0,~;CopyI64~{source},~1,~;~{returned}~~;!{edges}"
            );
            let input = Input::new(1, 0, "i0,i1,t2,", &stream);
            Transfers::read(&input.rows[..2], &input.rows[2], &input)
        };
        assert_eq!(check(0, "", "").delivered, Some(1));
        assert_eq!(check(0, "1,", "").returned, Some(1));
        assert_eq!(check(2, "", "").delivered, None);
        assert_eq!(check(0, "", "d1,").delivered, None);
        assert_eq!(check(0, "0,", "").returned, None);
        assert_eq!(check(2, "1,", "").returned, None);
    }

    fn body() -> Graph {
        Graph {
            pointers: vec![],
            formals: vec![false; 2],
            private: vec![false; 2],
            entry: 0,
            registers: vec![
                "first".into(),
                "0~BooleanBits(BooleanWidth(8))~second".into(),
            ],
            blocks: vec![branch(None, [Some(0), Some(1)], vec![0, 1]), {
                let mut exit = branch(None, [None, None], vec![1, 0]);
                exit.rows[0].writes = vec![1];
                exit.transfers.returned = Some(1);
                exit
            }],
        }
    }
    fn arguments() -> Setup {
        Setup {
            places: vec![],
            scalars: vec![Initial {
                formal: "input".into(),
                parameter: "first".into(),
                literal: "constant".into(),
                value: 7,
            }],
        }
    }
    fn reference() -> Graph {
        let mut graph = body();
        graph.entry = 2;
        graph.formals.extend([true, false]);
        graph.private.extend([false, true]);
        graph.registers.extend(["input".into(), "input".into()]);
        let mut entry = branch(None, [Some(0), None], vec![]);
        entry.rows.clear();
        entry.moves = Some(Moves {
            sequential: vec![(2, 3)],
            parallel: vec![(3, 0)],
        });
        graph.blocks.push(entry);
        graph
    }
    fn copy() -> Graph {
        let mut graph = body();
        graph.registers.swap(0, 1);
        for block in &mut graph.blocks {
            block.tag = Some(9);
            block.rows[0].reads.reverse();
        }
        graph.registers.extend([
            "0~BooleanBits(BooleanWidth(8))~result".into(),
            "0~BooleanBits(BooleanWidth(8))~result".into(),
        ]);
        graph.blocks[1].rows[0].writes = vec![0];
        graph.blocks[1].transfers.returned = None;
        graph.blocks[1].transfers.delivered = Some(2);
        graph.blocks[1].next = [Some(2), None];
        graph.blocks.push(Block {
            moves: Some(Moves::default()),
            transfers: Transfers {
                empty_jump: true,
                ..Transfers::default()
            },
            tag: Some(9),
            next: [Some(3), None],
            branch: Arc::from(""),
            rows: vec![],
        });
        graph.blocks.push(branch(None, [None, None], vec![1, 0]));
        graph.blocks[3].transfers.first = Some((2, 3));
        graph.entry = 4;
        graph.registers.push("constant".into());
        let mut setup = branch(Some(9), [Some(0), None], vec![]);
        setup.rows[0].kind = "MaterializeI64{value:Unsigned(7)}".into();
        setup.rows[0].writes = vec![4];
        setup.moves.as_mut().unwrap().sequential.push((4, 1));
        graph.blocks.push(setup);
        graph
    }

    #[test]
    fn loop_matches_only_with_ordered_edges_and_consistent_values() {
        let source = reference();
        assert_eq!(
            source.locate(
                &copy(),
                9,
                "0~BooleanBits(BooleanWidth(8))~result",
                &arguments()
            ),
            [(2, 0, 1, 0)]
        );
        let mutations: [fn(&mut Graph); 19] = [
            |graph| graph.entry = 0,
            |graph| graph.registers[4] = "different".into(),
            |graph| graph.blocks[4].rows[0].kind = "MaterializeI64{value:Unsigned(8)}".into(),
            |graph| graph.blocks[4].moves.as_mut().unwrap().sequential[0] = (3, 1),
            |graph| {
                graph.blocks[4]
                    .moves
                    .as_mut()
                    .unwrap()
                    .sequential
                    .push((4, 1))
            },
            |graph| graph.blocks[1].transfers.delivered = Some(3),
            |graph| graph.blocks[2].transfers.empty_jump = false,
            |graph| graph.blocks[3].transfers.first = Some((0, 3)),
            |graph| graph.registers[2] = "0~BooleanBits(BooleanWidth(8))~other".into(),
            |graph| graph.registers[3] = "0~BooleanBits(BooleanWidth(8))~other".into(),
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
            assert!(
                source
                    .locate(
                        &changed,
                        9,
                        "0~BooleanBits(BooleanWidth(8))~result",
                        &arguments()
                    )
                    .is_empty()
            );
        }
    }

    #[test]
    fn initial_copy_requires_the_original_formal_and_slot() {
        let mut source = reference();
        source.formals[2] = false;
        assert!(
            source
                .locate(
                    &copy(),
                    9,
                    "0~BooleanBits(BooleanWidth(8))~result",
                    &arguments()
                )
                .is_empty()
        );
        source.formals[2] = true;
        source.blocks[2].moves.as_mut().unwrap().parallel[0] = (3, 1);
        assert!(
            source
                .locate(
                    &copy(),
                    9,
                    "0~BooleanBits(BooleanWidth(8))~result",
                    &arguments()
                )
                .is_empty()
        );
    }
    #[test]
    fn empty_copy_cycle_fails_closed() {
        let mut changed = copy();
        changed.blocks[1].rows.clear();
        changed.blocks[1].next = [Some(1), None];
        assert!(
            reference()
                .locate(
                    &changed,
                    9,
                    "0~BooleanBits(BooleanWidth(8))~result",
                    &arguments()
                )
                .is_empty()
        );
    }
}
