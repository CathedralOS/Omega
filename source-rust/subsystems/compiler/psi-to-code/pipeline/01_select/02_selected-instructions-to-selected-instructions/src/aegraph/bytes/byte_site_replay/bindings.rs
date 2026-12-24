// Pre-pass register, instruction, and control-flow inventory for one function snapshot in
// `byte_site_replay`. When a `DAGPASS2` record arrives, we parse every virtual register
// declaration, every block body and terminator row, edge-transfer uses/defs, and the CFG
// (`flow::Flow`). As each `DAGBYTES*` region witness for that function is consumed, we
// verify its instruction IDs, operands, use counts, literal premises, and retained scratch
// placement against this inventory, and derive independent `correspondence::Premises`
// (unique literal chains, carrier bounds, entry ranges, exact carriers, and vector bank).
// Submodules extend the same inventory to inlined call arguments (`arguments`), loop
// expansions (`expansions`), Mach-O image checks (`image`), incoming edge proofs
// (`incoming`), shift catalogs (`shifts`), and stack pointer provenance (`stack`).
//
// Scope boundary: register and instruction numbers are local to one snapshot, and we
// retire a function's `Input` as soon as its last region arrives (`remaining == 0`). Narrow
// declared types never justify upper-bit bounds on their own; every bound we emit must
// follow from unique selected operations, CFG guards, or explicit entry-parameter ranges.
#[path = "bindings/arguments.rs"]
pub(super) mod arguments;
#[path = "bindings/expansions.rs"]
pub(super) mod expansions;
#[path = "bindings/flow.rs"]
mod flow;
#[path = "bindings/image.rs"]
pub(super) mod image;
#[path = "bindings/incoming.rs"]
pub(super) mod incoming;
#[path = "bindings/shifts.rs"]
mod shifts;
#[path = "bindings/stack.rs"]
mod stack;
use super::super::byte_replay::correspondence::ExactCarrier;
use super::Span;
pub(super) use stack::Pointer;
use std::{fmt::Write, sync::Arc};

// Register and instruction numbers are local to a snapshot, so we keep only
// stable evidence from the first non-copy definition.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct CallSource {
    pub(super) expected: u64, // `ValueId` declared on the call-site argument register.
    pub(super) actual: u64,   // `ValueId` declared on the root non-copy definition.
    pub(super) kind: Arc<str>, // Scalar type string from the argument register declaration.
    pub(super) definition: Definition, // Root producer provenance (literal, parameter, or result).
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Definition {
    Literal(u64), // Zero-input `MaterializeI64` constant bits.
    Parameter {
        value: u64,         // Source `ValueId` on the parameter declaration.
        identity: Arc<str>, // `kind~origin~site` tuple identifying the parameter.
        incoming: usize,    // Edge-write count (>0 for block parameters, 0 for entry parameters).
    },
    Result {
        value: u64,           // Source `ValueId` on the producing instruction's declaration.
        site: Arc<str>,       // `kind~site` tuple from the producer's declaration.
        opcode: Arc<str>,     // Preserved for loads/calls; empty for excluded arithmetic opcodes.
        arity: usize,         // Number of read operands on the producing instruction.
        operations: Vec<u64>, // Leading numeric Psi operation IDs attached to the producer.
    },
}

struct Register {
    integer: bool, // True if declared scalar type is a fixed integer (`shifts::integer`).
    class: u16,    // Register bank class (0 = scalar GPR, 2/5 = 128-bit vector).
    unsigned_word: bool, // True iff declared type is fixed unsigned 64-bit integer.
    unsigned_vector: bool, // True iff declared type is fixed unsigned 128-bit integer.
    parameter_block: Option<usize>, // Owning block index if declared as a block parameter.
    edge_writes: usize, // Number of incoming CFG edge definitions targeting this register.
    definitions: usize, // Total defs (instruction writes + parameter decl + edge writes).
    uses: usize,   // Total uses across all blocks, terminators, and CFG edges.
    literal: Option<u64>, // Constant bits if uniquely written by a `MaterializeI64`.
    copy: Option<usize>, // Source register if uniquely written by a single `CopyI64`.
    unsigned_width: Option<u8>, // Proved unsigned bit width if written by Zext/AndMask.
    producer: Option<usize>, // Flat index into `Input::rows` for a single-write producer.
    entry_range: Option<(i128, i128)>, // Optional inclusive `(min, max)` on an `EntryParameter`.
}

struct Site {
    id: u32,              // Unique `SelectedInstructionId` within this function snapshot.
    operations: Arc<str>, // Trailing-comma Psi operation/value/obligation references.
    reads: Vec<usize>,    // Read virtual register indices.
    writes: Vec<usize>,   // Written virtual register indices.
    kind: Arc<str>,       // Serialized opcode debug name (empty for plain terminators).
}

// None means the edge has effects beyond a checked scalar jump.
type EdgeCopies = Option<Vec<(usize, usize)>>;
pub(super) struct Input {
    edge_copies: Vec<EdgeCopies>, // Per-edge `(src, dst)` scalar copies verified by `flow`.
    pub(super) serial: usize,     // Snapshot sequence number from `DAGPASS2`.
    pub(super) psi_entries: Vec<(u32, Arc<str>)>, // Entry-parameter `(reg, decl)` pairs with ranges.
    remaining: usize, // Unconsumed region witnesses left before retiring this snapshot.
    blocks: Vec<usize>, // Block start offsets into `rows` (sentinel `rows.len()` at end).
    registers: Vec<Register>, // Dense virtual register table indexed by register ID.
    rows: Vec<Site>,  // Flattened instructions across all blocks in layout order.
    fresh: Vec<(usize, u32)>, // Previously allocated `(scratch_reg, scratch_inst_id)` pairs.
    flow: flow::Flow, // Parsed CFG, dominance, and branch-guard facts.
    kept_decrements: Vec<(usize, u64)>, // Tracked unsigned decrement sites for bound propagation.
    largest_input_id: u32, // Maximum `Site::id` in the incoming snapshot; scratch IDs must exceed it.
}

// Each surviving output keeps its references. The first emitted instruction
// also carries references from removed inputs, deduplicated by the selector.
fn check_placement(
    region: &[Site],
    retained: &str,
    registers: usize,
    largest_input_id: u32,
    scratch: &mut Vec<(usize, u32)>,
) {
    let mut first = None;
    let mut writes = Vec::new();
    for record in retained.split_terminator(';') {
        let fields = record.split('~').collect::<Vec<_>>();
        assert_eq!(fields.len(), 9);
        let id = fields[0].parse::<u32>().expect("instruction identity");
        assert_eq!(fields[0], id.to_string());
        let destination = fields[2]
            .split_terminator(',')
            .next_back()
            .unwrap()
            .split('.')
            .next()
            .unwrap()
            .parse::<usize>()
            .unwrap();
        assert!(!writes.contains(&destination), "repeated output");
        writes.push(destination);
        let own = if destination < registers {
            let site = region
                .iter()
                .find(|row| row.writes == [destination])
                .expect("unrelated register overwritten");
            assert_eq!(id, site.id, "wrong output identity");
            site.operations.as_ref()
        } else {
            assert!(
                id > largest_input_id,
                "scratch overwrites input instruction"
            );
            for &(other, instruction) in scratch.iter() {
                assert_ne!(other, destination, "reused scratch definition");
                assert_ne!(instruction, id, "reused scratch instruction");
            }
            scratch.push((destination, id));
            ""
        };
        if first.is_none() {
            first = Some((own, fields[8]));
        } else {
            assert_eq!(fields[8], own, "changed output references");
        }
    }
    if let Some((own, observed)) = first {
        let mut expected = own.split_terminator(',').collect::<Vec<_>>();
        for site in region {
            if writes
                .iter()
                .any(|destination| site.writes == [*destination])
            {
                continue;
            }
            for item in site.operations.split_terminator(',') {
                if !expected.contains(&item) {
                    expected.push(item);
                }
            }
        }
        let mut actual = observed.split_terminator(',').collect::<Vec<_>>();
        actual.sort_unstable();
        expected.sort_unstable();
        assert_eq!(actual, expected, "changed provenance in retained rows");
    }
}

fn numbers(text: &str) -> Vec<usize> {
    text.split_terminator(',')
        .map(|field| field.parse().expect("register"))
        .collect()
}

fn bits(text: &str) -> Option<u64> {
    let body = text
        .strip_prefix("MaterializeI64{value:")?
        .strip_suffix(")}")?;
    if let Some(value) = body.strip_prefix("Unsigned(") {
        value.parse().ok()
    } else {
        body.strip_prefix("Signed(")?
            .parse::<i64>()
            .ok()
            .map(|value| value as u64)
    }
}

// A producer opcode constrains the whole register. A narrow source type
// by itself would leave the unused carrier bits unspecified.
fn unsigned_width(kind: &str) -> Option<u8> {
    match kind {
        "ZeroExtendU8" => Some(8),
        "ZeroExtendU16" => Some(16),
        "ZeroExtendU32" => Some(32),
        _ => kind
            .strip_prefix("BitwiseAndI64Mask{width:")?
            .strip_suffix('}')?
            .parse::<u8>()
            .ok()
            .filter(|width| (1..64).contains(width)),
    }
}

impl Input {
    // The admitted foreign wrapper returns the scalar directly. Follow the
    // selected register path independently of the source-value annotations.
    pub(super) fn foreign_result(
        &self,
        declarations: &[&str],
        call: usize,
    ) -> Option<(u64, String)> {
        if self.rows[call].writes.is_empty() {
            return None;
        }
        assert_eq!(
            self.blocks,
            [0, self.rows.len()],
            "foreign return requires one block"
        );
        let (terminator, writers) = self.rows[call..].split_last().unwrap();
        assert!(terminator.kind.is_empty() && terminator.writes.is_empty());
        let [mut register] = terminator.reads[..] else {
            panic!("expected scalar return")
        };
        let mut result = None;
        for (position, writer) in writers.iter().enumerate().rev() {
            assert_eq!(writer.writes, [register], "redirected foreign return");
            let target = &self.registers[register];
            assert_eq!(target.definitions, 1, "ambiguous foreign result");
            assert_eq!(target.producer, Some(call + position));
            assert_eq!(target.class, 0);
            let mut fields = declarations[register].split('~').skip(2);
            let kind = fields.next().unwrap();
            let value = fields.next().unwrap().strip_prefix(&format!("InstructionResult{{instruction:SelectedInstructionId({}),source_value:ValueId(",writer.id))
                .expect("wrong foreign result writer").strip_suffix(")}").unwrap().parse::<u64>().unwrap();
            let expected = result.get_or_insert_with(|| (value, kind.to_owned()));
            assert_eq!(expected.0, value, "changed foreign result");
            assert_eq!(expected.1, kind, "changed foreign result type");
            if position != 0 {
                assert_eq!(
                    writer.kind.as_ref(),
                    "CopyI64",
                    "unverified foreign result operation"
                );
                let [source] = writer.reads[..] else {
                    panic!("expected unary return copy")
                };
                register = source;
            }
        }
        result
    }

    pub(super) fn new(serial: usize, remaining: usize, roster: &str, stream: &str) -> Self {
        let mut parts = stream.split('!');
        let mut registers = Vec::new();
        let declarations = parts.next().unwrap();
        for entry in declarations.split_terminator(';') {
            let fields = entry.split('~').collect::<Vec<_>>();
            assert!(matches!(fields.len(), 6 | 7));
            assert_eq!(
                fields[0].parse::<usize>().unwrap(),
                registers.len(),
                "register order"
            );
            assert!(fields[2..6].iter().all(|field| !field.is_empty()));
            registers.push(Register {
                integer: shifts::integer(fields[2]),
                class: fields[1].parse().unwrap(),
                unsigned_word: fields[2]
                    == "Integer(IntegerType{kind:Fixed(Bits(64)),sign:Unsigned})",
                unsigned_vector: fields[2]
                    == "Integer(IntegerType{kind:Fixed(Bits(128)),sign:Unsigned})",
                definitions: usize::from(
                    fields[5] != "None"
                        || ["EntryParameter{", "StructuralParameter{", "BlockParameter{"]
                            .iter()
                            .any(|prefix| fields[3].starts_with(prefix)),
                ),
                parameter_block: None,
                edge_writes: 0,
                uses: 0,
                literal: None,
                copy: None,
                unsigned_width: None,
                producer: None,
                entry_range: fields
                    .get(6)
                    .filter(|value| !value.is_empty())
                    .map(|interval| {
                        let mut values = interval.split(':');
                        let value = values.next().unwrap().parse::<u32>().unwrap();
                        assert!(fields[3].starts_with(&format!(
                            "EntryParameter{{source_value:ValueId({value}),"
                        )));
                        let min = values.next().unwrap().parse::<i128>().unwrap();
                        let max = values.next().unwrap().parse::<i128>().unwrap();
                        assert!(
                            values.next().is_none() && min <= max,
                            "invalid parameter range"
                        );
                        (min, max)
                    }),
            });
        }
        let mut rows = Vec::new();
        let mut blocks = vec![0];
        let mut operands = parts.next().unwrap().split_terminator(';');
        for site in roster.split_terminator(',') {
            let mut references = site[1..].split('.');
            let id = references.next().unwrap().parse().unwrap();
            let mut operations = String::new();
            for reference in references {
                write!(operations, "{reference},").unwrap();
            }
            let mut fields = operands.next().expect("absent instruction").split('~');
            let kind = fields.next().unwrap();
            let reads = numbers(fields.next().unwrap());
            let writes = numbers(fields.next().unwrap());
            operations.push_str(fields.next().unwrap());
            assert!(fields.next().is_none());
            for &source in &reads {
                registers[source].uses += 1;
            }
            for &destination in &writes {
                registers[destination].definitions += 1;
                if writes.len() == 1 {
                    registers[destination].producer = Some(rows.len());
                    registers[destination].literal = bits(kind);
                    if reads.len() == 1 {
                        registers[destination].unsigned_width = unsigned_width(kind);
                    }
                    if kind == "CopyI64"
                        && let [source] = reads.as_slice()
                    {
                        registers[destination].copy = Some(*source);
                    }
                }
            }
            rows.push(Site {
                id,
                operations: Arc::from(operations),
                reads,
                writes,
                kind: kind.into(),
            });
            if site.starts_with('t') {
                blocks.push(rows.len());
            }
        }
        assert!(operands.next().is_none());
        let flat = parts.next().unwrap();
        for edge in flat.split_terminator(',') {
            let register = &mut registers[edge[1..].parse::<usize>().unwrap()];
            match edge.as_bytes()[0] {
                b'u' => register.uses += 1,
                b'd' => {
                    register.edge_writes += 1;
                    register.definitions += 1;
                }
                _ => panic!("invalid edge role"),
            }
        }
        let flow = parts
            .next()
            .map(|payload| flow::Flow::parse(payload, &blocks, &rows, &registers))
            .unwrap_or_default();
        let edge_copies = parts
            .next()
            .map(|edges| {
                flow.check_edges(edges, flat, declarations, &mut registers, &blocks, &rows)
            })
            .unwrap_or_default();
        assert!(parts.next().is_none());
        let mut identities = rows.iter().map(|site| site.id).collect::<Vec<_>>();
        identities.sort_unstable();
        assert!(
            identities.windows(2).all(|pair| pair[0] != pair[1]),
            "duplicate instruction identity"
        );
        Self {
            edge_copies,
            serial,
            psi_entries: Vec::new(),
            remaining,
            blocks,
            registers,
            largest_input_id: identities.last().copied().unwrap_or(0),
            rows,
            fresh: Vec::new(),
            flow,
            kept_decrements: Vec::new(),
        }
    }

    pub(super) fn record_entries(&mut self, stream: &str) {
        for (index, (register, declaration)) in self
            .registers
            .iter()
            .zip(stream.split('!').next().unwrap().split_terminator(';'))
            .enumerate()
        {
            if register.entry_range.is_some() && register.definitions == 1 && register.class == 0 {
                self.psi_entries
                    .push((index as u32, Arc::from(declaration)));
            }
        }
    }

    // A matching ValueId and type are insufficient if a different
    // instruction actually writes the argument. Require a unique write
    // before this call in the same block. The census includes edge writes.
    pub(super) fn check_scalar_inputs(&self, scalars: &[super::visits::ScalarInput]) {
        for input in scalars {
            let register = &self.registers[input.register];
            assert_eq!(register.definitions, 1, "ambiguous scalar call input");
            let producer = register.producer.expect("missing scalar call producer");
            assert_eq!(
                self.rows[producer].id, input.producer,
                "wrong scalar call producer"
            );
            let block = self.blocks.partition_point(|&start| start <= input.call) - 1;
            assert!(
                (self.blocks[block]..input.call).contains(&producer),
                "scalar call producer outside earlier block instructions"
            );
        }
    }

    // Walk the actual reads, including intermediate copies with their
    // own labels. A unique write in another block must dominate the use.
    fn call_root(&self, input: &super::visits::ScalarInput) -> Option<(usize, bool)> {
        let mut before = input.call;
        let block_of = |position| self.blocks.partition_point(|&start| start <= position) - 1;
        let mut block = block_of(before);
        let mut crossed = false;
        let mut current = input.register;
        for _ in 0..self.registers.len() {
            let register = &self.registers[current];
            if register.class != 0 {
                return None;
            }
            let Some(writer) = register.producer else {
                // A block parameter has one declaration plus one edge
                // write for each transfer. Never allow an instruction
                // writer to compete with an incoming transfer.
                return (register.definitions == register.edge_writes + 1)
                    .then_some((current, crossed));
            };
            if register.definitions != 1 {
                return None;
            }
            let row = &self.rows[writer];
            let defining = block_of(writer);
            if defining == block {
                if writer >= before {
                    return None;
                }
            } else {
                // Only body instructions run before every outgoing edge.
                if writer + 1 == self.blocks[defining + 1] || !self.flow.dominates(defining, block)
                {
                    return None;
                }
                block = defining;
                crossed = true;
            }
            if row.kind.as_ref() != "CopyI64" {
                return Some((current, crossed));
            }
            let [source] = row.reads.as_slice() else {
                return None;
            };
            current = *source;
            before = writer;
        }
        None
    }

    pub(super) fn call_literal(&self, input: &super::visits::ScalarInput) -> Option<(u64, bool)> {
        let (root, crossed) = self.call_root(input)?;
        let register = &self.registers[root];
        self.rows[register.producer?]
            .reads
            .is_empty()
            .then_some((register.literal?, crossed))
    }

    pub(super) fn call_source(
        &self,
        input: &super::visits::ScalarInput,
        declarations: &[&str],
    ) -> (CallSource, bool) {
        let (root, crossed) = self.call_root(input).expect("unproved scalar copy chain");
        let mut fields = declarations[input.register].split('~').skip(2);
        let kind = Arc::from(fields.next().unwrap());
        let expected = fields
            .next()
            .unwrap()
            .split_once(",source_value:ValueId(")
            .unwrap()
            .1
            .strip_suffix(")}")
            .unwrap()
            .parse()
            .unwrap();
        let (actual, definition) = self.definition(root, declarations);
        (
            CallSource {
                expected,
                actual,
                kind,
                definition,
            },
            crossed,
        )
    }

    fn definition(&self, root: usize, declarations: &[&str]) -> (u64, Definition) {
        let mut fields = declarations[root].split('~').skip(2);
        let kind = fields.next().unwrap();
        let origin = fields.next().unwrap();
        let site = fields.next().unwrap();
        let register = &self.registers[root];
        let Some(position) = register.producer else {
            assert!(
                origin.starts_with("EntryParameter{") || origin.starts_with("BlockParameter{"),
                "unknown scalar parameter"
            );
            assert_eq!(
                origin.starts_with("BlockParameter{"),
                register.edge_writes > 0,
                "invalid parameter transfers"
            );
            let (_, value) = origin.split_once("source_value:ValueId(").unwrap();
            let value = value.split_once(')').unwrap().0.parse().unwrap();
            return (
                value,
                Definition::Parameter {
                    value,
                    incoming: register.edge_writes,
                    identity: Arc::from(format!("{kind}~{origin}~{site}")),
                },
            );
        };
        let writer = &self.rows[position];
        let result = origin
            .strip_prefix("InstructionResult{instruction:SelectedInstructionId(")
            .expect("unproved scalar source");
        let (instruction, value) = result.split_once("),source_value:ValueId(").unwrap();
        assert_eq!(
            instruction.parse::<u32>().unwrap(),
            writer.id,
            "wrong scalar source writer"
        );
        let value = value.strip_suffix(")}").unwrap().parse().unwrap();
        if let Some(word) = register.literal {
            assert!(writer.reads.is_empty(), "literal has inputs");
            return (value, Definition::Literal(word));
        }
        // Excluded arithmetic opcodes can be absent in the final census.
        // Preserve the Psi operation and arity. Loads and calls always
        // carry their full opcode in call captures.
        let opcode = if writer.kind.contains("Call") || writer.kind.starts_with("Load") {
            writer.kind.clone()
        } else {
            Arc::from("")
        };
        let operations = writer
            .operations
            .split_terminator(',')
            .take_while(|item| item.bytes().all(|byte| byte.is_ascii_digit()))
            .map(|item| item.parse().unwrap())
            .collect();
        (
            value,
            Definition::Result {
                value,
                site: Arc::from(format!("{kind}~{site}")),
                opcode,
                arity: writer.reads.len(),
                operations,
            },
        )
    }

    // Prove zero through a single chain, never by following both sides of
    // a computation. Each step must be earlier, uniquely defined and in
    // the same bank. The AND remains the producer of its own result.
    fn copied_zero(
        &self,
        mut register: usize,
        class: u16,
        mut before: usize,
        depth: usize,
    ) -> bool {
        for _ in 0..depth {
            let operand = &self.registers[register];
            let Some(position) = operand.producer else {
                return false;
            };
            if operand.definitions != 1 || operand.class != class || position >= before {
                return false;
            }
            if operand.literal == Some(0) {
                return self.rows[position].reads.is_empty();
            }
            let Some(parent) = operand.copy else {
                return false;
            };
            register = parent;
            before = position;
        }
        false
    }

    // A chain of explicit extensions can narrow an earlier bound, but
    // cannot raise it. Arithmetic shifts of a sign-extended word have a
    // smaller signed range. Stop at joins, missing definitions and cycles.
    fn carrier_bounds(
        &self,
        source: usize,
        depth: usize,
        parameters: bool,
    ) -> Option<(i128, i128)> {
        let register = self.registers.get(source)?;
        if depth == 0 || register.definitions != 1 {
            return None;
        }
        if let Some(bits) = register.literal {
            return Some((i128::from(bits), i128::from(bits)));
        }
        if parameters && let Some(bounds) = register.entry_range {
            return Some(bounds);
        }
        let producer = register.producer?;
        let site = self.rows.get(producer)?;
        if site.kind.as_ref() == "BitwiseAndI64" {
            // AND can only clear bits. Either operand alone supplies
            // an unsigned upper bound. Only inspect an immediate
            // extension or a single copy chain ending in zero.
            let &[left, right] = site.reads.as_slice() else {
                return None;
            };
            if [left, right]
                .iter()
                .any(|&input| self.registers[input].class != register.class)
            {
                return None;
            }
            return [left, right]
                .into_iter()
                .filter_map(|input| {
                    let operand = &self.registers[input];
                    if operand.definitions != 1 || operand.producer? >= producer {
                        return None;
                    }
                    if self.copied_zero(input, register.class, producer, depth) {
                        return Some((0, 0));
                    }
                    operand
                        .unsigned_width
                        .map(|width| (0, (1i128 << width) - 1))
                })
                .min();
        }
        let &[parent] = site.reads.as_slice() else {
            return None;
        };
        if self.registers[parent].class != register.class || parent == source {
            return None;
        }
        // Block serialization need not be dominance order. An explicit
        // mask constrains its result for every input word, even if the
        // input definition appears later. Never follow a back edge for
        // a stronger bound or let a shift cycle prove its own zero.
        let earlier = self.registers[parent]
            .producer
            .is_none_or(|index| index < producer);
        let prior = || {
            if earlier {
                self.carrier_bounds(parent, depth - 1, parameters)
            } else {
                None
            }
        };
        if let Some(width) = register.unsigned_width {
            let maximum = (1i128 << width) - 1;
            return Some(match prior() {
                // A singleton supplies all the input bits, including those
                // discarded here. Truncating an interval's endpoints would
                // be unsound across a wrap. Keep the extension as producer.
                Some((low, high)) if low == high => (low & maximum, low & maximum),
                Some((low, high)) if low >= 0 && high <= maximum => (low, high),
                _ => (0, maximum),
            });
        }
        if !earlier {
            return None;
        }
        let count = |prefix: &str| {
            site.kind
                .strip_prefix(prefix)?
                .strip_suffix('}')?
                .parse::<u8>()
                .ok()
                .filter(|amount| (1..64).contains(amount))
        };
        if let Some(amount) = count("ShiftRightU64Immediate{shift:") {
            let (low, high) = prior()
                .filter(|&(low, high)| low >= 0 && high <= i128::from(u64::MAX))
                .unwrap_or((0, i128::from(u64::MAX)));
            return Some((low >> amount, high >> amount));
        }
        if let Some(amount) = count("ShiftRightI64Immediate{shift:") {
            let (low, high) = prior()
                .filter(|&(low, high)| low >= i128::from(i64::MIN) && high <= i128::from(i64::MAX))
                .unwrap_or((i128::from(i64::MIN), i128::from(i64::MAX)));
            return Some((low >> amount, high >> amount));
        }
        match site.kind.as_ref() {
            "CopyI64" => prior(),
            "SignExtendI8" => Some((i128::from(i8::MIN), i128::from(i8::MAX))),
            "SignExtendI16" => Some((i128::from(i16::MIN), i128::from(i16::MAX))),
            "SignExtendI32" => Some((i128::from(i32::MIN), i128::from(i32::MAX))),
            _ => None,
        }
    }

    fn exact_carrier(&self, site: &Site, block: usize, flags: Option<&str>) -> ExactCarrier {
        if site.writes.len() != 1
            || !site.reads.iter().chain(&site.writes).all(|&index| {
                let register = &self.registers[index];
                register.integer && register.class == 0
            })
            || self.registers[site.writes[0]].definitions != 1
        {
            return ExactCarrier::Unknown;
        }
        if self.registers[site.writes[0]].unsigned_word
            && let Some(bounds) = self.sum_bounds(site, flags)
        {
            return bounds;
        }
        if let [source] = site.reads.as_slice()
            && site
                .kind
                .starts_with("ExactSubtractI64Immediate{immediate:Unsigned(")
            && self.registers[*source].unsigned_word
            && self.registers[site.writes[0]].unsigned_word
            && let Some(definition) = flow::Definition::of(&self.registers[*source])
            && let Some(floor) =
                self.flow
                    .unsigned_floor(block, *source, flags, definition, &self.blocks)
        {
            return ExactCarrier::UnsignedWord { floor };
        }
        if site
            .reads
            .iter()
            .all(|&index| self.registers[index].definitions == 1)
        {
            ExactCarrier::Fixed
        } else {
            ExactCarrier::Unknown
        }
    }

    pub(super) fn consume(
        &mut self,
        span: &Span,
        witness: &str,
        premises: &mut super::super::byte_replay::correspondence::Premises,
    ) -> bool {
        let fields = witness.split('!').collect::<Vec<_>>();
        let [_, _, constants, incoming, _, retained] = fields.as_slice() else {
            panic!("bad witness")
        };
        let start = self.blocks[span.block] + span.start;
        let region = &self.rows[start..start + span.width];
        if let Some(site) = region.iter().find(|site| site.kind.starts_with("Packed"))
            && let [destination] = site.writes.as_slice()
        {
            let class = self.registers[*destination].class;
            if region
                .iter()
                .filter(|row| row.kind.starts_with("Packed"))
                .all(|row| {
                    row.writes.len() == 1
                        && row.reads.iter().chain(&row.writes).all(|&index| {
                            self.registers[index].class == class
                                && self.registers[index].unsigned_vector
                        })
                })
            {
                premises.vector_class = Some(class);
            }
        }
        let mut expected = String::new();
        let mut observed = incoming.split_terminator(';');
        for site in region {
            let row = observed
                .next()
                .expect("missing row")
                .split('~')
                .collect::<Vec<_>>();
            assert_eq!(row.len(), 9);
            assert_eq!(row[0].parse::<u32>().unwrap(), site.id, "wrong instruction");
            assert_eq!(row[8], site.operations.as_ref(), "wrong operation");
            assert_eq!(row[1], site.kind.as_ref(), "wrong incoming instruction");
            if site.kind.starts_with("Exact") {
                premises.exact_inputs += 1;
                premises
                    .exact_carriers
                    .push(self.exact_carrier(site, span.block, premises.flags));
            }
            let mut operands = String::new();
            for &source in &site.reads {
                let register = &self.registers[source];
                // Follow only unique definitions. A declared narrow entry
                // type alone cannot prove the carrier's upper bits.
                let mut upstream = register;
                let mut producer = source;
                for _ in 0..64 {
                    if upstream.definitions != 1 {
                        break;
                    }
                    if let Some(bits) = upstream.literal {
                        premises.literals.push((source as u32, bits, producer));
                        break;
                    }
                    let Some(parent) = upstream.copy else {
                        let bounds = self.carrier_bounds(producer, 64, false).or_else(|| {
                            if register.class != 0 || register.definitions != 1 {
                                return None;
                            }
                            self.flow.bounds(
                                span.block,
                                source,
                                premises.flags,
                                register.producer,
                                &self.blocks,
                            )
                        });
                        if let Some((low, high)) = bounds {
                            // An inferred singleton is a word value only
                            // when it follows from the selected operations
                            // alone. Its producer is the last operation,
                            // even when a different producer has equal bits.
                            if low == high {
                                premises
                                    .literals
                                    .push((source as u32, low as u64, producer));
                            } else {
                                premises.carriers.push((source as u32, low, high));
                            }
                        }
                        if let Some((low, high)) = self.carrier_bounds(producer, 64, true)
                            && Some((low, high)) != bounds
                        {
                            premises.entries.push((source as u32, low, high));
                        }
                        break;
                    };
                    if self.registers[parent].class != register.class {
                        break;
                    }
                    producer = parent;
                    upstream = &self.registers[parent];
                }
                write!(operands, "{source}.{}.Use,", register.class).unwrap();
                if register.definitions == 1
                    && let Some(bits) = register.literal
                {
                    write!(expected, "{source}={bits},").unwrap();
                }
            }
            let &[destination] = site.writes.as_slice() else {
                panic!("non-scalar definition")
            };
            let register = &self.registers[destination];
            assert_eq!(register.definitions, 1);
            write!(operands, "{destination}.{}.Def,", register.class).unwrap();
            assert_eq!(row[2], operands, "operand substitution");
            assert_eq!(
                row[3].parse::<usize>().unwrap(),
                register.uses,
                "wrong demand"
            );
        }
        assert!(observed.next().is_none());
        assert_eq!(*constants, expected, "wrong literal premises");
        if *retained != "=" {
            check_placement(
                region,
                retained,
                self.registers.len(),
                self.largest_input_id,
                &mut self.fresh,
            );
        }
        self.remaining -= 1;
        self.remaining == 0
    }
}

#[cfg(test)]
mod placement_tests {
    use super::{Site, check_placement};

    #[test]
    #[should_panic(expected = "duplicate instruction identity")]
    fn an_excluded_site_cannot_own_another_instruction() {
        super::Input::new(1, 1, "b4,p4,t5,", "!~~~;~~~;~~~;!");
    }

    #[test]
    fn output_references_remain_attached_to_their_instruction() {
        let region = [1, 2, 3].map(|number| Site {
            id: number,
            operations: super::Arc::from(format!("v{number},")),
            writes: vec![number as usize],
            reads: Vec::new(),
            kind: super::Arc::from(""),
        });
        let valid = concat!(
            "6~PackedCopy128Reg~0.2.Use,4.2.Def,~0~4~[]~[]~[]~;",
            "1~PackedCopy128Reg~4.2.Use,1.2.Def,~0~4~[]~[]~[]~v1,;",
            "2~PackedCopy128Reg~1.2.Use,2.2.Def,~0~4~[]~[]~[]~v2,;",
            "3~PackedCopy128Reg~2.2.Use,3.2.Def,~0~4~[]~[]~[]~v3,;"
        );
        let check = |text: &str| check_placement(&region, text, 4, 5, &mut Vec::new());
        check(valid);
        let dropped = valid.split_once("3~Packed").unwrap().0;
        check(&dropped.replacen("~;", "~v3,;", 1));
        assert!(std::panic::catch_unwind(|| check(dropped)).is_err());
        for changed in [
            valid.replace("6~Packed", "5~Packed"),
            valid.replace("2~Packed", "9~Packed"),
            valid
                .replace("~v2,;", "~v3,;")
                .replace("3.2.Def,~0~4~[]~[]~[]~v3,;", "3.2.Def,~0~4~[]~[]~[]~v2,;"),
            valid.replace("~v2,;", "~;").replace("~v3,;", "~;"),
            valid.replace("v1,;", "v1,v2,;"),
            valid.replace("v1,;", "v1,v2,v2,v3,;"),
            valid.replace("~;1~Packed", "~v1,;1~Packed"),
        ] {
            assert!(std::panic::catch_unwind(|| check(&changed)).is_err());
        }
        let mut scratch = Vec::new();
        check_placement(&region, valid, 4, 5, &mut scratch);
        let second = valid.replace("4.2.", "5.2.");
        assert!(
            std::panic::catch_unwind(move || {
                check_placement(&region, &second, 4, 5, &mut scratch);
            })
            .is_err()
        );
    }
}

#[test]
fn byte_foreign_return_follows_the_call_and_every_copy() {
    let stream = "0~0~i64~InstructionResult{instruction:SelectedInstructionId(1),source_value:ValueId(8)}~None~None~;1~0~i64~InstructionResult{instruction:SelectedInstructionId(2),source_value:ValueId(8)}~None~None~;!NormalizedForeignCall{boundary:BoundaryMachineId(2),ordinal:0}~~0,~v8,;CopyI64~0,~1,~v8,;~1,~~v8,;!";
    let check = |row: &str| {
        let declarations = row
            .split('!')
            .next()
            .unwrap()
            .split_terminator(';')
            .collect::<Vec<_>>();
        let input = Input::new(0, 0, "i1.1,i2,t3,", row);
        assert_eq!(
            input.foreign_result(&declarations, 0),
            Some((8, "i64".to_owned()))
        );
    };
    check(stream);
    for changed in [
        stream.replace(";~1,~~", ";~0,~~"),
        stream.replace("CopyI64~0,", "CopyI64~1,"),
        stream.replace("CopyI64", "NegI64"),
        stream.replacen("ValueId(8)", "ValueId(7)", 1),
        stream.replace("InstructionId(1)", "InstructionId(2)"),
        stream.replacen("i64", "i32", 1),
        stream.replace("ValueId(8)", "ValueId(7)"),
    ] {
        assert!(std::panic::catch_unwind(|| check(&changed)).is_err());
    }
}
