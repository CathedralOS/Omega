//! Check witnesses against the pre-pass register inventory and all uses,
//! including other blocks, terminators and successor arguments. Retire each
//! function's inventory when its last region arrives.
use super::Span;
use std::fmt::Write;

struct Register {
    class: u16,
    unsigned_vector: bool,
    definitions: usize,
    uses: usize,
    literal: Option<u64>,
    copy: Option<usize>,
    unsigned_width: Option<u8>,
    producer: Option<usize>,
    entry_range: Option<(i128, i128)>,
}

struct Site {
    id: u32,
    operations: String,
    reads: Vec<usize>,
    writes: Vec<usize>,
    kind: String,
}

pub(super) struct Input {
    pub(super) serial: usize,
    remaining: usize,
    blocks: Vec<usize>,
    registers: Vec<Register>,
    rows: Vec<Site>,
    fresh: Vec<usize>,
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
    pub(super) fn new(serial: usize, remaining: usize, roster: &str, stream: &str) -> Self {
        let mut parts = stream.split('!');
        let mut registers = Vec::new();
        for entry in parts.next().unwrap().split_terminator(';') {
            let fields = entry.split('~').collect::<Vec<_>>();
            assert!(matches!(fields.len(), 6 | 7));
            assert_eq!(
                fields[0].parse::<usize>().unwrap(),
                registers.len(),
                "register order"
            );
            assert!(fields[2..6].iter().all(|field| !field.is_empty()));
            registers.push(Register {
                class: fields[1].parse().unwrap(),
                unsigned_vector: fields[2]
                    == "Integer(IntegerType{kind:Fixed(Bits(128)),sign:Unsigned})",
                definitions: usize::from(
                    fields[5] != "None"
                        || ["EntryParameter{", "StructuralParameter{", "BlockParameter{"]
                            .iter()
                            .any(|prefix| fields[3].starts_with(prefix)),
                ),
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
                operations,
                reads,
                writes,
                kind: kind.into(),
            });
            if site.starts_with('t') {
                blocks.push(rows.len());
            }
        }
        assert!(operands.next().is_none());
        for edge in parts.next().unwrap().split_terminator(',') {
            let register = &mut registers[edge[1..].parse::<usize>().unwrap()];
            match edge.as_bytes()[0] {
                b'u' => register.uses += 1,
                b'd' => register.definitions += 1,
                _ => panic!("invalid edge role"),
            }
        }
        assert!(parts.next().is_none());
        Self {
            serial,
            remaining,
            blocks,
            registers,
            rows,
            fresh: Vec::new(),
        }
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
        if site.kind == "BitwiseAndI64" {
            // AND can only clear bits. Either operand alone supplies
            // an unsigned upper bound. Inspect immediate definitions
            // only, so shared subgraphs cannot multiply the replay work.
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
                    if operand.literal == Some(0) {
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
        match site.kind.as_str() {
            "CopyI64" => prior(),
            "SignExtendI8" => Some((i128::from(i8::MIN), i128::from(i8::MAX))),
            "SignExtendI16" => Some((i128::from(i16::MIN), i128::from(i16::MAX))),
            "SignExtendI32" => Some((i128::from(i32::MIN), i128::from(i32::MAX))),
            _ => None,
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
            assert_eq!(row[8], site.operations, "wrong operation");
            assert_eq!(row[1], site.kind, "wrong incoming instruction");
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
                        let bounds = self.carrier_bounds(producer, 64, false);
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
            // A fold can consolidate many references on its first row.
            // Empty rewrites have no carrier and are counted separately.
            let mut references = Vec::new();
            for record in retained.split_terminator(';') {
                references.extend(record.split('~').nth(8).unwrap().split_terminator(','));
                let operands = record.split('~').nth(2).unwrap();
                let destination = operands
                    .split_terminator(',')
                    .next_back()
                    .unwrap()
                    .split('.')
                    .next()
                    .unwrap()
                    .parse::<usize>()
                    .unwrap();
                if destination < self.registers.len() {
                    assert!(
                        region.iter().any(|row| row.writes == [destination]),
                        "unrelated register overwritten"
                    );
                } else {
                    assert!(
                        !self.fresh.contains(&destination),
                        "reused scratch definition"
                    );
                    self.fresh.push(destination);
                }
            }
            if !retained.is_empty() {
                let mut originals = region
                    .iter()
                    .flat_map(|site| site.operations.split_terminator(','))
                    .collect::<Vec<_>>();
                for identities in [&mut references, &mut originals] {
                    identities.sort_unstable();
                    identities.dedup();
                }
                assert_eq!(references, originals, "changed provenance in retained rows");
            }
        }
        self.remaining -= 1;
        self.remaining == 0
    }
}
