// Support for `bindings`: parses the `flow2` control-flow graph and proves
// dominance and comparison-witnessed register bounds along forced edges only.
#[path = "flow/edges.rs"]
mod edges;
#[path = "flow/sums.rs"]
mod sums;
use super::{Register, Site, numbers};

pub(super) enum Definition {
    Instruction(usize), // Row index of a unique in-body writer
    Parameter(usize),   // Block index of a verified block parameter
}
impl Definition {
    pub(super) fn of(register: &Register) -> Option<Self> {
        if register.definitions == 1 {
            register.producer.map(Self::Instruction)
        } else {
            register.parameter_block.map(Self::Parameter)
        }
    }
}

#[derive(Clone, Copy)]
struct Test {
    source: usize,    // Register compared against `limit`
    limit: i128,      // Mathematical threshold (widened so `u64::MAX + 1` never wraps)
    flags: u32,       // Architecture flag unit (`160` on x86-64, `97` on AArch64)
    taken_less: bool, // True when successor 0 is the `< limit` edge
    unsigned: bool,
}

#[derive(Default)]
pub(super) struct Flow {
    entry: usize,
    // Unique incoming `(parent_block, successor_ordinal)`; `None` at entry or any join.
    predecessors: Vec<Option<(usize, usize)>>,
    successors: Vec<[Option<usize>; 2]>,
    tests: Vec<Option<Test>>, // Witnessed comparison+branch pair ending each block
}

fn comparison(
    compare: &Site,
    branch: &Site,
    effects: &[&str],
    body: &[Site],
    registers: &[Register],
) -> Option<Test> {
    if !compare.writes.is_empty() || !branch.reads.is_empty() || !branch.writes.is_empty() {
        return None;
    }
    let ["[]", defined, "[]", used, counter, "[]"] = effects else {
        return None;
    };
    // A conditional jump also consumes and updates RIP (162) or PC (100).
    // @Volatile: unit IDs must match the x86-64 (160/162) and AArch64 (97/100) register tables.
    let flags = match (*defined, *used, *counter) {
        (
            "[RegisterUnitId(160)]",
            "[RegisterUnitId(160),RegisterUnitId(162)]",
            "[RegisterUnitId(162)]",
        ) => 160,
        (
            "[RegisterUnitId(97)]",
            "[RegisterUnitId(97),RegisterUnitId(100)]",
            "[RegisterUnitId(100)]",
        ) => 97,
        _ => return None,
    };
    let (taken_less, unsigned) = match branch.kind.as_ref() {
        "ConditionalBranchI64LessThan" => (true, false),
        "ConditionalBranchI64GreaterOrEqual" => (false, false),
        "ConditionalBranchU64LessThan" => (true, true),
        "ConditionalBranchU64GreaterOrEqual" => (false, true),
        _ => return None,
    };
    // Unsigned limit >= word is the same edge as word < limit + 1.
    // Use a mathematical limit so MAX + 1 cannot wrap to zero.
    if compare.kind.as_ref() == "CompareI64" && unsigned {
        let [literal, source] = compare.reads.as_slice() else {
            return None;
        };
        let register = &registers[*literal];
        if !register.unsigned_word || register.class != 0 || register.definitions != 1 {
            return None;
        }
        let writer = body.iter().find(|row| row.writes == [*literal])?;
        if !writer.reads.is_empty() {
            return None;
        }
        return Some(Test {
            source: *source,
            limit: i128::from(super::bits(&writer.kind)?) + 1,
            flags,
            taken_less: !taken_less,
            unsigned,
        });
    }
    let [source] = compare.reads.as_slice() else {
        return None;
    };
    let limit = match compare.kind.as_ref() {
        "CompareI64Zero" => 0,
        immediate => immediate
            .strip_prefix("CompareI64Immediate{immediate:Unsigned(")?
            .strip_suffix(")}")?
            .parse::<u16>()
            .ok()?,
    };
    Some(Test {
        source: *source,
        limit: i128::from(limit),
        flags,
        taken_less,
        unsigned,
    })
}

fn flag_unit(flags: &str) -> Option<u32> {
    match flags {
        "RegisterUnitId(160)" => Some(160),
        "RegisterUnitId(97)" => Some(97),
        _ => None,
    }
}

impl Flow {
    pub(super) fn unsigned_entry_test(&self, block: usize, source: usize, threshold: u16) -> bool {
        self.tests.get(block).is_some_and(|test| {
            test.is_some_and(|test| {
                test.source == source
                    && test.limit == i128::from(threshold)
                    && test.unsigned
                    && !test.taken_less
                    && test.flags == 160
                    && self.successors[block][0] != self.successors[block][1]
            })
        })
    }
    pub(super) fn outgoing(&self) -> &[[Option<usize>; 2]] {
        &self.successors
    }

    pub(super) fn entry_block(&self) -> usize {
        assert!(!self.successors.is_empty(), "missing incoming control flow");
        self.entry
    }
    pub(super) fn parse(
        payload: &str,
        blocks: &[usize],
        rows: &[Site],
        registers: &[Register],
    ) -> Self {
        let count = blocks.len() - 1;
        let mut records = payload.split_terminator(';');
        let entry = records
            .next()
            .unwrap()
            .strip_prefix("flow2~")
            .unwrap()
            .parse()
            .unwrap();
        assert!(entry < count);
        let mut predecessors = vec![None; count];
        let mut outgoing = Vec::with_capacity(count);
        let mut reached = vec![false; count];
        let mut tests = Vec::with_capacity(count);
        for (index, bounds) in blocks.windows(2).enumerate() {
            let fields = records
                .next()
                .expect("missing control block")
                .split('~')
                .collect::<Vec<_>>();
            let [id, shape, edges, prior, effects @ ..] = fields.as_slice() else {
                panic!("malformed control block")
            };
            assert_eq!(effects.len(), 6);
            let (branch, body) = rows[bounds[0]..bounds[1]].split_last().unwrap();
            assert_eq!(branch.id.to_string(), *id);
            let successors = numbers(edges);
            let condition = match *shape {
                jump if jump.starts_with("jump,") => {
                    assert_eq!(successors, [jump[5..].parse::<usize>().unwrap()]);
                    None
                }
                "stop" if successors.is_empty() => None,
                _ => {
                    let parts = shape.split(',').collect::<Vec<_>>();
                    let [sense, less, other] = parts.as_slice() else {
                        panic!("wrong terminator arity")
                    };
                    let less = less.parse::<usize>().unwrap();
                    let other = other.parse::<usize>().unwrap();
                    match *sense {
                        // Old inventories recorded two successors without
                        // an unsigned opcode. Such a pair proves no bound.
                        "pair" => {
                            assert_eq!(successors, [less, other]);
                            None
                        }
                        "lt" => {
                            assert_eq!(successors, [less, other]);
                            Some("ConditionalBranchI64LessThan")
                        }
                        "ge" => {
                            assert_eq!(successors, [other, less]);
                            Some("ConditionalBranchI64GreaterOrEqual")
                        }
                        "ult" => {
                            assert_eq!(successors, [less, other]);
                            Some("ConditionalBranchU64LessThan")
                        }
                        "uge" => {
                            assert_eq!(successors, [other, less]);
                            Some("ConditionalBranchU64GreaterOrEqual")
                        }
                        _ => panic!("invalid control terminator"),
                    }
                }
            };
            if let Some(expected) = condition {
                assert_eq!(branch.kind.as_ref(), expected);
            } else {
                assert!(!matches!(
                    branch.kind.as_ref(),
                    "ConditionalBranchI64LessThan"
                        | "ConditionalBranchI64GreaterOrEqual"
                        | "ConditionalBranchU64LessThan"
                        | "ConditionalBranchU64GreaterOrEqual"
                ));
            }
            outgoing.push([successors.first().copied(), successors.get(1).copied()]);
            for (ordinal, &target) in successors.iter().enumerate() {
                predecessors[target] = (!reached[target]).then_some((index, ordinal));
                reached[target] = true;
            }
            let test = if let Some(compare) = body.last() {
                assert_eq!(compare.id.to_string(), *prior);
                comparison(compare, branch, effects, body, registers)
            } else {
                assert!(prior.is_empty());
                None
            };
            if test.is_some() {
                assert_eq!(successors.len(), 2);
            }
            tests.push(test);
        }
        assert!(records.next().is_none());
        Self {
            entry,
            predecessors,
            successors: outgoing,
            tests,
        }
    }

    // A path to the use in the graph with the writer removed refutes
    // dominance. Require a real path in the original graph as well.
    pub(super) fn dominates(&self, writer: usize, consumer: usize) -> bool {
        if self.successors.is_empty() || writer == consumer {
            return false;
        }
        self.covered_by(&[writer], consumer)
    }

    // Multiple predecessor copies can jointly define an inlined block parameter.
    pub(super) fn covered_by(&self, writers: &[usize], consumer: usize) -> bool {
        if self.successors.is_empty() {
            return false;
        }
        let reaches = |avoid: &[usize]| {
            let mut seen = vec![false; self.successors.len()];
            let mut pending = vec![self.entry];
            while let Some(block) = pending.pop() {
                if seen[block] || avoid.contains(&block) {
                    continue;
                }
                if block == consumer {
                    return true;
                }
                seen[block] = true;
                pending.extend(self.successors[block].iter().flatten().copied());
            }
            false
        };
        reaches(&[]) && !reaches(writers)
    }

    // Follow only forced predecessor edges. The compared word must be
    // defined before the comparison, and cannot be redefined on the way
    // to the use. A missing path, a join or an entry bypass proves nothing.
    pub(super) fn unsigned_floor(
        &self,
        consumer: usize,
        source: usize,
        flags: Option<&str>,
        definition: Definition,
        starts: &[usize],
    ) -> Option<u64> {
        let flags = flag_unit(flags?)?;
        let writer = match definition {
            Definition::Instruction(row) => {
                let block = starts.partition_point(|&start| start <= row) - 1;
                if row + 1 >= starts[block + 1] {
                    return None;
                }
                block
            }
            Definition::Parameter(block) => block,
        };
        let mut block = consumer;
        for _ in 0..self.tests.len().min(64) {
            if block == self.entry {
                break;
            }
            let (parent, ordinal) = self.predecessors[block]?;
            if let Some(test) = self.tests[parent]
                && test.unsigned
                && test.flags == flags
                && test.source == source
                && (ordinal == 0) != test.taken_less
                && self.dominates(parent, consumer)
                && match definition {
                    Definition::Parameter(block) => parent == block,
                    Definition::Instruction(row) if writer == parent => {
                        row + 2 < starts[parent + 1]
                    }
                    Definition::Instruction(_) => self.dominates(writer, parent),
                }
            {
                return u64::try_from(test.limit).ok();
            }
            if parent == writer {
                break;
            }
            block = parent;
        }
        None
    }

    pub(super) fn bounds(
        &self,
        mut block: usize,
        source: usize,
        flags: Option<&str>,
        definition: Option<usize>,
        starts: &[usize],
    ) -> Option<(i128, i128)> {
        let flags = flag_unit(flags?)?;
        // Only a unique entry-block definition can justify using the
        // same word at every comparison and at the candidate.
        let definition = definition?;
        let end = *starts.get(self.entry + 1)?;
        if definition < starts[self.entry] || definition + 1 >= end {
            return None;
        }
        let mut low = i128::from(i64::MIN);
        let mut high = i128::from(i64::MAX);
        let mut unsigned_low = 0;
        let mut unsigned_high = i128::from(u64::MAX);
        let mut constrained = false;
        // Require a single path back to entry. A join, back edge or
        // exhausted traversal invalidates this particular derivation.
        for _ in 0..self.tests.len().min(64) {
            if block == self.entry {
                // An unsigned lower bound admits words with the high bit
                // set, even under a signed upper bound. Intersect only if
                // the unsigned path itself excludes all such words.
                if unsigned_high <= i128::from(i64::MAX) {
                    low = low.max(unsigned_low);
                    high = high.min(unsigned_high);
                    constrained = true;
                }
                return (constrained && low < high).then_some((low, high));
            }
            let (parent, ordinal) = self.predecessors[block]?;
            if let Some(test) = self.tests[parent]
                && test.source == source
                && test.flags == flags
            {
                if parent == self.entry && definition + 2 >= end {
                    return None;
                }
                let (minimum, maximum) = if test.unsigned {
                    (&mut unsigned_low, &mut unsigned_high)
                } else {
                    constrained = true;
                    (&mut low, &mut high)
                };
                if (ordinal == 0) == test.taken_less {
                    *maximum = (*maximum).min(test.limit - 1);
                } else {
                    *minimum = (*minimum).max(test.limit);
                }
            }
            block = parent;
        }
        None
    }
}
#[cfg(test)]
mod tests {
    use super::super::{Input, Span};
    use crate::aegraph::byte_replay::correspondence::{Premises, verify};

    #[test]
    fn predecessor_copies_must_cover_both_arms_and_reach_the_store() {
        let flow = super::Flow {
            successors: vec![
                [Some(1), Some(2)],
                [Some(3), None],
                [Some(3), None],
                [Some(0), None],
                [None, None],
            ],
            ..Default::default()
        };
        assert!(flow.covered_by(&[1, 2], 3));
        assert!(!flow.covered_by(&[1], 3));
        assert!(!flow.covered_by(&[2], 3));
        assert!(!flow.covered_by(&[1, 2], 4));
    }
    #[test]
    fn a_copied_call_literal_requires_the_writer_on_every_reachable_path() {
        use super::super::super::visits::{ScalarInput, ScalarOrigin};

        // Entry 0 reaches the writer in 1. Both arms of the diamond go to
        // the call in 4, which can also loop back to 2.
        let record = concat!(
            "0~0~u64~Scratch~None~None~;1~0~u64~InstructionResult{instruction:SelectedInstructionId(5),source_value:ValueId(1)}~None~None~;!",
            "~~~;MaterializeI64{value:Unsigned(7)}~~0,~;~~~;~~~;~~~;CopyI64~0,~1,~;CallUnit~1,~~;~~~;~~~;!",
            "!flow2~0;0~jump,1~1,~~[]~[]~[]~[]~[]~[];2~pair,2,3~2,3,~1~[]~[]~[]~[]~[]~[];",
            "3~jump,4~4,~~[]~[]~[]~[]~[]~[];4~jump,4~4,~~[]~[]~[]~[]~[]~[];",
            "7~pair,2,5~2,5,~6~[]~[]~[]~[]~[]~[];8~stop~~~[]~[]~[]~[]~[]~[];"
        );
        let read = |text: &str| {
            let input = Input::new(1, 0, "t0,i1,t2,t3,t4,i5,i6,t7,t8,", text);
            let scalar = ScalarInput {
                origin: ScalarOrigin::Matching,
                call: 6,
                register: 1,
                producer: 5,
            };
            input.check_scalar_inputs(std::slice::from_ref(&scalar));
            input.call_literal(&scalar)
        };
        assert_eq!(read(record), Some((7, true)));
        let other_entry = record
            .replace("flow2~0", "flow2~5")
            .replace("8~stop~~", "8~jump,1~1,~");
        assert_eq!(read(&other_entry), Some((7, true)));
        assert_eq!(
            read(&record.replace("Unsigned(7)", "Unsigned(8)")),
            Some((8, true))
        );
        for changed in [
            record.replace("0~jump,1~1,", "0~pair,1,2~1,2,"),
            record.replace("0~jump,1~1,", "0~jump,5~5,"),
            record.replace("!flow2~0", "!flow2~2"),
            record.replace("!!flow2", "!d0,!flow2"),
            record.replace("CopyI64", "ZeroExtendU32"),
            record.split_once("!flow2").unwrap().0.to_owned(),
        ] {
            assert_eq!(read(&changed), None);
        }
        let malformed = record.replace("0~jump,1~1,", "0~jump,1~4,");
        assert!(std::panic::catch_unwind(|| read(&malformed)).is_err());
    }

    const ROSTER: &str = "p0,b1,t2,b3,t4,t5,p6,t7,";
    const SIGNED: &str = concat!(
        "0~0~u64~EntryParameter{source_value:ValueId(1),parameter_index:0}~Some(FunctionParameter(0))~Some(RegisterViewId(0))~;",
        "1~0~u64~Scratch~None~None~;2~0~u64~Scratch~None~None~;!",
        "CopyI64~0,~1,~;CompareI64Zero~1,~~;ConditionalBranchI64LessThan~~~;",
        "CompareI64Immediate{immediate:Unsigned(10)}~1,~~;ConditionalBranchI64LessThan~~~;",
        "ReturnScalar~~~;SignExtendI32~1,~2,~;ReturnScalar~2,~~;!!flow2~0;",
        "2~lt,2,1~2,1,~1~[]~[RegisterUnitId(97)]~[]~[RegisterUnitId(97),RegisterUnitId(100)]~[RegisterUnitId(100)]~[];",
        "4~lt,3,2~3,2,~3~[]~[RegisterUnitId(97)]~[]~[RegisterUnitId(97),RegisterUnitId(100)]~[RegisterUnitId(100)]~[];",
        "5~stop~~~[]~[]~[]~[]~[]~[];7~stop~~6~[]~[]~[]~[]~[]~[];"
    );
    fn replay(text: &str, roster: &str, target: usize) -> (Option<(i128, i128)>, bool) {
        let (flags, bytes) = match target {
            0 => ("RegisterUnitId(160)", 3),
            1 => ("RegisterUnitId(97)", 4),
            _ => unreachable!(),
        };
        let witness = format!(
            "0![]!!6~SignExtendI32~1.0.Use,2.0.Def,~1~{bytes}~[]~[]~[]~;!1,!6~CopyI64~1.0.Use,2.0.Def,~0~{bytes}~[]~[]~[]~;"
        );
        let mut input = Input::new(1, 1, roster, text);
        let mut premises = Premises {
            flags: Some(flags),
            ..Default::default()
        };
        let span = Span {
            visit: 1,
            target,
            block: 3,
            start: 0,
            width: 1,
        };
        assert!(input.consume(&span, &witness, &mut premises));
        assert!(premises.literals.is_empty() && premises.entries.is_empty());
        let interval = match premises.carriers.as_slice() {
            [] => None,
            &[(1, low, high)] => Some((low, high)),
            _ => panic!("unexpected carriers"),
        };
        let graph = format!("rewrite {bytes} {bytes} 0/,0 0 input~0@0");
        (
            interval,
            verify(&witness, 1, &graph, &premises, false).is_ok(),
        )
    }

    fn unsigned(low: u16, end: u16) -> String {
        SIGNED
            .replace("Unsigned(10)", &format!("Unsigned({end})"))
            .replace(
                "CompareI64Zero",
                &format!("CompareI64Immediate{{immediate:Unsigned({low})}}"),
            )
            .replace("BranchI64", "BranchU64")
            .replace("~lt,", "~ult,")
    }

    fn decrement_stream() -> String {
        let word = "Integer(IntegerType{kind:Fixed(Bits(64)),sign:Unsigned})";
        unsigned(3, 100)
            .replace("~0~u64~", &format!("~0~{word}~"))
            .replace(
                "SignExtendI32~1,~2,~;ReturnScalar~2,~~",
                "OP~1,~2,~o1,;ReturnScalar~~~",
            )
    }

    fn check_decrement(stream: &str, amount: u64, roster: &str) -> [usize; 4] {
        let digest = ["7"; 32].join(",");
        let opcode = format!(
            "ExactSubtractI64Immediate{{immediate:Unsigned({amount}),obligation:ObligationId(1),accepted_fact:AcceptedObligationFactIdentity([{digest}])}}"
        );
        let witness = format!("0![]!!6~{opcode}~1.0.Use,2.0.Def,~0~4~[]~[]~[]~o1,;!!");
        let mut input = Input::new(1, 1, roster, &stream.replace("OP~", &format!("{opcode}~")));
        let span = Span {
            visit: 1,
            target: 1,
            block: 3,
            start: 0,
            width: 1,
        };
        let mut premises = Premises {
            flags: Some("RegisterUnitId(97)"),
            ..Default::default()
        };
        assert!(input.consume(&span, &witness, &mut premises));
        verify(&witness, 1, "rewrite 4 0 empty/ empty", &premises, false).unwrap()
    }
    #[test]
    fn erased_word_decrement_needs_the_forced_unsigned_arm() {
        let original = decrement_stream();
        assert_eq!(check_decrement(&original, 3, ROSTER), [1, 0, 0, 1]);
        assert_eq!(check_decrement(&original, 4, ROSTER), [1, 0, 0, 0]);
        for changed in [
            original.replace("ult,2,1~2,1,", "ult,1,2~1,2,"),
            original.replace("Unsigned(3)}~1,", "Unsigned(3)}~0,"),
            original
                .replacen("BranchU64", "BranchI64", 1)
                .replacen("~ult,", "~lt,", 1),
            original.replace("!!flow2", "!d1,!flow2"),
            original.replace("Id(97)", "Id(160)"),
            original.replace("~stop~~~", "~jump,3~3,~~"),
            original.replace("flow2~0", "flow2~1"),
            original.replace("Bits(64)", "Bits(32)"),
            original.replace("sign:Unsigned", "sign:Signed"),
        ] {
            assert_eq!(
                check_decrement(&changed, 3, ROSTER),
                [1, 0, 0, 0],
                "{changed}"
            );
        }
    }
    #[test]
    fn parameter_decrement_needs_one_scalar_write_per_incoming_edge() {
        let original = decrement_stream();
        // Two different predecessors enter block 9 (dense index zero).
        let roster = format!("{ROSTER}t8,t9,t10,");
        let joined = original
            .replacen("Scratch~None", "BlockParameter{source_value:ValueId(41),block:SelectedBlockId(9),parameter_index:0}~Some(BlockParameter{block:BlockId(13),position:0})",1)
            .replace("CopyI64~0,~1,~", "NoOp~~~")
            .replace("!!flow2~0;", "Branch~~~;Jump~~~;Jump~~~;!u0,d1,u0,d1,!flow2~4;")
            + "8~pair,5,6~5,6,~~[]~[]~[]~[]~[]~[];9~jump,0~0,~~[]~[]~[]~[]~[]~[];10~jump,0~0,~~[]~[]~[]~[]~[]~[];"
            + "!edges1;9~2~2:2:0:~1:1:0:;1~4~3:3:0:~2:2:0:;2~5;3~7;4~8~5:5:0:~6:6:0:;5~9~9:13:6:0,1,41,;6~10~9:13:6:0,1,41,;";
        let prove = |text: &str| check_decrement(text, 3, &roster);
        assert_eq!(prove(&joined), [1, 0, 0, 1]);
        for changed in [
            joined.split_once("!edges1").unwrap().0.to_owned(),
            joined
                .replace("!u0,d1,u0,d1,", "!u0,d1,")
                .replacen("9:13:6:0,1,41,", "9:13:0:", 1),
            joined.replace(
                "9:13:6:0,1,41,;6~10~9:13:6:0,1,41,",
                "9:13:12:0,1,41,0,1,41,;6~10~9:13:0:",
            ),
            joined
                .replace("!u0,d1,", "!d1,u0,d1,")
                .replace("1~4~3:3:0:", "1~4~3:3:3:"),
            joined.replace("NoOp~~~", "CopyI64~0,~1,~"),
            joined.replacen("9:13:6:", "9:12:6:", 1),
            joined.replacen("0,1,41,", "0,1,42,", 1),
            joined.replace("position:0", "position:1"),
            joined.replace("SelectedBlockId(9)", "SelectedBlockId(8)"),
            joined.replace("flow2~4", "flow2~0"),
        ] {
            assert_eq!(prove(&changed), [1, 0, 0, 0], "{changed}");
        }
        for malformed in [
            joined.replace("6~10~9:", "6~10~3:"),
            joined.replace("6~10~9:", "6~11~9:"),
            joined.replace("6~10~9:", "9~10~9:"),
            joined.replace("0,1,41,", "2,1,41,"),
            joined.replace("6~10~9:13:6:0,1,41,;", "6~10;"),
        ] {
            assert!(std::panic::catch_unwind(|| prove(&malformed)).is_err());
        }
    }

    #[test]
    fn unsigned_byte_ranges_require_the_same_source_and_polarity_on_both_targets() {
        for (low, end) in [(48, 58), (65, 71), (97, 103)] {
            let original = unsigned(low, end);
            let reversed = original
                .replace("LessThan", "GreaterOrEqual")
                .replace("ult,2,1~2,1,", "uge,2,1~1,2,")
                .replace("ult,3,2~3,2,", "uge,3,2~2,3,");
            for arm in [original, reversed] {
                let x86 = arm
                    .replace("Id(97)", "Id(160)")
                    .replace("Id(100)", "Id(162)");
                let expected = (Some((i128::from(low), i128::from(end) - 1)), true);
                assert_eq!(replay(&arm, ROSTER, 1), expected);
                assert_eq!(replay(&x86, ROSTER, 0), expected);
                assert_eq!(replay(&arm, ROSTER, 0), (None, false));
                assert_eq!(replay(&x86, ROSTER, 1), (None, false));
            }
        }
    }

    #[test]
    fn unsigned_minimum_does_not_exclude_negative_signed_words() {
        let original = unsigned(48, 58);
        let check = |text: &str| replay(text, ROSTER, 1);
        let lower_only = original.replace("Unsigned(58)}~1,", "Unsigned(58)}~0,");
        assert_eq!(check(&lower_only), (None, false));
        let signed_upper = original
            .replace(
                "Unsigned(58)}~1,~~;ConditionalBranchU64",
                "Unsigned(58)}~1,~~;ConditionalBranchI64",
            )
            .replace("4~ult,", "4~lt,");
        // Both -1 and i64::MIN satisfy the two comparisons. The latter
        // changes on sign extension from its low word.
        let (range, accepted) = check(&signed_upper);
        assert_eq!(range, Some((i128::from(i64::MIN), 57)));
        assert!(!accepted);
        for word in [-1_i64, i64::MIN] {
            assert!(word as u64 >= 48 && word < 58);
            let (low, high) = range.unwrap();
            assert!((low..=high).contains(&i128::from(word)));
        }
        let signed_lower = original
            .replacen("BranchU64", "BranchI64", 1)
            .replacen("~ult,", "~lt,", 1);
        assert_eq!(check(&signed_lower), (Some((48, 57)), true));
        assert_eq!(
            check(&original.replace("Unsigned(48)}~1,", "Unsigned(48)}~0,")),
            (Some((0, 57)), true)
        );
        assert_eq!(check(&unsigned(58, 48)), (None, false));
        assert_eq!(check(&unsigned(0, 0)), (None, false));
    }

    #[test]
    fn unsigned_edges_flags_and_operands_cannot_be_invented() {
        let original = unsigned(48, 58);
        let check = |text: &str| replay(text, ROSTER, 1);
        let legacy = original
            .replace("ConditionalBranchU64LessThan", "")
            .replace("~ult,", "~pair,");
        assert_eq!(check(&legacy), (None, false));
        for changed in [
            original.replace("4~ult,3,2~3,2,", "4~ult,2,3~2,3,"),
            original.replace("4~ult,3,2~3,2,", "4~ult,3,3~3,3,"),
            original.replace("5~stop~~~", "5~jump,3~3,~~"),
            original.replace("~1,~~;Conditional", "~0,~~;Conditional"),
            original.replace("~[RegisterUnitId(97)]~", "~[]~"),
            original.replace(
                "[RegisterUnitId(97),RegisterUnitId(100)]",
                "[RegisterUnitId(100)]",
            ),
            original.replace("~[RegisterUnitId(100)]~", "~[]~"),
            original
                .replace("~[];4~ult,", "~[RegisterUnitId(97)];4~ult,")
                .replace("~[];5~stop", "~[RegisterUnitId(97)];5~stop"),
            original.replace("Unsigned(58)", "Unsigned(18446744073709551615)"),
            original.replace("!flow2", "d1,!flow2"),
        ] {
            assert_ne!(changed, original);
            assert_eq!(check(&changed), (None, false), "{changed}");
        }
        for malformed in [
            original.replace("~ult,", "~lt,"),
            original.replace("~ult,", "~pair,"),
            original.replace("LessThan", "GreaterOrEqual"),
            original.replace("~3,2,~", "~2,3,~"),
            original
                .replace("LessThan", "GreaterOrEqual")
                .replace("~ult,", "~uge,"),
            original.replace("4~ult,3,2~3,2,~3~", "4~ult,3,2~3,2,~0~"),
            original.replace("ConditionalBranchU64LessThan", ""),
        ] {
            assert_ne!(malformed, original);
            assert!(std::panic::catch_unwind(|| check(&malformed)).is_err());
        }
    }

    #[test]
    fn branch_constraints_bind_signed_flags_source_and_all_predecessors() {
        let original = SIGNED;
        let replay = |text: &str, roster: &str| replay(text, roster, 1).1;
        let check = |text: &str| replay(text, "p0,b1,t2,b3,t4,t5,p6,t7,");
        assert!(check(original));
        let moved = original
            .replace("CopyI64~0,~1,~;", "")
            .replacen("ReturnScalar~~~;", "CopyI64~0,~1,~;ReturnScalar~~~;", 1)
            .replace("5~stop~~~", "5~stop~~0~");
        assert!(!replay(&moved, "b1,t2,b3,t4,p0,t5,p6,t7,"));
        let reversed = original
            .replace("LessThan", "GreaterOrEqual")
            .replace("lt,2,1~2,1,", "ge,2,1~1,2,")
            .replace("lt,3,2~3,2,", "ge,3,2~2,3,");
        assert!(check(&reversed));
        assert!(!check(original.split("!flow2").next().unwrap()));
        for changed in [
            original.replace("~lt,2,1~2,1,~", "~lt,1,2~1,2,~"),
            original.replace("~lt,3,2~3,2,~", "~lt,2,3~2,3,~"),
            original.replace("5~stop~~~", "5~jump,3~3,~~"),
            original.replace("Zero~1,", "Zero~0,"),
            original.replace("~[RegisterUnitId(100)]~", "~[]~"),
            original.replace(
                "[RegisterUnitId(97),RegisterUnitId(100)]",
                "[RegisterUnitId(100)]",
            ),
            original.replace("~[RegisterUnitId(97)]~", "~[RegisterUnitId(160)]~"),
            original
                .replace("LessThan", "GreaterOrEqual")
                .replace("~lt,", "~ge,")
                .replace("2,1~", "1,2~")
                .replace("3,2~", "2,3~"),
            original.replace("flow2~0", "flow2~1"),
            original.replace("!flow2", "d1,!flow2"),
        ] {
            assert!(!check(&changed), "{changed}");
        }
        for malformed in [
            original.replace("4~lt,3,2~3,2,~3~", "4~lt,3,2~3,2,~0~"),
            original.replace("~2,1,~", "~1,2,~"),
            original.replace("~3,2,~", "~2,3,~"),
            original.replace("5~stop~~~", "5~jump,3~~~"),
            original.replace("5~stop~~~", "5~jump,3~2,~~"),
            original.replace("5~stop~~~", "5~pair,3,1~2,1,~~"),
            original.replace("LessThan", "GreaterOrEqual"),
        ] {
            assert!(std::panic::catch_unwind(|| check(&malformed)).is_err());
        }
    }
}
