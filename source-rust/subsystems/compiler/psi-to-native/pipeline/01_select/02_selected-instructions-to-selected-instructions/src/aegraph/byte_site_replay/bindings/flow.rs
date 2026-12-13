//! Restrict a register only on paths forced by signed comparisons.
//! The independent inventory supplies the entire successor graph. An
//! interval associated with a parameter is never a premise of this proof.
use super::{Site, numbers};

#[derive(Clone, Copy)]
struct Test {
    source: usize,
    limit: i128,
    flags: u32,
    taken_less: bool,
}

#[derive(Default)]
pub(super) struct Flow {
    entry: usize,
    predecessors: Vec<Option<(usize, usize)>>,
    tests: Vec<Option<Test>>,
}

fn comparison(compare: &Site, branch: &Site, effects: &[&str]) -> Option<Test> {
    let [source] = compare.reads.as_slice() else {
        return None;
    };
    if !compare.writes.is_empty() || !branch.reads.is_empty() || !branch.writes.is_empty() {
        return None;
    }
    let ["[]", defined, "[]", used, counter, "[]"] = effects else {
        return None;
    };
    // A conditional jump also consumes and updates RIP or PC.
    let flags = match (*defined, *used, *counter) {
        (
            "[RegisterUnitId(96)]",
            "[RegisterUnitId(96),RegisterUnitId(98)]",
            "[RegisterUnitId(98)]",
        ) => 96,
        (
            "[RegisterUnitId(97)]",
            "[RegisterUnitId(97),RegisterUnitId(100)]",
            "[RegisterUnitId(100)]",
        ) => 97,
        _ => return None,
    };
    let taken_less = match branch.kind.as_str() {
        "ConditionalBranchI64LessThan" => true,
        "ConditionalBranchI64GreaterOrEqual" => false,
        _ => return None,
    };
    let limit = match compare.kind.as_str() {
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
    })
}

impl Flow {
    pub(super) fn parse(payload: &str, blocks: &[usize], rows: &[Site]) -> Self {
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
            let signed = match *shape {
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
                        _ => panic!("invalid control terminator"),
                    }
                }
            };
            if let Some(expected) = signed {
                assert_eq!(branch.kind, expected);
            } else {
                assert!(!matches!(
                    branch.kind.as_str(),
                    "ConditionalBranchI64LessThan" | "ConditionalBranchI64GreaterOrEqual"
                ));
            }
            for (ordinal, &target) in successors.iter().enumerate() {
                predecessors[target] = (!reached[target]).then_some((index, ordinal));
                reached[target] = true;
            }
            let test = if let Some(compare) = body.last() {
                assert_eq!(compare.id.to_string(), *prior);
                comparison(compare, branch, effects)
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
            tests,
        }
    }

    pub(super) fn bounds(
        &self,
        mut block: usize,
        source: usize,
        flags: Option<&str>,
        definition: Option<usize>,
        starts: &[usize],
    ) -> Option<(i128, i128)> {
        let flags = match flags? {
            "RegisterUnitId(96)" => 96,
            "RegisterUnitId(97)" => 97,
            _ => return None,
        };
        // Only a unique entry-block definition can justify using the
        // same word at every comparison and at the candidate.
        let definition = definition?;
        let end = *starts.get(self.entry + 1)?;
        if definition < starts[self.entry] || definition + 1 >= end {
            return None;
        }
        let mut low = i128::from(i64::MIN);
        let mut high = i128::from(i64::MAX);
        let mut constrained = false;
        // Require a single path back to entry. A join, back edge or
        // exhausted traversal invalidates this particular derivation.
        for _ in 0..self.tests.len().min(64) {
            if block == self.entry {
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
                constrained = true;
                if (ordinal == 0) == test.taken_less {
                    high = high.min(test.limit - 1);
                } else {
                    low = low.max(test.limit);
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
    fn branch_constraints_bind_signed_flags_source_and_all_predecessors() {
        let original = concat!(
            "0~0~u64~EntryParameter{source_value:ValueId(1),parameter_index:0}~Some(FunctionParameter(0))~Some(RegisterViewId(0))~;",
            "1~0~u64~Scratch~None~None~;2~0~u64~Scratch~None~None~;!",
            "CopyI64~0,~1,~;CompareI64Zero~1,~~;ConditionalBranchI64LessThan~~~;",
            "CompareI64Immediate{immediate:Unsigned(10)}~1,~~;ConditionalBranchI64LessThan~~~;",
            "ReturnScalar~~~;SignExtendI32~1,~2,~;ReturnScalar~2,~~;!!flow2~0;",
            "2~lt,2,1~2,1,~1~[]~[RegisterUnitId(97)]~[]~[RegisterUnitId(97),RegisterUnitId(100)]~[RegisterUnitId(100)]~[];",
            "4~lt,3,2~3,2,~3~[]~[RegisterUnitId(97)]~[]~[RegisterUnitId(97),RegisterUnitId(100)]~[RegisterUnitId(100)]~[];",
            "5~stop~~~[]~[]~[]~[]~[]~[];7~stop~~6~[]~[]~[]~[]~[]~[];"
        );
        let witness = "0![]!!6~SignExtendI32~1.0.Use,2.0.Def,~1~4~[]~[]~[]~;!1,!6~CopyI64~1.0.Use,2.0.Def,~0~4~[]~[]~[]~;";
        let replay = |text: &str, roster: &str| {
            let mut input = Input::new(1, 1, roster, text);
            let mut premises = Premises {
                flags: Some("RegisterUnitId(97)"),
                ..Default::default()
            };
            let span = Span {
                visit: 1,
                target: 1,
                block: 3,
                start: 0,
                width: 1,
            };
            assert!(input.consume(&span, witness, &mut premises));
            verify(witness, 1, "rewrite 4 4 0/,0 0 input~0@0", &premises, false).is_ok()
        };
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
            original.replace("~[RegisterUnitId(97)]~", "~[RegisterUnitId(96)]~"),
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
