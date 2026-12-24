// Audits direct parameter-forwarding copies at inlined call sites against the ordered
// argument table (`DAGARGS2`) captured before inlining. For each caller snapshot, we scan
// every non-stop block whose terminator carries an outer Psi operation ID, match `CopyI64`
// moves feeding `FunctionParameter(slot)` destinations back to the caller's entry parameter
// home, and verify exact `ValueId`, parameter index, register class, and scalar type
// agreement. Nested callees that inherit the outer operation ID are disambiguated either
// by an entry comparison `Anchor` or by whole-group matching in `guarded`.
//
// Scope boundary: a matching word width or value range never identifies an argument—only
// the exact pre-inlining `(caller, operation, slot)` identity and provenance chain do.
// Unresolved nested copies are counted separately rather than silently forgiven.
#[path = "arguments/guarded.rs"]
mod guarded;
use super::Input;
use std::sync::Arc;

type Key = (u64, u64, usize); // (caller_machine_id, outer_operation_id, callee_parameter_slot).
enum Anchor {
    Leaf,   // Non-nested call site; the outer operation ID alone identifies the copy.
    Nested, // Nested callee without a distinguishing entry compare; must match via `guarded`.
    Compare {
        count: usize, // Length of the contiguous `CopyI64` run immediately preceding the compare.
        ordinal: usize, // Position of this copy within that run (`ordinal < count`).
        kind: Arc<str>, // Expected `CompareI64Zero` or `CompareI64Immediate{...}` opcode.
    },
}

impl Anchor {
    fn parse(text: &str) -> Self {
        match text {
            "leaf" => Self::Leaf,
            "nested" => Self::Nested,
            _ => {
                let mut parts = text.splitn(3, ':');
                let count = parts.next().unwrap().parse().unwrap();
                let ordinal = parts.next().unwrap().parse().unwrap();
                let kind = parts.next().unwrap();
                assert!(
                    ordinal < count
                        && (kind == "CompareI64Zero" || kind.starts_with("CompareI64Immediate{"))
                );
                Self::Compare {
                    count,
                    ordinal,
                    kind: Arc::from(kind),
                }
            }
        }
    }

    fn identifies(&self, body: &[super::Site], offset: usize, destination: usize) -> bool {
        let Self::Compare {
            count,
            ordinal,
            kind,
        } = self
        else {
            return matches!(self, Self::Leaf);
        };
        let Some(start) = offset.checked_sub(*ordinal) else {
            return false;
        };
        let Some(end) = start.checked_add(*count) else {
            return false;
        };
        let Some(compare) = body.get(end) else {
            return false;
        };
        let operation = &body[offset].operations;
        compare.kind == *kind
            && compare.reads == [destination]
            && compare.operations == *operation
            && body[start..end]
                .iter()
                .all(|row| row.kind.as_ref() == "CopyI64" && row.operations == *operation)
    }
}

struct Argument {
    key: Key,            // Unique `(caller, operation, slot)` sort/lookup key.
    target: u64,         // Callee machine ID before inlining.
    formal: u64,         // Callee formal parameter `ValueId`.
    parameter: usize,    // Caller `EntryParameter` index supplying the forwarded value.
    actual: u64,         // Caller actual argument `ValueId`.
    anchor: Anchor,      // Disambiguation rule when nested calls share the outer operation ID.
    scalar: Arc<str>,    // Expected serialized `ScalarType` string on all three registers.
    observations: usize, // Number of verified matching copies seen across caller snapshots.
}

pub(in super::super) struct Arguments {
    total: usize,                    // Total scalar arguments in the pre-inlining census.
    disagreements: usize, // Resolved copies whose provenance or type disagreed; must be 0.
    unresolved: usize,    // Nested copies not identified by `anchor` or `guarded`.
    unresolved_disagreements: usize, // Subset of `unresolved` that also failed agreement checks.
    slots: Vec<Argument>, // Sorted by `Argument::key` for binary search during `observe`.
    groups: Vec<guarded::Group>, // Whole-group guarded callee bindings checked before per-copy scan.
}

fn scalar_field<Value: std::str::FromStr>(text: &str, prefix: &str, suffix: &str) -> Option<Value> {
    text.strip_prefix(prefix)?
        .strip_suffix(suffix)?
        .parse()
        .ok()
}

impl Arguments {
    pub(in super::super) fn parse(text: &str) -> Self {
        assert_ne!(
            text, "unavailable",
            "missing execution contracts for argument audit"
        );
        let mut header = text.splitn(3, ' ');
        let total = header
            .next()
            .unwrap()
            .parse::<usize>()
            .expect("missing checked scalar argument census");
        let recorded = header.next().unwrap().parse::<usize>().unwrap();
        let rows = header.next().unwrap();
        assert!(rows.is_empty() || rows.ends_with(';'));
        let mut slots = Vec::new();
        for row in rows.split_terminator(';') {
            let mut fields = row.splitn(9, ',');
            let caller = fields.next().unwrap().parse().unwrap();
            let operation = fields.next().unwrap().parse().unwrap();
            let target = fields.next().unwrap().parse().unwrap();
            let slot = fields.next().unwrap().parse().unwrap();
            let formal = fields.next().unwrap().parse().unwrap();
            let parameter = fields.next().unwrap().parse().unwrap();
            let actual = fields.next().unwrap().parse().unwrap();
            let anchor = Anchor::parse(fields.next().unwrap());
            let scalar: Arc<str> = Arc::from(fields.next().unwrap());
            assert!(!scalar.is_empty());
            slots.push(Argument {
                key: (caller, operation, slot),
                target,
                formal,
                parameter,
                actual,
                anchor,
                scalar,
                observations: 0,
            });
        }
        assert_eq!(slots.len(), recorded, "incomplete checked argument table");
        assert!(recorded <= total);
        slots.sort_unstable_by_key(|argument| argument.key);
        assert!(
            slots.windows(2).all(|pair| pair[0].key != pair[1].key),
            "duplicate checked argument slot"
        );
        Self {
            total,
            groups: Vec::new(),
            slots,
            disagreements: 0,
            unresolved: 0,
            unresolved_disagreements: 0,
        }
    }

    pub(in super::super) fn observe(&mut self, caller: u64, input: &Input, stream: &str) {
        let start = self.slots.partition_point(|item| item.key.0 < caller);
        let end = self.slots.partition_point(|item| item.key.0 <= caller);
        let slots = &mut self.slots[start..end];
        if slots.is_empty() {
            return;
        }
        let mut guarded = Vec::new();
        for group in self
            .groups
            .iter_mut()
            .filter(|group| group.caller == caller)
        {
            group.attempts += 1;
            if let Some(copies) = group.check(input, stream) {
                group.visits += 1;
                guarded.extend(copies);
            }
        }
        let registers = stream
            .split('!')
            .next()
            .unwrap()
            .split_terminator(';')
            .map(|text| text.split('~').collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let flow = stream
            .split('!')
            .nth(3)
            .expect("missing control flow for argument audit");
        let mut blocks = flow.split_terminator(';');
        let entry_block = blocks
            .next()
            .unwrap()
            .strip_prefix("flow2~")
            .unwrap()
            .parse::<usize>()
            .unwrap();
        let entry_range = input.blocks[entry_block]..input.blocks[entry_block + 1];
        for (range, block) in input.blocks.windows(2).zip(blocks) {
            if block.split('~').nth(1) == Some("stop") {
                continue;
            }
            let (terminator, body) = input.rows[range[0]..range[1]].split_last().unwrap();
            // An inlined continuation carries the outer operation on
            // its branch as well as its argument moves.
            let Some(operation) = scalar_field::<u64>(&terminator.operations, "", ",") else {
                continue;
            };
            for (offset, row) in body.iter().enumerate() {
                if row.kind.as_ref() != "CopyI64" || row.operations != terminator.operations {
                    continue;
                }
                let ([source], [destination]) = (row.reads.as_slice(), row.writes.as_slice())
                else {
                    continue;
                };
                let result = &registers[*destination];
                let Some(slot) = scalar_field::<usize>(result[4], "Some(FunctionParameter(", "))")
                else {
                    continue;
                };
                let key = (caller, operation, slot);
                let Ok(index) = slots.binary_search_by_key(&key, |item| item.key) else {
                    continue;
                };
                let argument = &mut slots[index];
                let origin = |instruction, value| {
                    format!(
                        "InstructionResult{{instruction:SelectedInstructionId({instruction}),source_value:ValueId({value})}}"
                    )
                };

                // A nested clone can inherit the outer operation. Refuse
                // disagreement for inspection without claiming wrong code.
                let prior = &input.registers[*source];
                let (Some(entry), Some(definition)) = (prior.copy, prior.producer) else {
                    continue;
                };
                if prior.definitions != 1
                    || input.registers[entry].definitions != 1
                    || input.registers[*destination].definitions != 1
                    || !entry_range.contains(&definition)
                    || (range[0] == entry_range.start && definition >= range[0] + offset)
                {
                    continue;
                }
                let incoming = &registers[entry];
                if !incoming[3].starts_with("EntryParameter{") {
                    continue;
                }
                let parent = &registers[*source];
                let parameter = argument.parameter;
                let actual = argument.actual;
                let expected = format!("Some(FunctionParameter({parameter}))");
                // A caller home may carry operation references before
                // its value. Keep them on the row for operation replay.
                let source_value = input.rows[definition]
                    .operations
                    .strip_suffix(&format!("v{actual},"))
                    .is_some_and(|prefix| {
                        prefix
                            .split_terminator(',')
                            .all(|item| item.parse::<u64>().is_ok())
                    });
                let agrees = result[3] == origin(row.id, argument.formal)
                    && incoming[3]
                        == format!(
                            "EntryParameter{{source_value:ValueId({actual}),parameter_index:{parameter}}}"
                        )
                    && incoming[4] == expected
                    && parent[4] == expected
                    && parent[3] == origin(input.rows[definition].id, actual)
                    && source_value
                    && [incoming, parent, result].iter().all(|fields| {
                        fields[1] == result[1] && fields[2] == argument.scalar.as_ref()
                    });
                let matched = guarded.iter().position(|copy| *copy == (row.id, slot));
                if let Some(index) = matched {
                    guarded.swap_remove(index);
                }
                if matched.is_none() && !argument.anchor.identifies(body, offset, *destination) {
                    self.unresolved += 1;
                    self.unresolved_disagreements += usize::from(!agrees);
                } else if agrees {
                    argument.observations += 1;
                } else {
                    self.disagreements += 1;
                    eprintln!(
                        "forwarded copy disagrees with outer invocation at visit {} caller {caller} operation {operation} callee {} slot {slot} instruction {}",
                        input.serial, argument.target, row.id
                    );
                }
            }
        }
        assert!(guarded.is_empty(), "unmatched guarded scalar copy");
    }

    pub(in super::super) fn check_totals(&self, slots: usize, forwarded: usize) {
        assert_eq!(self.total, slots, "wrong scalar census");
        assert_eq!(self.slots.len(), forwarded, "wrong forwarded census");
        assert_eq!(self.unresolved, 0, "ambiguous forwarded copies");
    }

    pub(in super::super) fn check_forward(&self, key: Key, expected: (u64, u64, usize, u64, &str)) {
        let index = self
            .slots
            .binary_search_by_key(&key, |item| item.key)
            .expect("missing forwarded argument");
        let item = &self.slots[index];
        assert_eq!(
            (
                item.target,
                item.formal,
                item.parameter,
                item.actual,
                item.scalar.as_ref()
            ),
            expected,
            "wrong forwarded argument"
        );
    }

    pub(in super::super) fn report(&self, serial: usize, architecture: &str) {
        let checked = self
            .slots
            .iter()
            .filter(|item| item.observations != 0)
            .count();
        let observations = self
            .slots
            .iter()
            .map(|item| item.observations)
            .sum::<usize>();
        eprintln!(
            "DAG inline arguments {architecture} stage={serial} scalar={} forwarded={} observed_slots={checked} copies={observations} without_inline_copy={} unresolved_copies={} unresolved_differences={} disagreements={}",
            self.total,
            self.slots.len(),
            self.total - checked,
            self.unresolved,
            self.unresolved_disagreements,
            self.disagreements
        );
        assert_eq!(
            self.disagreements, 0,
            "forwarded copy disagrees with outer invocation"
        );
    }
}
#[cfg(test)]
mod tests {
    use crate::aegraph::byte_site_replay::Coverage;

    const HALFWORD: &str = "Integer(IntegerType{kind:Fixed(Bits(16)),sign:Unsigned})";

    // Minimized from the two equal-width helper calls at operations 6
    // and 21. Keep each visit, live-in and retained instruction in sync
    // even in the negative case. Local copy equivalence still holds.
    fn replay(sources: [usize; 2], scalar: &str, late: bool) -> Coverage {
        let mut coverage = Coverage::default();
        let table = format!(
            "DAGARGS2 0 2 2 13404,6,14218,1,2,2,3,leaf,{HALFWORD};13404,21,14218,1,2,3,4,leaf,{HALFWORD};"
        );
        coverage.read("DAGSTAGE1 0 0 Aarch64 8 1");
        if !late {
            coverage.read(&table);
        }
        coverage.read("DAGFUNC1 0 13404 i0.2,i1,t2,i3.6,t4.6,i5.21,t6.21,t7,");
        let [left, right] = sources;
        let registers = format!(
            "0~0~{HALFWORD}~EntryParameter{{source_value:ValueId(3),parameter_index:2}}~Some(FunctionParameter(2))~Some(RegisterViewId(4))~3:0:65535;\
             1~0~{HALFWORD}~EntryParameter{{source_value:ValueId(4),parameter_index:3}}~Some(FunctionParameter(3))~Some(RegisterViewId(6))~4:0:65535;\
             2~0~{HALFWORD}~InstructionResult{{instruction:SelectedInstructionId(0),source_value:ValueId(3)}}~Some(FunctionParameter(2))~None~;\
             3~0~{HALFWORD}~InstructionResult{{instruction:SelectedInstructionId(1),source_value:ValueId(4)}}~Some(FunctionParameter(3))~None~;\
             4~0~{scalar}~InstructionResult{{instruction:SelectedInstructionId(3),source_value:ValueId(2)}}~Some(FunctionParameter(1))~None~;\
             5~0~{HALFWORD}~InstructionResult{{instruction:SelectedInstructionId(5),source_value:ValueId(2)}}~Some(FunctionParameter(1))~None~;"
        );
        coverage.read(&format!(
            "DAGPASS2 1 Aarch64 13404 b0.2,b1,t2,p3.6,t4.6,p5.21,t6.21,t7, {registers}!\
             CopyI64~0,~2,~v3,;CopyI64~1,~3,~v4,;~~~;CopyI64~{left},~4,~;~4,~~;CopyI64~{right},~5,~;~5,~~;~~~;!!\
             flow2~0;2~jump,1~1,~1~[]~[]~[]~[]~[]~[];4~jump,2~2,~3~[]~[]~[]~[]~[]~[];6~jump,3~3,~5~[]~[]~[]~[]~[]~[];7~stop~~~[]~[]~[]~[]~[]~[];"
        ));
        if late {
            coverage.read(&table);
        }
        for (block, instruction, operation, source, destination) in
            [(1, 3, 6, left, 4), (2, 5, 21, right, 5)]
        {
            let copy = format!("{instruction}~CopyI64~{source}.0.Use,{destination}.0.Def,");
            coverage.read(&format!(
                "DAGBYTES5 Aarch64 1 {block} 0 1 - 0![]!!{copy}~1~4~[]~[]~[]~{operation},;!{source},!{copy}~0~4~[]~[]~[]~{operation},; rewrite 4 4 0/,0 0 input~0@0"
            ));
        }
        coverage.read("DAGSTAGE1 2 0 Aarch64 8 1");
        coverage.read("DAGFUNC1 2 13404 i0.2,i1,t2,i3.6,t4.6,i5.21,t6.21,t7,");
        coverage
    }

    #[test]
    fn checks_each_forwarded_argument_once() {
        let coverage = replay([2, 3], HALFWORD, false);
        let table = coverage.plans[0].arguments.as_ref().unwrap();
        assert_eq!(table.slots.len(), 2);
        assert!(table.slots.iter().all(|slot| slot.observations == 1));
        assert_eq!(coverage.correspondence, [2, 0]);
        coverage.finish();
    }

    #[test]
    #[should_panic(expected = "forwarded copy disagrees with outer invocation")]
    fn rejects_consistent_same_width_swap() {
        replay([3, 2], HALFWORD, false).finish();
    }

    #[test]
    #[should_panic(expected = "forwarded copy disagrees with outer invocation")]
    fn rejects_changed_receiver_type() {
        replay(
            [2, 3],
            "Integer(IntegerType{kind:Fixed(Bits(16)),sign:Signed})",
            false,
        )
        .finish();
    }

    #[test]
    #[should_panic(expected = "argument census outside stage")]
    fn rejects_argument_inventory_after_visit() {
        replay([2, 3], HALFWORD, true).finish();
    }

    #[test]
    #[should_panic(expected = "incomplete checked argument table")]
    fn rejects_omitted_argument() {
        super::Arguments::parse("2 2 13404,6,14218,1,2,2,3,leaf,u16;");
    }

    #[test]
    #[should_panic(expected = "duplicate checked argument slot")]
    fn rejects_duplicate_in_place_of_second_argument() {
        super::Arguments::parse(
            "2 2 13404,6,14218,1,2,2,3,leaf,u16;13404,6,14218,1,2,2,3,leaf,u16;",
        );
    }

    #[test]
    fn requires_the_entry_comparison_for_a_nested_target() {
        use super::super::Site;
        let anchor = super::Anchor::parse("2:1:CompareI64Immediate{immediate:Unsigned(1)}");
        let copy = |id, destination| Site {
            id,
            operations: "6,".into(),
            reads: vec![14],
            writes: vec![destination],
            kind: "CopyI64".into(),
        };
        let mut body = [
            copy(63, 183),
            copy(64, 184),
            Site {
                id: 65,
                operations: "6,".into(),
                reads: vec![184],
                writes: vec![],
                kind: "CompareI64Immediate{immediate:Unsigned(1)}".into(),
            },
        ];
        assert!(anchor.identifies(&body, 1, 184));
        assert!(!super::Anchor::Nested.identifies(&body, 1, 184));
        assert!(!anchor.identifies(&body, 0, 183));
        body[2].reads[0] = 183;
        assert!(!anchor.identifies(&body, 1, 184));
        body[2].reads[0] = 184;
        body[2].kind = "CompareI64Immediate{immediate:Unsigned(0)}".into();
        assert!(!anchor.identifies(&body, 1, 184));
    }
}
