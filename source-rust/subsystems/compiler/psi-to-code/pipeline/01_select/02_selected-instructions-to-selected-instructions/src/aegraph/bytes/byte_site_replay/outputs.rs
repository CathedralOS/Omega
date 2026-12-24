// Support for `byte_site_replay`: compares final published call operands
// (`DAGFINAL1`) against the last visit of each selected function, preserving
// origin-label changes even when both writers produce identical words.
use super::{
    FinalGaps, Plan, TARGETS,
    bindings::{CallSource, Definition, Input},
    visits::{ScalarInput, ScalarOrigin, Visits},
};
use std::{path::Path, sync::Arc};

#[derive(Default)]
pub(super) struct Audit {
    pub(super) image: Option<(Arc<Path>, Vec<super::bindings::image::Quote>)>, // Mach-O path + collected quotes
    pub(super) strict: bool,
    pub(super) expansions: super::bindings::expansions::Audit,
    pub(super) borrows: super::retained::Borrows,
    pending: Vec<Frame>, // Active output functions awaiting closing `DAGABI1`
    pub(super) incoming: super::bindings::incoming::Incoming,
    visits: Vec<Observation>,  // Per-visit operand snapshots
    outputs: Vec<Observation>, // Final published operand snapshots
}

struct Frame {
    serial: usize,
    machine: u64,
    sites: Arc<str>,
    operands: Option<Arc<str>>, // Populated by `DAGFINAL1` before any `DAGCALL1`/`DAGCONTRACT1`
    calls: Visits,
}

struct Observation {
    serial: usize,
    machine: u64,
    target: usize,
    values: Vec<Value>,
    pointers: Vec<super::bindings::Pointer>,
}

struct Value {
    source: Option<CallSource>, // Populated only in `strict` mode
    origin: ScalarOrigin,
    literal: Option<u64>,
    crossed: bool, // True when the literal crossed a block boundary via copies
}

fn values(input: &Input, scalars: &[ScalarInput], stream: &str, strict: bool) -> Vec<Value> {
    let declarations = (strict && !scalars.is_empty()).then(|| {
        stream
            .split_once('!')
            .unwrap()
            .0
            .split_terminator(';')
            .collect::<Vec<_>>()
    });
    scalars
        .iter()
        .map(|scalar| {
            let (source, literal) = if let Some(rows) = &declarations {
                let (source, crossed) = input.call_source(scalar, rows);
                let literal = match source.definition {
                    Definition::Literal(word) => Some((word, crossed)),
                    Definition::Parameter { .. } | Definition::Result { .. } => None,
                };
                (Some(source), literal)
            } else {
                (None, input.call_literal(scalar))
            };
            Value {
                source,
                origin: scalar.origin,
                literal: literal.map(|(word, _)| word),
                crossed: literal.is_some_and(|(_, crossed)| crossed),
            }
        })
        .collect()
}

fn plan(plans: &[Plan], serial: usize) -> &Plan {
    plans
        .iter()
        .rev()
        .find(|plan| plan.serial == serial)
        .expect("missing output stage")
}

impl Audit {
    pub(super) fn sources(&self) -> impl Iterator<Item = (u64, &CallSource)> {
        self.visits.iter().chain(&self.outputs).flat_map(|row| {
            row.values.iter().map(|value| {
                (
                    row.machine,
                    value.source.as_ref().expect("missing scalar definition"),
                )
            })
        })
    }

    pub(super) fn start(&mut self, serial: usize, machine: u64, sites: &str, plans: &[Plan]) {
        if plan(plans, serial).owner != serial {
            let mut calls = Visits::output();
            calls.strict = self.strict;
            self.pending.push(Frame {
                serial,
                machine,
                sites: Arc::from(sites),
                operands: None,
                calls,
            });
        }
    }

    pub(super) fn record(&mut self, line: &str, plans: &[Plan]) {
        let mut fields = line.splitn(4, ' ');
        let kind = fields.next().unwrap();
        let serial = fields.next().unwrap().parse().unwrap();
        let machine = fields.next().unwrap().parse().unwrap();
        let stage = plan(plans, serial);
        if stage.owner == serial {
            if kind == "DAGABI1" && TARGETS[stage.target] == "X86_64" {
                self.incoming
                    .declare(serial, machine, fields.next().unwrap());
            }
            assert!(!kind.starts_with("DAGFINAL"), "final evidence on input");
            return;
        }
        let index = self
            .pending
            .iter()
            .position(|frame| (frame.serial, frame.machine) == (serial, machine))
            .expect("no active output function");
        let frame = &mut self.pending[index];
        let tail = fields.next().unwrap();
        match kind {
            "DAGFINAL1" => {
                assert!(frame.operands.is_none(), "duplicate final operands");
                assert!(
                    !tail.contains(' ') && tail != "!!",
                    "invalid final operands"
                );
                frame.operands = Some(Arc::from(tail));
            }
            "DAGCALL1" | "DAGCONTRACT1" => {
                assert!(frame.operands.is_some(), "missing final operands");
                frame.calls.record(&line.replacen("DAG", "DAGVISIT", 1));
            }
            "DAGABI1" => {
                let mut frame = self.pending.swap_remove(index);
                let operands = frame.operands.expect("missing final operands");
                let (counts, _) = tail.split_once('\t').unwrap();
                frame
                    .calls
                    .record(&format!("DAGVISIT1 {serial} {machine} {counts}"));
                let scalars = frame.calls.bind(
                    serial,
                    machine,
                    TARGETS[stage.target],
                    &frame.sites,
                    &operands,
                );
                let input = Input::new(serial, 0, &frame.sites, &operands);
                input.check_scalar_inputs(&scalars);
                if let Some((_, quotes)) = &mut self.image {
                    input.quotes(machine, &operands, quotes);
                }
                if TARGETS[stage.target] == "X86_64" {
                    self.expansions.record(machine, &input, &operands);
                    if let Some(arguments) = &plan(plans, stage.owner).arguments {
                        arguments.published(machine, &input, &operands);
                    }
                    self.incoming
                        .check(stage.owner, machine, &input, &operands, Some(tail));
                    frame.calls.match_incoming(stage.owner, &mut self.incoming);
                }
                let pointers = frame.calls.verify_stack(
                    &input,
                    &operands,
                    Some(((stage.owner, machine, tail), &mut self.borrows)),
                );
                self.outputs.push(Observation {
                    serial,
                    machine,
                    target: stage.target,
                    pointers,
                    values: values(&input, &scalars, &operands, self.strict),
                });
            }
            _ => panic!("unsupported final record"),
        }
    }

    pub(super) fn visit(&mut self, serial: usize, machine: u64, target: usize) {
        self.visits.push(Observation {
            serial,
            machine,
            target,
            pointers: Vec::new(),
            values: Vec::new(),
        });
    }

    pub(super) fn inputs(
        &mut self,
        input: &Input,
        scalars: &[ScalarInput],
        stream: &str,
        pointers: Vec<super::bindings::Pointer>,
    ) {
        let visit = self.visits.last_mut().unwrap();
        assert_eq!(visit.serial, input.serial);
        if TARGETS[visit.target] == "X86_64" {
            self.expansions.record(visit.machine, input, stream);
        }
        visit.pointers = pointers;
        visit.values = values(input, scalars, stream, self.strict);
    }

    pub(super) fn finish(mut self, plans: &[Plan]) -> FinalGaps {
        assert!(self.pending.is_empty(), "unclosed output function");
        self.incoming.finish();
        let mut by_target: [Totals; TARGETS.len()] = Default::default();
        self.outputs
            .sort_unstable_by_key(|row| (row.serial, row.machine));
        let mut outputs = self.outputs.as_slice();
        // Different targets may finish in reverse order. The main
        // inventory groups plans by owner, outputs by completion serial.
        let mut stages = plans
            .iter()
            .filter(|stage| stage.owner != stage.serial)
            .collect::<Vec<_>>();
        stages.sort_unstable_by_key(|stage| stage.serial);
        for output in stages {
            let totals = &mut by_target[output.target];
            let count = output.functions;
            let (group, rest) = outputs.split_at(count);
            outputs = rest;
            let mut visits = self
                .visits
                .iter()
                .filter(|visit| {
                    visit.target == output.target
                        && output.owner < visit.serial
                        && visit.serial < output.serial
                })
                .collect::<Vec<_>>();
            visits.sort_unstable_by_key(|visit| (visit.machine, visit.serial));
            for row in group {
                assert_eq!(row.serial, output.serial);
                let end = visits.partition_point(|visit| visit.machine <= row.machine);
                let prior = visits[..end]
                    .last()
                    .filter(|visit| visit.machine == row.machine);
                assert_eq!(
                    prior.map_or(&[][..], |visit| visit.pointers.as_slice()),
                    row.pointers,
                    "changed outgoing pointer places"
                );
                let before = prior.map_or(&[][..], |visit| visit.values.as_slice());
                assert_eq!(before.len(), row.values.len(), "changed scalar input count");
                for (slot, (original, retained)) in before.iter().zip(&row.values).enumerate() {
                    if original.literal.is_some() && retained.literal.is_none() {
                        eprintln!(
                            "DAG final lost literal stage={} machine={} scalar={slot} visit_word={:?}",
                            output.serial, row.machine, original.literal
                        );
                    }
                    if retained.origin != ScalarOrigin::Matching {
                        eprintln!(
                            "DAG final changed origin stage={} machine={} scalar={slot} origin={:?} visit_word={:?} final_word={:?}",
                            output.serial,
                            row.machine,
                            retained.origin,
                            original.literal,
                            retained.literal
                        );
                    }
                    totals.compare(original, retained);
                }
                totals.functions += 1;
            }
        }
        assert!(outputs.is_empty(), "extra final observations");
        let mut gaps = FinalGaps::default();
        for (architecture, totals) in TARGETS.into_iter().zip(by_target) {
            if totals.functions == 0 {
                continue;
            }
            let functions = totals.functions;
            eprintln!(
                "DAG final operands {architecture} functions={functions} scalar_registers={} literal_pairs={} crossing_at_visit={} local_to_crossing={} missing_literals={} changed_origins={} different_ids={} transports={} scratch={} changed_equal_literals={} changed_unresolved={}",
                totals.checked,
                totals.literals,
                totals.crossing_at_visit,
                totals.local_to_crossing,
                totals.missing,
                totals.changed,
                totals.changed - totals.transports - totals.scratch,
                totals.transports,
                totals.scratch,
                totals.shared,
                totals.changed - totals.shared
            );
            // Equal words never authorize a change of origin. Defer the
            // separate strict identity assertion until after the cost reports.
            gaps.changed_origins += totals.changed;
            gaps.missing_literals += totals.missing;
        }
        gaps
    }
}

#[derive(Default)]
struct Totals {
    functions: usize,
    checked: usize,
    literals: usize,
    crossing_at_visit: usize,
    local_to_crossing: usize,
    missing: usize,
    changed: usize,
    transports: usize,
    scratch: usize,
    shared: usize,
}

impl Totals {
    fn compare(&mut self, original: &Value, retained: &Value) {
        assert_eq!(
            original.source.as_ref().map(|source| &source.definition),
            retained.source.as_ref().map(|source| &source.definition),
            "changed scalar reaching definition"
        );
        self.checked += 1;
        let changed = retained.origin != ScalarOrigin::Matching;
        self.changed += usize::from(changed);
        self.transports += usize::from(matches!(retained.origin, ScalarOrigin::Transport { .. }));
        self.scratch += usize::from(matches!(retained.origin, ScalarOrigin::Scratch { .. }));
        if let Some(before) = original.literal {
            let Some(after) = retained.literal else {
                self.missing += 1;
                return;
            };
            assert_eq!(before, after, "changed final scalar constant");
            self.literals += 1;
            self.crossing_at_visit += usize::from(original.crossed);
            self.local_to_crossing += usize::from(!original.crossed && retained.crossed);
            self.shared += usize::from(changed);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stage(serial: usize, owner: usize, target: usize) -> Plan {
        Plan {
            serial,
            owner,
            target,
            functions: 1,
            instructions: 2,
            arguments: None,
        }
    }

    #[test]
    fn different_architectures_can_finish_in_reverse_order() {
        let plans = [
            stage(0, 0, 1),
            stage(5, 0, 1),
            stage(1, 1, 0),
            stage(4, 1, 0),
        ];
        let mut audit = Audit::default();
        audit.visit(2, 7, 1);
        audit.visit(3, 9, 0);
        for (serial, machine) in [(4, 9), (5, 7)] {
            audit.start(serial, machine, "i0,t1,", &plans);
            audit.record(&format!("DAGFINAL1 {serial} {machine} !~~~;~~~;!"), &plans);
            audit.record(
                &format!("DAGABI1 {serial} {machine} 0 0\tSome([])\tSome([])"),
                &plans,
            );
        }
        assert_eq!(audit.finish(&plans), FinalGaps::default());
    }

    #[test]
    fn a_copy_label_cannot_hide_a_different_call_argument() {
        let stream = concat!(
            "0~0~i32~InstructionResult{instruction:SelectedInstructionId(0),source_value:ValueId(1)}~Some(Node0)~None~;",
            "1~0~i32~InstructionResult{instruction:SelectedInstructionId(1),source_value:ValueId(4)}~Some(Node1)~None~;",
            "2~0~i32~InstructionResult{instruction:SelectedInstructionId(2),source_value:ValueId(4)}~Some(Node1)~None~;",
            "3~0~i32~InstructionResult{instruction:SelectedInstructionId(3),source_value:ValueId(4)}~Some(Node1)~None~;!",
            "MaterializeI64{value:Unsigned(64)}~~0,~v1,;CallScalar{target:Machine(MachineId(84))}~0,~1,~v1,v4,;",
            "CopyI64~1,~2,~v4,;CopyI64~2,~3,~v4,;CallUnit~3,~~v4,;~~~;!"
        );
        let observe = |stream: &str| {
            let input = Input::new(1, 0, "i0.1,i1.2,i2,i3,i4.3,t5,", stream);
            let scalars = [ScalarInput {
                register: 3,
                producer: 3,
                origin: ScalarOrigin::Matching,
                call: 4,
            }];
            input.check_scalar_inputs(&scalars);
            values(&input, &scalars, stream, true).pop().unwrap()
        };
        let original = observe(stream);
        let compare = |changed: &str| Totals::default().compare(&original, &observe(changed));
        compare(&stream.replace("CopyI64~2,", "CopyI64~1,"));
        for changed in [
            stream.replace("CopyI64~1,", "CopyI64~0,"),
            stream.replace("CopyI64~2,", "CopyI64~0,"),
            stream.replace("CopyI64~1,", "CopyI64~3,"),
            stream.replace("MachineId(84)", "MachineId(85)"),
            format!("{stream}d1,"),
        ] {
            assert!(std::panic::catch_unwind(|| compare(&changed)).is_err());
        }
    }

    #[test]
    fn known_constants_require_word_and_origin_checks() {
        let check = |word, origin| {
            let plans = [stage(0, 0, 1), stage(2, 0, 1)];
            let mut audit = Audit::default();
            audit.visit(1, 7, 1);
            audit.visits[0].values.push(Value {
                source: None,
                origin: ScalarOrigin::Matching,
                literal: Some(3),
                crossed: false,
            });
            audit.outputs.push(Observation {
                serial: 2,
                machine: 7,
                target: 1,
                pointers: Vec::new(),
                values: vec![Value {
                    source: None,
                    origin,
                    literal: word,
                    crossed: false,
                }],
            });
            audit.finish(&plans)
        };
        let origins = [
            ScalarOrigin::Matching,
            ScalarOrigin::Different {
                expected: 1,
                actual: 2,
            },
            ScalarOrigin::Transport { expected: 1 },
            ScalarOrigin::Scratch { expected: 1 },
        ];
        for origin in origins {
            let changed_origins = usize::from(origin != ScalarOrigin::Matching);
            assert_eq!(
                check(Some(3), origin),
                FinalGaps {
                    changed_origins,
                    missing_literals: 0
                }
            );
            assert_eq!(
                check(None, origin),
                FinalGaps {
                    changed_origins,
                    missing_literals: 1
                }
            );
            assert!(std::panic::catch_unwind(|| check(Some(4), origin)).is_err());
        }
    }

    #[test]
    fn an_empty_or_duplicate_snapshot_cannot_fill_a_gap() {
        let plans = [stage(0, 0, 1), stage(1, 0, 1)];
        for lines in [
            ["DAGFINAL1 1 7 !!", ""],
            ["DAGFINAL1 1 7 !~~~;~~~;!", "DAGFINAL1 1 7 !~~~;~~~;!"],
            ["DAGABI1 1 7 0 0\tSome([])\tSome([])", ""],
            ["DAGFINAL1 0 7 !~~~;~~~;!", ""],
            ["DAGFINAL1 1 8 !~~~;~~~;!", ""],
        ] {
            assert!(
                std::panic::catch_unwind(|| {
                    let mut audit = Audit::default();
                    audit.start(1, 7, "i0,t1,", &plans);
                    for line in lines.into_iter().filter(|line| !line.is_empty()) {
                        audit.record(line, &plans);
                    }
                })
                .is_err()
            );
        }
    }

    #[test]
    fn final_call_uses_its_own_writer_even_when_ids_change() {
        // At the visit, register 23 copies 3 from register 22. The
        // final writer materializes it directly into another register.
        let read = |word, value, writer| {
            let plans = [stage(0, 0, 1), stage(2, 0, 1)];
            let mut audit = Audit::default();
            let origin = match value {
                0 => format!(
                    "InstructionScratch {{ instruction: SelectedInstructionId({writer}), operand: 0 }}"
                ),
                3 => format!(
                    "AbiTransport {{ instruction: SelectedInstructionId({writer}), place: PlaceId(7), byte_offset: 0 }}"
                ),
                _ => format!(
                    "InstructionResult {{ instruction: SelectedInstructionId({writer}), source_value: ValueId({value}) }}"
                ),
            };
            let placement = "ValuePlacement { locations: [Register { register: Aarch64X(0) }] }";
            let target = "Machine(MachineId(23))";
            audit.visit(1, 7, 1);
            audit.visits[0].values.push(Value {
                source: None,
                origin: ScalarOrigin::Matching,
                literal: Some(3),
                crossed: false,
            });
            audit.start(2, 7, "i19.6,i21.6,t22,", &plans);
            audit.record(&format!("DAGFINAL1 2 7 0~0~u64~{}~None~None~;!MaterializeI64{{value:Unsigned({word})}}~~0,~v1,;CallUnit{{target:{target}}}~0,~~v1,;~~~;!",origin.replace(' ',"")), &plans);
            audit.record(&format!("DAGCALL1 2 7 0 21 body\tCallUnit {{ target: {target} }}\t[SelectedOperand {{ operand: 0, virtual_register: VirtualRegisterId(0), access: Use, class: RegisterClassId(0), fixed_view: Some(RegisterViewId(0)), tied_to: None, early_clobber: false }}]\t[]\t[]\t[]\tSelectedInstructionProvenanceData {{ operations: [OperationId(6)], values: [ValueId(1)], edges: [], obligations: [], work: [] }}\t[Some(VirtualRegister {{ id: VirtualRegisterId(0), scalar_type: u64, class: RegisterClassId(0), origin: {origin}, definition_site: None, entry_fixed_view: None }})]"),&plans);
            audit.record(&format!("DAGCONTRACT1 2 7 0 21\tOperation(OperationId(6))\t[]\tauthored\t{target}\t[Scalar {{ source: AbstractResult {{ value: ValueId(1), scalar_type: u64 }}, placement: {placement} }}]\t[{placement}]\t[]\tNone"), &plans);
            audit.record("DAGABI1 2 7 1 1\tSome([])\tSome([])", &plans);
            audit.finish(&plans)
        };
        assert_eq!(read(3, 1, 19), FinalGaps::default());
        for value in [0, 2, 3] {
            assert_eq!(
                read(3, value, 19),
                FinalGaps {
                    changed_origins: 1,
                    missing_literals: 0
                }
            );
            assert!(std::panic::catch_unwind(|| read(3, value, 18)).is_err());
        }
        for (word, writer) in [(4, 19), (3, 18)] {
            assert!(std::panic::catch_unwind(|| read(word, 1, writer)).is_err());
        }
    }
}
