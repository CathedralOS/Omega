//! Reconcile the independent visit-time call and contract rosters with
//! the operand census. A match binds an instruction, not a caller range.
use std::fmt::Write;

#[derive(Default)]
pub(super) struct Visits {
    pending: Vec<Visit>,
    complete: usize,
    bound: usize,
    bypassed: usize,
    bypassed_calls: usize,
}

struct Visit {
    serial: usize,
    machine: u64,
    calls: Vec<Call>,
    contracts: Vec<(u32, String)>,
    sealed: bool,
}

struct Call {
    terminator: bool,
    block: u32,
    operations: Vec<u64>,
    instruction: u32,
    opcode: String,
    reads: String,
    writes: String,
    operands: Vec<(usize, u32)>,
    declarations: String,
    references: String,
}

fn target(opcode: &str) -> Option<&str> {
    let (kind, target) = opcode.split_once("{target:")?;
    match kind {
        "CallAggregate" | "CallScalar" | "CallUnit" | "TailCall" | "InvokeNoNormal" => {
            target.strip_suffix('}')
        }
        _ => None,
    }
}

fn positive(number: &str) -> u64 {
    number.parse::<std::num::NonZeroU64>().unwrap().get()
}

// Selection drops the indirect callee's ValueId. Only its callable
// contract can be compared here. The runtime target remains unproved.
fn selected_target(native: &str) -> String {
    if let Some(machine) = native.strip_prefix("Machine(MachineId(") {
        let number = positive(machine.strip_suffix("))").unwrap());
        return format!("Machine(MachineId({number}))");
    }
    let (callee, contract) = native
        .strip_prefix("Callable { callee: ValueId(")
        .unwrap()
        .strip_suffix(") }")
        .unwrap()
        .split_once("), contract: CallableContractId(")
        .unwrap();
    positive(callee);
    format!(
        "Callable{{contract:CallableContractId({})}}",
        positive(contract)
    )
}

fn ids<'text>(list: &'text str, prefix: &'text str) -> impl Iterator<Item = u64> + 'text {
    list.split(", ")
        .filter(move |_| !list.is_empty())
        .map(move |token| {
            positive(
                token
                    .strip_prefix(prefix)
                    .unwrap()
                    .strip_suffix(')')
                    .unwrap(),
            )
        })
}

fn references(provenance: &str) -> (Vec<u64>, String) {
    let (operations, rest) = provenance
        .strip_prefix("SelectedInstructionProvenanceData { operations: [")
        .unwrap()
        .split_once("], values: [")
        .unwrap();
    let (values, rest) = rest.split_once("], edges: [").unwrap();
    let (edges, rest) = rest.split_once("], obligations: [").unwrap();
    let (obligations, work) = rest.split_once("], work: [").unwrap();
    ids(edges, "EdgeId(").for_each(drop);
    assert!(!work.strip_suffix("] }").unwrap().contains([']', '[']));
    let mut result = String::new();
    for value in ids(values, "ValueId(") {
        write!(result, "v{value},").unwrap();
    }
    for obligation in ids(obligations, "ObligationId(") {
        write!(result, "o{obligation},").unwrap();
    }
    (ids(operations, "OperationId(").collect(), result)
}

fn terminator(opcode: &str, location: &str) -> bool {
    let (kind, _) = opcode.split_once('{').unwrap();
    if location == "body" {
        assert!(matches!(kind, "CallAggregate" | "CallScalar" | "CallUnit"));
        return false;
    }
    let (site, number) = location.split_once(':').unwrap();
    positive(number);
    assert!(matches!(
        (kind, site),
        ("TailCall", "tail") | ("InvokeNoNormal", "invoke" | "operation")
    ));
    true
}

impl Call {
    fn new(block: u32, instruction: u32, location: &str, fields: &[&str]) -> Self {
        let [kind, raw, _, _, _, provenance, declarations] = fields else {
            panic!("malformed visit call")
        };
        let opcode = kind.replace(' ', "");
        assert!(target(&opcode).is_some(), "invalid visit call target");
        let mut reads = String::new();
        let mut writes = String::new();
        let mut operands = Vec::new();
        let body = raw.strip_prefix('[').unwrap().strip_suffix(']').unwrap();
        if !body.is_empty() {
            for operand in body
                .strip_prefix("SelectedOperand { ")
                .unwrap()
                .split(", SelectedOperand { ")
            {
                let (ordinal, register) = operand
                    .strip_prefix("operand: ")
                    .unwrap()
                    .split_once(", virtual_register: VirtualRegisterId(")
                    .unwrap();
                assert_eq!(
                    ordinal.parse::<usize>().unwrap(),
                    operands.len(),
                    "wrong call operand ordinal"
                );
                let (number, details) = register.split_once("), access: ").unwrap();
                let register = number.parse::<usize>().unwrap();
                let (access, rest) = details.split_once(", class: RegisterClassId(").unwrap();
                let (class, constraints) = rest.split_once("), fixed_view: ").unwrap();
                let (_, flags) = constraints.split_once(", tied_to: ").unwrap();
                let (_, early) = flags.split_once(", early_clobber: ").unwrap();
                assert!(matches!(early, "true }" | "false }"));
                operands.push((register, class.parse().unwrap()));
                match access {
                    "Use" => write!(reads, "{register},").unwrap(),
                    "Def" => write!(writes, "{register},").unwrap(),
                    "UseDef" => {
                        write!(reads, "{register},").unwrap();
                        write!(writes, "{register},").unwrap();
                    }
                    _ => panic!("unknown call access"),
                }
            }
        }
        let (operations, references) = references(provenance);
        Self {
            terminator: terminator(&opcode, location),
            block,
            operations,
            instruction,
            opcode,
            reads,
            writes,
            operands,
            references,
            declarations: declarations.replace(' ', ""),
        }
    }

    fn check(&self, opcode: &str, reads: &str, writes: &str, registers: &[&str]) {
        assert_eq!(opcode, self.opcode, "wrong call opcode");
        assert_eq!(reads, self.reads, "wrong call inputs");
        assert_eq!(writes, self.writes, "wrong call outputs");
        let mut expected = String::from("[");
        for (position, &(register, class)) in self.operands.iter().enumerate() {
            let mut fields = registers[register].split('~');
            assert_eq!(fields.next().unwrap().parse::<usize>().unwrap(), register);
            assert_eq!(fields.next().unwrap().parse::<u32>().unwrap(), class);
            let scalar = fields.next().unwrap();
            let origin = fields.next().unwrap();
            let definition = fields.next().unwrap();
            let fixed = fields.next().unwrap();
            if position != 0 {
                expected.push(',');
            }
            write!(expected, "Some(VirtualRegister{{id:VirtualRegisterId({register}),scalar_type:{scalar},class:RegisterClassId({class}),origin:{origin},definition_site:{definition},entry_fixed_view:{fixed}}})").unwrap();
        }
        expected.push(']');
        assert_eq!(self.declarations, expected, "wrong call declarations");
    }
}

impl Visits {
    pub(super) fn record(&mut self, line: &str) {
        let mut fields = line.split('\t');
        let mut header = fields.next().unwrap().split(' ');
        let tag = header.next().unwrap();
        let serial = header.next().unwrap().parse::<usize>().unwrap();
        let machine = header.next().unwrap().parse::<u64>().unwrap();
        let index = self
            .pending
            .iter()
            .position(|visit| visit.serial == serial)
            .unwrap_or_else(|| {
                self.pending.push(Visit {
                    serial,
                    machine,
                    calls: Vec::new(),
                    contracts: Vec::new(),
                    sealed: false,
                });
                self.pending.len() - 1
            });
        let visit = &mut self.pending[index];
        assert_eq!(machine, visit.machine, "wrong visit machine");
        assert!(!visit.sealed, "call row after summary");
        let first = header.next().unwrap().parse::<usize>().unwrap();
        let second = header.next().unwrap().parse::<u32>().unwrap();
        match tag {
            "DAGVISITCALL1" => {
                // The block is a selected block ID, not a block ordinal.
                let location = header.next().unwrap();
                visit.calls.push(Call::new(
                    first.try_into().unwrap(),
                    second,
                    location,
                    &fields.collect::<Vec<_>>(),
                ));
            }
            "DAGVISITCONTRACT1" => {
                assert_eq!(first, visit.contracts.len(), "wrong contract index");
                let parts = fields.collect::<Vec<_>>();
                assert_eq!(parts.len(), 8);
                visit.contracts.push((second, selected_target(parts[3])));
            }
            "DAGVISIT1" => {
                assert!(fields.next().is_none());
                assert_eq!(first, visit.calls.len(), "wrong visit call count");
                assert_eq!(
                    second as usize,
                    visit.contracts.len(),
                    "wrong contract count"
                );
                assert_eq!(first, second as usize, "unpaired call");
                visit.contracts.sort_unstable_by_key(|row| row.0);
                assert!(
                    visit
                        .contracts
                        .windows(2)
                        .all(|pair| pair[0].0 != pair[1].0),
                    "duplicate contract"
                );
                for call in &visit.calls {
                    let contract = visit
                        .contracts
                        .binary_search_by_key(&call.instruction, |row| row.0)
                        .expect("wrong contract instruction");
                    let callee = &visit.contracts[contract].1;
                    assert_eq!(
                        target(&call.opcode),
                        Some(callee.as_str()),
                        "wrong call target"
                    );
                }
                visit.sealed = true;
            }
            _ => panic!("unknown visit record"),
        }
        assert!(header.next().is_none());
    }

    pub(super) fn bind(&mut self, serial: usize, machine: u64, sites: &str, bindings: &str) {
        let index = self
            .pending
            .iter()
            .position(|visit| visit.serial == serial)
            .expect("missing visit roster");
        let visit = self.pending.swap_remove(index);
        assert!(
            visit.sealed && machine == visit.machine,
            "unsealed or foreign visit"
        );
        self.complete += 1;
        let bypass = bindings == "!!";
        let mut sections = bindings.split('!');
        let registers = sections
            .next()
            .unwrap()
            .split_terminator(';')
            .collect::<Vec<_>>();
        let mut rows = sections.next().unwrap().split_terminator(';');
        assert!(sections.next().is_some(), "missing successor section");
        let mut roster = Vec::new();
        let mut blocks = Vec::new();
        let mut current = None;
        let mut reason = None;
        let mut calls = visit.calls.iter().peekable();
        for site in sites.split_terminator(',') {
            let kind = site.as_bytes()[0];
            assert!(
                kind == b't' || bypass == matches!(kind, b'u' | b'n'),
                "inconsistent bypass"
            );
            if bypass && kind != b't' {
                assert_eq!(*reason.get_or_insert(kind), kind, "mixed bypass reasons");
            }
            let mut parts = site[1..].split('.');
            let instruction = parts.next().unwrap().parse::<u32>().unwrap();
            roster.push(instruction);
            let call = calls.next_if(|call| call.instruction == instruction);
            if let Some(call) = call {
                assert_eq!(call.terminator, kind == b't', "wrong terminator");
                assert!(matches!(kind, b't' | b'b' | b's' | b'u' | b'n'));
                assert!(
                    parts.map(positive).eq(call.operations.iter().copied()),
                    "wrong call operations"
                );
                if let Some(block) = current {
                    assert_eq!(call.block, block, "inconsistent block");
                } else {
                    current = Some(call.block);
                    blocks.push(call.block);
                }
            }
            if kind == b't' {
                current = None;
            }
            if !bypass {
                let mut fields = rows.next().expect("missing operand row").split('~');
                let opcode = fields.next().unwrap();
                let reads = fields.next().unwrap();
                let writes = fields.next().unwrap();
                let references = fields.next().unwrap();
                assert!(fields.next().is_none());
                if let Some(call) = call {
                    assert_eq!(
                        call.references, references,
                        "wrong call values or obligations"
                    );
                    call.check(opcode, reads, writes, &registers);
                } else {
                    assert!(
                        ![
                            "CallAggregate",
                            "CallScalar",
                            "CallUnit",
                            "TailCall",
                            "InvokeNoNormal"
                        ]
                        .iter()
                        .any(|kind| opcode.starts_with(kind)),
                        "missing visit call"
                    );
                }
            }
        }
        assert!(calls.next().is_none(), "incomplete call bindings");
        assert!(rows.next().is_none(), "extra operands");
        roster.sort_unstable();
        blocks.sort_unstable();
        assert!(
            roster.windows(2).all(|pair| pair[0] != pair[1]),
            "duplicate instruction"
        );
        assert!(
            blocks.windows(2).all(|pair| pair[0] != pair[1]),
            "reused call block"
        );
        if bypass {
            self.bypassed += 1;
            self.bypassed_calls += visit.calls.len();
        } else {
            self.bound += visit.calls.len();
        }
    }

    pub(super) fn finish(self) {
        assert!(self.complete != 0, "missing visit inventory");
        assert!(self.pending.is_empty(), "orphan visit evidence");
        eprintln!(
            "DAG call bindings visits={} bound={} bypassed_visits={} bypassed_calls={}",
            self.complete, self.bound, self.bypassed, self.bypassed_calls
        );
    }
}

#[cfg(test)]
mod tests {
    use super::Visits;

    const CALL: &str = "DAGVISITCALL1 7 5 12 88 body\tCallUnit { target: Machine(MachineId(2)) }\t[SelectedOperand { operand: 0, virtual_register: VirtualRegisterId(0), access: Use, class: RegisterClassId(0), fixed_view: Some(RegisterViewId(0)), tied_to: None, early_clobber: false }]\t[]\t[]\t[]\tSelectedInstructionProvenanceData { operations: [OperationId(7)], values: [ValueId(8)], edges: [], obligations: [ObligationId(3)], work: [] }\t[Some(VirtualRegister { id: VirtualRegisterId(0), scalar_type: u32, class: RegisterClassId(0), origin: ActivationOwner, definition_site: None, entry_fixed_view: None })]";
    const CONTRACT: &str = "DAGVISITCONTRACT1 7 5 0 88\tOperation(OperationId(7))\t[]\tauthored\tMachine(MachineId(2))\t[]\t[]\t[]\tNone";
    const SUMMARY: &str = "DAGVISIT1 7 5 1 1";
    const INPUT: &str = "0~0~u32~ActivationOwner~None~None~;1~0~u32~ActivationOwner~None~None~;!CallUnit{target:Machine(MachineId(2))}~0,~~v8,o3,;~~~;!";

    #[test]
    fn verify_visit_occurrence_before_binding_arguments() {
        let read = |call: &str, contract: &str, input: &str| {
            let mut visits = Visits::default();
            visits.record(call);
            visits.record("DAGVISIT1 4 5 0 0");
            visits.record(contract);
            visits.bind(4, 5, "t2,", "!!");
            visits.record(SUMMARY);
            visits.bind(7, 5, "b88.7,t92,", input);
            assert_eq!(visits.bound, 1);
            assert_eq!(visits.bypassed, 1);
            visits.finish();
        };
        read(CALL, CONTRACT, INPUT);
        for changed in [
            INPUT.replace("~0,~~", "~1,~~"),
            INPUT.replace("u32", "i32"),
            INPUT.replace("o3,", ""),
            INPUT.replace("o3,;", "o3,~;"),
            INPUT.replace("o3,;", "o3,v8,;"),
            INPUT.replace("v8,", "v9,"),
            INPUT.replace("CallUnit", "CallScalar"),
            INPUT.replace("MachineId(2)", "MachineId(3)"),
        ] {
            assert!(std::panic::catch_unwind(|| read(CALL, CONTRACT, &changed)).is_err());
        }
        for changed in [
            CALL.replace("access: Use", "access: Def"),
            CALL.replace("operand: 0", "operand: 37"),
            CALL.replace("body", "nonsense"),
            CALL.replace("5 12 88", "5 4294967296 88"),
            CALL.replace("body", "tail:3"),
            CALL.replace(
                "operations: [OperationId(7)]",
                "operations: [OperationId(7)], operations: [OperationId(99)]",
            ),
            CALL.replace("Some(VirtualRegister {", "None, Some(VirtualRegister {"),
            CALL.replace("ClassId(0)", "ClassId(1)"),
            CALL.replace("CALL1 7", "CALL1 8"),
            CALL.replace("ActivationOwner", "Scratch"),
            CALL.replace("OperationId(7)", "OperationId(6)"),
        ] {
            assert!(std::panic::catch_unwind(|| read(&changed, CONTRACT, INPUT)).is_err());
        }
        for changed in [
            CONTRACT.replace("0 88", "0 89"),
            CONTRACT.replace("5 0 88", "5 1 88"),
            CONTRACT.replace("MachineId(2)", "MachineId(3)"),
        ] {
            assert!(std::panic::catch_unwind(|| read(CALL, &changed, INPUT)).is_err());
        }
    }

    #[test]
    #[should_panic(expected = "wrong contract count")]
    fn an_absent_contract_cannot_be_inferred_from_a_call() {
        let mut visits = Visits::default();
        visits.record(CALL);
        visits.record(SUMMARY);
    }

    #[test]
    fn indirect_contract_projects_only_the_selected_target() {
        let direct = "Machine(MachineId(2))";
        let selected = "Callable { contract: CallableContractId(9) }";
        let native = "Callable { callee: ValueId(6), contract: CallableContractId(9) }";
        let read = |target: &str| {
            let mut visits = Visits::default();
            visits.record(&CALL.replace(direct, selected));
            visits.record(&CONTRACT.replace(direct, target));
            visits.record(SUMMARY);
            visits.bind(
                7,
                5,
                "b88.7,t92,",
                &INPUT.replace(direct, &selected.replace(' ', "")),
            );
            visits.finish();
        };
        read(native);
        for changed in [
            native.replace("(9)", "(8)"),
            native.replace("(6)", "(0)"),
            selected.to_owned(),
        ] {
            assert!(std::panic::catch_unwind(|| read(&changed)).is_err());
        }
    }

    #[test]
    fn a_bypass_has_no_operand_credit_and_still_needs_site_operations() {
        let read = |sites: &str, input: &str| {
            let mut visits = Visits::default();
            visits.record(CALL);
            visits.record(CONTRACT);
            visits.record(SUMMARY);
            visits.bind(7, 5, sites, input);
            visits
        };
        let bypass = read("u88.7,t92,", "!!");
        assert_eq!((bypass.bound, bypass.bypassed_calls), (0, 1));
        bypass.finish();
        for (sites, input) in [
            ("b88.7,t92,", "!!"),
            ("u88.6,t92,", "!!"),
            ("u88.7,n90,t92,", "!!"),
            ("b88.7,t92,", &INPUT.replace(";~~~;", ";CallUnit~~~;")),
            ("b88.7,t88,", INPUT),
            ("t88.7,t92,", INPUT),
            ("b88,t92,", &INPUT.replace("~v8,", "~7,v8,")),
        ] {
            assert!(std::panic::catch_unwind(|| read(sites, input)).is_err());
        }
    }

    #[test]
    #[should_panic(expected = "unsealed or foreign visit")]
    fn require_visit_summary() {
        let mut visits = Visits::default();
        visits.record(CALL);
        visits.record(CONTRACT);
        visits.bind(7, 5, "b88.7,t92,", INPUT);
    }
}
