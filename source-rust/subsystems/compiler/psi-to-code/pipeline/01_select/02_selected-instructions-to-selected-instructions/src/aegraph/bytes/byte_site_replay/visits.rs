// Reconciles visit-time call and contract rosters (`DAGVISIT*`) against the
// operand census in `byte_site_replay`, binding each call to its instruction.
use std::{fmt::Write, sync::Arc};

#[derive(Default)]
pub(super) struct Visits {
    pending: Vec<Visit>,   // Open visits awaiting their `DAGPASS2` binding.
    stack: Vec<StackCall>, // x86-64 stack-passed calls queued for `verify_stack`.
    totals: [BindingTotals; super::TARGETS.len()], // Per-architecture bound vs. bypassed visit counters.
    pub(super) strict: bool, // Rejects indirect calls, stack scalars, and bypassed calls.
    pub(super) compare_registers: bool, // Enables ABI register-view checks on x86-64 as well as AArch64.
    x86_inputs: RegisterInputs,         // Cumulative x86-64 direct-call argument audit counts.
    arm_inputs: RegisterInputs,         // Cumulative AArch64 direct-call argument audit counts.
}

#[derive(Default)]
struct BindingTotals {
    complete: usize,
    bound: usize,
    bypassed: usize,
    bypassed_calls: usize,
}

struct Visit {
    serial: usize,
    machine: u64,
    calls: Vec<Call>,
    contracts: Vec<Contract>,
    sealed: bool,
}

struct Call {
    terminator: bool,
    block: u32,
    operations: Vec<u64>,
    instruction: u32,
    opcode: Arc<str>,
    reads: Arc<str>,
    writes: Arc<str>,
    operands: Vec<(usize, u32)>,
    declarations: Arc<str>,
    references: Arc<str>,
    input_views: Vec<InputView>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ScalarOrigin {
    Matching,
    Different { expected: u64, actual: u64 },
    Transport { expected: u64 },
    Scratch { expected: u64 },
}

impl ScalarOrigin {
    // A reused writer may be a transport or scratch register.
    // Neither can supply an authored source ID.
    pub(super) fn read(origin: &str, expected: u64) -> (u32, Self) {
        let (instruction, identity) = if let Some(result) =
            origin.strip_prefix("InstructionResult{instruction:SelectedInstructionId(")
        {
            let (instruction, value) = result.split_once("),source_value:ValueId(").unwrap();
            let actual = positive(value.strip_suffix(")}").unwrap());
            (
                instruction,
                if actual == expected {
                    Self::Matching
                } else {
                    Self::Different { expected, actual }
                },
            )
        } else if let Some(transport) =
            origin.strip_prefix("AbiTransport{instruction:SelectedInstructionId(")
        {
            let (instruction, place) = transport.split_once("),place:PlaceId(").unwrap();
            let (place, offset) = place.split_once("),byte_offset:").unwrap();
            positive(place);
            offset.strip_suffix('}').unwrap().parse::<u64>().unwrap();
            (instruction, Self::Transport { expected })
        } else {
            let scratch = origin
                .strip_prefix("InstructionScratch{instruction:SelectedInstructionId(")
                .expect("unknown scalar register origin");
            let (instruction, operand) = scratch.split_once("),operand:").unwrap();
            operand.strip_suffix('}').unwrap().parse::<u16>().unwrap();
            (instruction, Self::Scratch { expected })
        };
        (instruction.parse().unwrap(), identity)
    }
}

pub(super) struct ScalarInput {
    pub(super) register: usize,
    pub(super) producer: u32,
    pub(super) origin: ScalarOrigin,
    pub(super) call: usize,
}

struct InputView {
    register: usize,
    fixed: Option<(u32, u32)>,
}

struct StackCall {
    target: Arc<str>,
    position: usize,
    site: Arc<str>,
    arguments: Arc<str>,
    expected: usize,
    pointers: usize,
}

struct Contract {
    site: Arc<str>,
    instruction: u32,
    target: Arc<str>,
    arguments: Arc<str>,
    placements: Arc<str>,
}

#[derive(Default)]
struct RegisterInputs {
    final_snapshot: bool,
    calls: usize,
    checked: usize,
    scalar_registers: usize,
    stack_scalars: usize,
    stack_structural: usize,
    vectors: usize,
    private: usize,
}

// Diagnostic records use Debug lists of nested records.
// Split at top-level commas only. In particular a stacked indirect pointer
// contains its own fields before the enclosing argument location ends.
fn elements(mut text: &str) -> impl Iterator<Item = &str> {
    std::iter::from_fn(move || {
        if text.is_empty() {
            return None;
        }
        let mut depth = 0usize;
        for (offset, byte) in text.bytes().enumerate() {
            match byte {
                b'{' | b'[' | b'(' => depth += 1,
                b'}' | b']' | b')' => depth = depth.checked_sub(1).unwrap(),
                b',' if depth == 0 => {
                    let (value, rest) = text.split_at(offset);
                    text = rest.strip_prefix(", ").unwrap();
                    assert!(!text.is_empty());
                    return Some(value);
                }
                _ => {}
            }
        }
        assert_eq!(depth, 0);
        Some(std::mem::take(&mut text))
    })
}

pub(super) fn list(text: &str) -> impl Iterator<Item = &str> {
    elements(text.strip_prefix('[').unwrap().strip_suffix(']').unwrap())
}

pub(super) fn field<'a>(record: &'a str, name: &str) -> &'a str {
    let (_, fields) = record.split_once(" { ").unwrap();
    let mut values =
        elements(fields.strip_suffix(" }").unwrap()).filter_map(|item| item.strip_prefix(name));
    let value = values.next().expect("missing argument field");
    assert!(values.next().is_none(), "duplicate argument field");
    value
}

// @Volatile: register view IDs must stay in sync with the x86-64 register model's view table.
pub(super) const X86_ARGUMENTS: [(&str, u32); 6] = [
    ("X86Rdi", 24),
    ("X86Rsi", 20),
    ("X86Rdx", 15),
    ("X86Rcx", 10),
    ("X86R8", 36),
    ("X86R9", 40),
];
impl RegisterInputs {
    // SysV integer argument views in ABI order. A different convention,
    // split scalar or stack value needs separate evidence. Count stack
    // slots without crediting them as verified register arguments.
    fn check_x86(
        &mut self,
        call: &Call,
        contract: &Contract,
        registers: &[&str],
        position: usize,
        scalars: &mut Vec<ScalarInput>,
        strict: bool,
    ) {
        let mut inputs = call.input_views.iter();
        let mut placements = list(&contract.placements);
        let mut views = X86_ARGUMENTS.into_iter();
        assert!(contract.target.starts_with("Machine("), "indirect x86 call");
        let mut offset = 0u64;
        self.calls += 1;
        for argument in list(&contract.arguments) {
            let placement = placements.next().expect("missing x86 placement");
            let scalar = argument.starts_with("Scalar { ");
            let destination = if scalar {
                field(argument, "placement: ")
            } else {
                assert!(argument.starts_with("Structural { "));
                field(field(argument, "target: "), "destination: ")
            };
            assert_eq!(destination, placement, "wrong x86 placement");
            let locations = field(placement, "locations: ");
            if scalar {
                assert_eq!(list(locations).count(), 1, "split x86 scalar");
            }
            for location in list(locations) {
                let storage = if location.starts_with("Indirect { ") {
                    assert!(!scalar, "indirect x86 scalar");
                    field(location, "pointer: ")
                } else {
                    location
                };
                if storage.starts_with("Stack { ") {
                    assert!(!strict, "unsupported x86 stack input");
                    assert_eq!(views.len(), 0, "premature x86 stack argument");
                    assert_eq!(
                        field(storage, "stack_byte_offset: "),
                        offset.to_string(),
                        "wrong x86 stack offset"
                    );
                    if scalar {
                        assert_eq!(
                            field(storage, "value_byte_offset: "),
                            "0",
                            "partial stack scalar"
                        );
                        assert!(
                            matches!(field(storage, "byte_size: "), "1" | "2" | "4" | "8"),
                            "unsupported stack scalar size"
                        );
                    }
                    offset += 8;
                    if scalar {
                        self.stack_scalars += 1;
                    } else {
                        self.stack_structural += 1;
                    }
                    continue;
                }
                let register = if location.starts_with("Register { ") {
                    field(location, "register: ")
                } else {
                    assert!(
                        !scalar && location.starts_with("Indirect { "),
                        "unsupported x86 location"
                    );
                    storage
                        .strip_prefix("Register(")
                        .unwrap()
                        .strip_suffix(')')
                        .unwrap()
                };
                let (name, view) = views.next().expect("too many x86 inputs");
                assert_eq!(register, name, "wrong x86 ABI register");
                let input = inputs.next().expect("missing x86 input");
                assert_eq!(input.fixed, Some((0, view)), "wrong x86 argument view");
                self.check_scalar(
                    scalar.then(|| field(argument, "source: ")),
                    input,
                    registers,
                    position,
                    scalars,
                );
                self.checked += 1;
            }
        }
        assert!(
            placements.next().is_none() && inputs.next().is_none(),
            "extra x86 inputs"
        );
    }

    fn check(
        &mut self,
        call: &Call,
        contract: &Contract,
        registers: &[&str],
        position: usize,
        scalars: &mut Vec<ScalarInput>,
    ) {
        let mut arguments = list(&contract.arguments);
        let mut inputs = call.input_views.iter();
        let mut integers = Vec::new();
        let mut vectors = Vec::new();
        self.calls += 1;
        for placement in list(&contract.placements) {
            let argument = arguments.next().expect("missing call argument");
            // A structural source may itself refer to a different placement.
            let destination = if argument.starts_with("Structural { ") {
                field(field(argument, "target: "), "destination: ")
            } else {
                assert!(argument.starts_with("Scalar { "));
                field(argument, "placement: ")
            };
            assert_eq!(placement, destination, "wrong argument placement");
            assert!(placement.starts_with("ValuePlacement { "));
            let locations = field(placement, "locations: ");
            let scalar = argument.starts_with("Scalar { ") && list(locations).count() == 1;
            for location in list(locations) {
                let source = (scalar && location.starts_with("Register { "))
                    .then(|| field(argument, "source: "));
                let register = if location.starts_with("Register { ") {
                    field(location, "register: ")
                } else if location.starts_with("Indirect { ") {
                    let pointer = field(location, "pointer: ");
                    if pointer.starts_with("Stack { ") {
                        continue;
                    }
                    pointer
                        .strip_prefix("Register(")
                        .unwrap()
                        .strip_suffix(')')
                        .unwrap()
                } else {
                    assert!(
                        location.starts_with("Stack { "),
                        "unknown argument location"
                    );
                    continue;
                };
                let (bank, number) = register.strip_suffix(')').unwrap().split_once('(').unwrap();
                let number = number.parse::<u32>().unwrap();
                match bank {
                    // Direct-only calls can extend X0..X7 to X9..X15.
                    "Aarch64X" if matches!(number, 0..=7 | 9..=15) => {
                        integers.push((number, source))
                    }
                    "Aarch64V" if number <= 7 => vectors.push((number, source)),
                    _ => panic!("unknown ARM64 argument register"),
                }
            }
        }
        assert!(arguments.next().is_none(), "missing contract placement");
        // The plan is in parameter order, while call reads are in register
        // order. Require increasing slots within each bank before comparing.
        assert!(
            integers.windows(2).all(|pair| pair[0].0 < pair[1].0),
            "duplicate or reversed integer input"
        );
        assert!(
            vectors.windows(2).all(|pair| pair[0].0 < pair[1].0),
            "duplicate or reversed vector input"
        );
        // X and W alternate. An indirect result pointer in X8 is private.
        for (number, source) in integers {
            let input = inputs.next().expect("missing integer input");
            assert_eq!(
                input.fixed,
                Some((0, 2 * number)),
                "wrong ARM64 argument view"
            );
            self.check_scalar(source, input, registers, position, scalars);
            self.checked += 1;
        }
        // Each vector lane has Q, D and S views. Check the lane and class
        // without assuming the argument's floating-point precision.
        for (number, source) in vectors {
            let input = inputs.next().expect("missing vector input");
            let first = 66 + 3 * number;
            assert!(
                matches!(input.fixed, Some((class, view)) if (2..=4).contains(&class) && view == first + class - 2),
                "wrong ARM64 vector lane"
            );
            self.check_scalar(source, input, registers, position, scalars);
            self.vectors += 1;
        }
        // Selection appends the private X8 result pointer after both
        // argument banks. It is not part of the ordinary X register list.
        if inputs
            .as_slice()
            .first()
            .is_some_and(|input| input.fixed == Some((0, 16)))
        {
            inputs.next();
            self.private += 1;
        }
        // The optional suspension owner is appended after ordinary inputs.
        match inputs.as_slice() {
            [] => {}
            [input] if input.fixed == Some((0, 38)) => self.private += 1,
            _ => panic!("unexpected ARM64 input"),
        }
    }

    // Before the post-visit copy rewrites, a single-register scalar is
    // marshalled into a fresh instruction result. In an inline copy its
    // ValueId is still in the source contract's namespace. The visit reader
    // independently compares the whole register declaration to DAGPASS2.
    fn check_scalar(
        &mut self,
        source: Option<&str>,
        input: &InputView,
        registers: &[&str],
        position: usize,
        scalars: &mut Vec<ScalarInput>,
    ) {
        let Some(source) = source else { return };
        assert!(source.starts_with("AbstractResult { "));
        let expected = field(source, "value: ")
            .strip_prefix("ValueId(")
            .unwrap()
            .strip_suffix(')')
            .unwrap();
        let expected = positive(expected);
        let mut declaration = registers[input.register].split('~').skip(2);
        let scalar = declaration.next().unwrap();
        assert_eq!(
            scalar,
            field(source, "scalar_type: ").replace(' ', ""),
            "wrong call scalar type"
        );
        let origin = declaration.next().unwrap();
        let (producer, origin) = ScalarOrigin::read(origin, expected);
        if !self.final_snapshot {
            assert_eq!(origin, ScalarOrigin::Matching, "wrong call scalar identity");
        }
        scalars.push(ScalarInput {
            origin,
            register: input.register,
            producer,
            call: position,
        });
        self.scalar_registers += 1;
    }
}

pub(super) fn target(opcode: &str) -> Option<&str> {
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
pub(super) fn selected_target(native: &str) -> String {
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

pub(super) fn references(provenance: &str) -> (Vec<u64>, Vec<u64>, String) {
    let (operations, rest) = provenance
        .strip_prefix("SelectedInstructionProvenanceData { operations: [")
        .unwrap()
        .split_once("], values: [")
        .unwrap();
    let (values, rest) = rest.split_once("], edges: [").unwrap();
    let (edges, rest) = rest.split_once("], obligations: [").unwrap();
    let (obligations, work) = rest.split_once("], work: [").unwrap();
    let edges = ids(edges, "EdgeId(").collect();
    assert!(!work.strip_suffix("] }").unwrap().contains([']', '[']));
    let mut result = String::new();
    for value in ids(values, "ValueId(") {
        write!(result, "v{value},").unwrap();
    }
    for obligation in ids(obligations, "ObligationId(") {
        write!(result, "o{obligation},").unwrap();
    }
    (ids(operations, "OperationId(").collect(), edges, result)
}

pub(super) fn terminator(opcode: &str, location: &str) -> bool {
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
        let mut input_views = Vec::new();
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
                let (fixed, flags) = constraints.split_once(", tied_to: ").unwrap();
                let (tie, early) = flags.split_once(", early_clobber: ").unwrap();
                assert!(matches!(early, "true }" | "false }"));
                let class = class.parse().unwrap();
                operands.push((register, class));
                if matches!(access, "Use" | "UseDef") {
                    let fixed = fixed
                        .strip_prefix("Some(RegisterViewId(")
                        .and_then(|value| value.strip_suffix("))"))
                        .and_then(|value| value.parse().ok());
                    input_views.push(InputView {
                        register,
                        fixed: fixed
                            .filter(|_| access == "Use" && tie == "None" && early == "false }")
                            .map(|view| (class, view)),
                    });
                }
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
        let (operations, _, references) = references(provenance);
        Self {
            terminator: terminator(&opcode, location),
            block,
            operations,
            instruction,
            opcode: Arc::from(opcode),
            reads: Arc::from(reads),
            writes: Arc::from(writes),
            operands,
            input_views,
            references: Arc::from(references),
            declarations: Arc::from(declarations.replace(' ', "")),
        }
    }

    fn check(&self, opcode: &str, reads: &str, writes: &str, registers: &[&str]) {
        assert_eq!(opcode, self.opcode.as_ref(), "wrong call opcode");
        assert_eq!(reads, self.reads.as_ref(), "wrong call inputs");
        assert_eq!(writes, self.writes.as_ref(), "wrong call outputs");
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
        assert_eq!(
            self.declarations.as_ref(),
            expected,
            "wrong call declarations"
        );
    }
}

impl Visits {
    pub(super) fn needs_stack(&self) -> bool {
        !self.stack.is_empty()
    }

    pub(super) fn match_incoming(
        &self,
        owner: usize,
        incoming: &mut super::bindings::incoming::Incoming,
    ) {
        for call in &self.stack {
            incoming.call(
                owner,
                &call.target,
                &call.arguments,
                call.expected,
                call.pointers,
            );
        }
    }

    pub(super) fn verify_stack(
        &mut self,
        input: &super::bindings::Input,
        stream: &str,
        mut audit: Option<((usize, u64, &str), &mut super::retained::Borrows)>,
    ) -> Vec<super::bindings::Pointer> {
        let mut pointers = Vec::new();
        for call in self.stack.drain(..) {
            let prior = pointers.len();
            let checked = input.check_stack(
                stream,
                call.position,
                &call.site,
                &call.arguments,
                &mut pointers,
            );
            assert_eq!(
                pointers.len() - prior,
                call.pointers,
                "incomplete structural stack coverage"
            );
            assert_eq!(checked, call.expected, "incomplete scalar stack coverage");
            if let Some((context, borrows)) = &mut audit {
                borrows.record(
                    *context,
                    &call.site,
                    &call.target,
                    &call.arguments,
                    &pointers[prior..],
                );
            }
        }
        pointers
    }

    pub(super) fn output() -> Self {
        let mut result = Self::default();
        result.arm_inputs.final_snapshot = true;
        result.x86_inputs.final_snapshot = true;
        result.compare_registers = true;
        result
    }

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
                visit.contracts.push(Contract {
                    site: Arc::from(parts[0]),
                    instruction: second,
                    target: Arc::from(selected_target(parts[3])),
                    arguments: Arc::from(parts[4]),
                    placements: Arc::from(parts[5]),
                });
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
                visit.contracts.sort_unstable_by_key(|row| row.instruction);
                assert!(
                    visit
                        .contracts
                        .windows(2)
                        .all(|pair| pair[0].instruction != pair[1].instruction),
                    "duplicate contract"
                );
                for call in &visit.calls {
                    let contract = visit
                        .contracts
                        .binary_search_by_key(&call.instruction, |row| row.instruction)
                        .expect("wrong contract instruction");
                    let callee = &visit.contracts[contract].target;
                    assert_eq!(
                        target(&call.opcode),
                        Some(callee.as_ref()),
                        "wrong call target"
                    );
                }
                visit.sealed = true;
            }
            _ => panic!("unknown visit record"),
        }
        assert!(header.next().is_none());
    }

    pub(super) fn bind(
        &mut self,
        serial: usize,
        machine: u64,
        architecture: &str,
        sites: &str,
        bindings: &str,
    ) -> Vec<ScalarInput> {
        assert!(
            self.stack.is_empty(),
            "previous stack calls were not verified"
        );
        let mut scalars = Vec::new();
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
        let bypass = bindings == "!!";
        if self.strict || self.compare_registers {
            assert!(!bypass || visit.calls.is_empty(), "unobserved call inputs");
        }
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
        for (position, site) in sites.split_terminator(',').enumerate() {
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
                assert!(
                    matches!(kind, b't' | b'b' | b's' | b'u' | b'n')
                        || (self.arm_inputs.final_snapshot && kind == b'i')
                );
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
                        call.references.as_ref(),
                        references,
                        "wrong call values or obligations"
                    );
                    call.check(opcode, reads, writes, &registers);
                    if architecture == "Aarch64" || self.strict || self.compare_registers {
                        let index = visit
                            .contracts
                            .binary_search_by_key(&call.instruction, |row| row.instruction)
                            .unwrap();
                        let contract = &visit.contracts[index];
                        if self.strict {
                            assert!(
                                contract.target.starts_with("Machine("),
                                "indirect call inputs"
                            );
                            for argument in list(&contract.arguments)
                                .filter(|item| item.starts_with("Scalar { "))
                            {
                                let mut locations =
                                    list(field(field(argument, "placement: "), "locations: "));
                                assert!(
                                    locations
                                        .next()
                                        .is_some_and(|item| item.starts_with("Register { "))
                                        && locations.next().is_none(),
                                    "unsupported scalar placement"
                                );
                            }
                        }
                        if architecture == "X86_64" {
                            let prior = self.x86_inputs.stack_scalars;
                            let prior_pointers = self.x86_inputs.stack_structural;
                            self.x86_inputs.check_x86(
                                call,
                                contract,
                                &registers,
                                position,
                                &mut scalars,
                                self.strict,
                            );
                            let expected = self.x86_inputs.stack_scalars - prior;
                            let pointers = self.x86_inputs.stack_structural - prior_pointers;
                            if expected > 0 || pointers > 0 {
                                self.stack.push(StackCall {
                                    target: contract.target.clone(),
                                    position,
                                    site: contract.site.clone(),
                                    arguments: contract.arguments.clone(),
                                    expected,
                                    pointers,
                                });
                            }
                        } else if contract.target.starts_with("Machine(") {
                            self.arm_inputs.check(
                                call,
                                contract,
                                &registers,
                                position,
                                &mut scalars,
                            );
                        }
                    }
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
        let totals = &mut self.totals[super::target(architecture)];
        totals.complete += 1;
        if bypass {
            totals.bypassed += 1;
            totals.bypassed_calls += visit.calls.len();
        } else {
            totals.bound += visit.calls.len();
        }
        scalars
    }

    pub(super) fn finish(self) {
        assert!(self.stack.is_empty(), "unchecked stack calls");
        assert!(
            self.totals.iter().any(|totals| totals.complete != 0),
            "missing visit inventory"
        );
        assert!(self.pending.is_empty(), "orphan visit evidence");
        if self.x86_inputs.calls != 0 {
            eprintln!(
                "DAG x86 direct inputs calls={} integer_views={} scalar_registers={} stack_scalars={} stack_structural={}",
                self.x86_inputs.calls,
                self.x86_inputs.checked,
                self.x86_inputs.scalar_registers,
                self.x86_inputs.stack_scalars,
                self.x86_inputs.stack_structural
            );
        }
        if self.arm_inputs.calls != 0 {
            let RegisterInputs {
                calls,
                checked,
                scalar_registers,
                final_snapshot: _,
                stack_scalars: _,
                stack_structural: _,
                vectors,
                private,
            } = self.arm_inputs;
            eprintln!(
                "DAG ARM64 direct inputs calls={calls} integer_views={checked} vector_lanes={vectors} private_views={private} scalar_registers={scalar_registers}"
            );
        }
        for (architecture, totals) in super::TARGETS.into_iter().zip(self.totals) {
            if totals.complete != 0 {
                eprintln!(
                    "DAG call bindings {architecture} visits={} bound={} bypassed_visits={} bypassed_calls={}",
                    totals.complete, totals.bound, totals.bypassed, totals.bypassed_calls
                );
            }
        }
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
    fn direct_arguments_use_the_recorded_arm64_destinations() {
        let placement = "ValuePlacement { shape: ValueShape { class: Integer, byte_size: 4, alignment: 4 }, locations: [Register { register: Aarch64X(0), value_byte_offset: 0, byte_size: 4 }] }";
        let call = CALL.replace("ActivationOwner","InstructionResult { instruction: SelectedInstructionId(47), source_value: ValueId(8) }");
        let input = INPUT.replacen(
            "ActivationOwner",
            "InstructionResult{instruction:SelectedInstructionId(47),source_value:ValueId(8)}",
            1,
        );
        let contract = CONTRACT.replace(
            "\t[]\t[]\t[]\tNone",
            &format!("\t[Scalar {{ source: AbstractResult {{ value: ValueId(8), scalar_type: u32 }}, placement: {placement} }}]\t[{placement}]\t[]\tNone"),
        );
        let read = |call: &str, contract: &str| {
            let mut visits = Visits::default();
            visits.record(call);
            visits.record(contract);
            visits.record(SUMMARY);
            let sites = "p47,b88.7,t92,";
            let input = input.replace("!CallUnit", "!CopyI64~1,~0,~v8,;CallUnit");
            let scalars = visits.bind(7, 5, "Aarch64", sites, &input);
            let bindings = super::super::bindings::Input::new(7, 1, sites, &input);
            bindings.check_scalar_inputs(&scalars);
            assert_eq!(visits.arm_inputs.scalar_registers, 1);
            visits.arm_inputs.checked
        };
        assert_eq!(read(&call, &contract), 1);
        let x86 = |view, register: &str, value, strict| {
            let mut visits = Visits {
                strict,
                compare_registers: true,
                ..Default::default()
            };
            visits.record(&call.replace("RegisterViewId(0)", &format!("RegisterViewId({view})")));
            visits.record(
                &contract
                    .replace("Aarch64X(0)", register)
                    .replace("ValueId(8)", &format!("ValueId({value})")),
            );
            visits.record(SUMMARY);
            let input = input.replace("!CallUnit", "!CopyI64~1,~0,~v8,;CallUnit");
            let scalars = visits.bind(7, 5, "X86_64", "p47,b88.7,t92,", &input);
            assert_eq!(scalars.len(), 1);
        };
        for strict in [false, true] {
            x86(24, "X86Rdi", 8, strict);
            for (view, register, value) in [(20, "X86Rdi", 8), (20, "X86Rsi", 8), (24, "X86Rdi", 9)]
            {
                assert!(std::panic::catch_unwind(|| x86(view, register, value, strict)).is_err());
            }
        }
        let check = |sites, rows: &str, call| {
            let input = input.replace("!CallUnit", &format!("!{rows}CallUnit"));
            let bindings = super::super::bindings::Input::new(7, 1, sites, &input);
            bindings.check_scalar_inputs(&[super::ScalarInput {
                register: 0,
                producer: 47,
                origin: super::ScalarOrigin::Matching,
                call,
            }]);
        };
        let copy = "CopyI64~1,~0,~v8,;";
        check("p47,b88.7,t92,", copy, 1);
        for (sites, rows, call) in [
            ("p46,b88.7,t92,", copy, 1),
            ("p47,b88.7,t92,", "CopyI64~1,~1,~v8,;", 1),
            (
                "p47,p48,b88.7,t92,",
                "CopyI64~1,~0,~v8,;CopyI64~1,~0,~v8,;",
                2,
            ),
            ("p47,t48,b88.7,t92,", "CopyI64~1,~0,~v8,;~~~;", 2),
            ("p47,b88.7,t92,", copy, 0),
        ] {
            assert!(std::panic::catch_unwind(|| check(sites, rows, call)).is_err());
        }
        let stack = "ValuePlacement { shape: ValueShape { class: BorrowedReference, byte_size: 24, alignment: 8 }, locations: [Indirect { pointer: Stack { stack_byte_offset: 0, alignment: 8 }, copy_stack_byte_offset: Some(8), byte_size: 24, alignment: 8 }] }";
        let nested = contract.replace(
            &format!("}}]\t[{placement}]"),
            &format!("}}, Structural {{ target: TargetStructuralArgument {{ source: Placement({placement}), destination: {stack} }} }}]\t[{placement}, {stack}]"),
        );
        assert_ne!(contract, nested);
        assert_eq!(read(&call, &nested), 1);
        let extended = contract.replace("Aarch64X(0)", "Aarch64X(15)");
        assert_eq!(read(&call.replace("ViewId(0)", "ViewId(30)"), &extended), 1);
        for number in [8, 19] {
            let private = contract.replace("Aarch64X(0)", &format!("Aarch64X({number})"));
            let renamed = call.replace("ViewId(0)", &format!("ViewId({})", 2 * number));
            assert!(std::panic::catch_unwind(|| read(&renamed, &private)).is_err());
        }
        for changed in [
            call.replace("ViewId(0)", "ViewId(2)"),
            call.replace("Some(RegisterViewId(0))", "None"),
            call.replace("tied_to: None", "tied_to: Some(0)"),
            call.replace("early_clobber: false", "early_clobber: true"),
        ] {
            assert!(std::panic::catch_unwind(|| read(&changed, &contract)).is_err());
        }
        for changed in [
            contract.replace("ValueId(8)", "ValueId(7)"),
            contract.replace("scalar_type: u32", "scalar_type: i32"),
            contract.replace("scalar_type: u32", "scalar_type: u64"),
            contract.replace("placement: ", "bogus: "),
            contract.replacen("Aarch64X(0)", "Aarch64X(1)", 1),
            contract.replace("Aarch64X(0)", "Aarch64X(1)"),
            contract.replace(&format!("[{placement}]"), "[]"),
        ] {
            assert!(std::panic::catch_unwind(|| read(&call, &changed)).is_err());
        }
    }

    #[test]
    fn x86_stack_positions_are_accounted_separately_after_the_six_registers() {
        let audit = |count: usize, offset: u32, size: u32, strict| {
            let mut visits = Visits::default();
            visits.record(CALL);
            let call = &mut visits.pending[0].calls[0];
            call.input_views.clear();
            let mut arguments = Vec::new();
            let mut placements = Vec::new();
            for (name, view) in [
                ("X86Rdi", 24),
                ("X86Rsi", 20),
                ("X86Rdx", 15),
                ("X86Rcx", 10),
                ("X86R8", 36),
                ("X86R9", 40),
            ]
            .into_iter()
            .take(count)
            {
                let placement = format!(
                    "ValuePlacement {{ locations: [Indirect {{ pointer: Register({name}) }}] }}"
                );
                arguments.push(format!("Structural {{ target: TargetStructuralArgument {{ destination: {placement} }} }}"));
                placements.push(placement);
                call.input_views.push(super::InputView {
                    register: 0,
                    fixed: Some((0, view)),
                });
            }
            let indirect = "ValuePlacement { locations: [Indirect { pointer: Stack { stack_byte_offset: 0, alignment: 8 } }] }";
            arguments.push(format!(
                "Structural {{ target: TargetStructuralArgument {{ destination: {indirect} }} }}"
            ));
            placements.push(indirect.to_owned());
            let stack = format!(
                "ValuePlacement {{ locations: [Stack {{ stack_byte_offset: {offset}, value_byte_offset: 0, byte_size: {size}, alignment: 4 }}] }}"
            );
            arguments.push(format!("Scalar {{ placement: {stack} }}"));
            placements.push(stack);
            let contract = super::Contract {
                site: super::Arc::from("Operation(OperationId(7))"),
                instruction: call.instruction,
                target: super::Arc::from("Machine(MachineId(2))"),
                arguments: super::Arc::from(format!("[{}]", arguments.join(", "))),
                placements: super::Arc::from(format!("[{}]", placements.join(", "))),
            };
            let mut counts = super::RegisterInputs::default();
            let mut scalars = Vec::new();
            counts.check_x86(call, &contract, &[], 0, &mut scalars, strict);
            assert!(scalars.is_empty());
            assert_eq!(
                (
                    counts.checked,
                    counts.stack_structural,
                    counts.stack_scalars
                ),
                (6, 1, 1)
            );
        };
        audit(6, 8, 4, false);
        assert!(std::panic::catch_unwind(|| audit(6, 8, 4, true)).is_err());
        for (count, offset, size) in [(5, 8, 4), (6, 0, 4), (6, 16, 4), (6, 8, 16)] {
            assert!(std::panic::catch_unwind(|| audit(count, offset, size, false)).is_err());
        }
    }

    #[test]
    fn mixed_arguments_use_distinct_lanes_in_register_order() {
        let check = |locations: &str, inputs: &[(u32, u32)]| {
            let placement = format!("ValuePlacement {{ locations: [{locations}] }}");
            let mut visits = Visits::default();
            visits.record(CALL);
            let visit = &mut visits.pending[0];
            let call = &mut visit.calls[0];
            call.input_views = inputs
                .iter()
                .copied()
                .map(|fixed| super::InputView {
                    register: 0,
                    fixed: Some(fixed),
                })
                .collect();
            let mut counts = super::RegisterInputs::default();
            counts.check(
                call,
                &super::Contract {
                    site: super::Arc::from("Operation(OperationId(7))"),
                    instruction: call.instruction,
                    target: super::Arc::from("Machine(MachineId(2))"),
                    arguments: super::Arc::from(format!("[Scalar {{ placement: {placement} }}]")),
                    placements: super::Arc::from(format!("[{placement}]")),
                },
                &[],
                0,
                &mut Vec::new(),
            );
            (counts.checked, counts.vectors, counts.private)
        };
        let integer = "Register { register: Aarch64X(1) }";
        let vector = "Register { register: Aarch64V(1) }";
        let pair = format!("{vector}, {integer}");
        assert_eq!(
            check(&pair, &[(0, 2), (3, 70), (0, 16), (0, 38)]),
            (1, 1, 2)
        );
        for inputs in [
            [(0, 2), (0, 16), (3, 70), (0, 38)],
            [(0, 2), (3, 70), (0, 38), (0, 16)],
            [(0, 2), (3, 70), (0, 16), (0, 16)],
        ] {
            assert!(std::panic::catch_unwind(|| check(&pair, &inputs)).is_err());
        }
        for (locations, inputs) in [
            (pair.clone(), [(0, 2), (3, 67)]),
            (pair, [(3, 70), (0, 2)]),
            (format!("{integer}, {integer}"), [(0, 2), (0, 2)]),
            (format!("{vector}, {vector}"), [(2, 69), (3, 70)]),
            (integer.to_owned(), [(0, 2), (0, 4)]),
        ] {
            assert!(std::panic::catch_unwind(|| check(&locations, &inputs)).is_err());
        }
    }

    #[test]
    fn binding_counts_follow_the_visit_architecture() {
        let mut visits = Visits::default();
        visits.record("DAGVISIT1 4 5 0 0");
        visits.bind(4, 5, "Aarch64", "t2,", "!!");
        visits.record(CALL);
        visits.record(CONTRACT);
        visits.record(SUMMARY);
        visits.bind(7, 5, "X86_64", "b88.7,t92,", INPUT);
        let arm = &visits.totals[super::super::target("Aarch64")];
        let x86 = &visits.totals[super::super::target("X86_64")];
        assert_eq!((arm.complete, arm.bound, arm.bypassed), (1, 0, 1));
        assert_eq!((x86.complete, x86.bound, x86.bypassed), (1, 1, 0));
        visits.finish();
    }

    #[test]
    fn verify_visit_occurrence_before_binding_arguments() {
        let read = |call: &str, contract: &str, input: &str| {
            let mut visits = Visits::default();
            visits.record(call);
            visits.record("DAGVISIT1 4 5 0 0");
            visits.record(contract);
            visits.bind(4, 5, "X86_64", "t2,", "!!");
            visits.record(SUMMARY);
            visits.bind(7, 5, "X86_64", "b88.7,t92,", input);
            assert_eq!(visits.totals[super::super::target("X86_64")].bound, 1);
            assert_eq!(visits.totals[super::super::target("X86_64")].bypassed, 1);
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
                "X86_64",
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
            visits.bind(7, 5, "X86_64", sites, input);
            visits
        };
        let bypass = read("u88.7,t92,", "!!");
        let totals = &bypass.totals[super::super::target("X86_64")];
        assert_eq!((totals.bound, totals.bypassed_calls), (0, 1));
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
        visits.bind(7, 5, "X86_64", "b88.7,t92,", INPUT);
    }
}
