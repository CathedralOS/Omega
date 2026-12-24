// Support for `byte_site_replay`: closes every retained direct, provider, and
// foreign call in both input and output snapshots against the sealed `main`
// callable-reach inventory and Psi types.
#[path = "retained/borrows.rs"]
mod borrows;
pub(super) use borrows::{Borrows, check_copy_interval};
#[path = "retained/entries.rs"]
mod entries;
#[path = "retained/foreign.rs"]
mod foreign;
#[path = "retained/source.rs"]
mod source;
use super::{
    Plan,
    bindings::{Definition, Input},
    sealed,
    visits::{ScalarInput, ScalarOrigin, field, list},
};
pub(super) use borrows::whole_place;
pub(super) use entries::Entries;
pub(super) use source::{Source, check_site, definition, equivalent};
use std::sync::Arc;
use terminal_psi::execution::callable_reach::{CallableInvocationTarget, ReachedCallableTarget};

#[derive(Default)]
pub(super) struct Audit {
    calls: Vec<Call>, // `DAGCONTRACT1` and `DAGFOREIGN1` records
    providers: Vec<((usize, u64, u32), u64, u64)>, // `((serial, caller, insn), boundary, target)`
    formals: Vec<Abi>, // `DAGABI1` formal scalar/placement tables
    foreign: Vec<Foreign>, // Decoded `NormalizedForeignCall` operand streams
    final_sites: Vec<((usize, u64), Arc<str>)>, // Active `DAGFUNC1` site rosters awaiting `DAGABI1`
}

#[derive(Debug, PartialEq, Eq)]
struct Scalar {
    value: u64,
    kind: Arc<str>,
    placement: Arc<str>,
}

struct Abi {
    key: (usize, u64), // `(serial, machine)`
    parameters: Vec<Scalar>,
    placements: Arc<str>,
}
struct Call {
    serial: usize,
    caller: u64,
    instruction: u32,
    site: Arc<str>,
    origin: Arc<str>, // `"authored"`, `"provider:<id>"`, or `NormalizedForeignCall{..}`
    target: Option<u64>, // `None` for opaque foreign calls
    arguments: Vec<Scalar>,
}

#[derive(Debug, PartialEq, Eq)]
struct Foreign {
    result: Option<(u64, Arc<str>)>,
    pointers: Vec<(usize, super::bindings::Pointer)>, // `(operand_index, exported_pointer)`
    serial: usize,
    caller: u64,
    instruction: u32,
    operation: u64,
    opcode: Arc<str>,
    arguments: Vec<(usize, u64, Arc<str>)>, // `(operand_index, value_id, scalar_type)`
}

fn scalar(source: &str, placement: &str) -> Scalar {
    let value = field(source, "value: ")
        .strip_prefix("ValueId(")
        .unwrap()
        .strip_suffix(')')
        .unwrap()
        .parse()
        .unwrap();
    Scalar {
        value,
        kind: Arc::from(field(source, "scalar_type: ").replace(' ', "")),
        placement: Arc::from(placement),
    }
}

fn actuals(text: &str) -> Vec<Scalar> {
    list(text)
        .filter_map(|argument| {
            if argument.starts_with("Structural { ") {
                return None;
            }
            assert!(argument.starts_with("Scalar { "));
            Some(scalar(
                field(argument, "source: "),
                field(argument, "placement: "),
            ))
        })
        .collect()
}

impl Audit {
    pub(super) fn record(&mut self, line: &str) {
        if let Some(row) = line.strip_prefix("DAGFUNC1 ") {
            let mut fields = row.split(' ');
            let serial = fields.next().unwrap().parse().unwrap();
            let machine = fields.next().unwrap().parse().unwrap();
            self.final_sites
                .push(((serial, machine), Arc::from(fields.next().unwrap())));
            return;
        }
        if line.starts_with("DAGPASS2 ") || line.starts_with("DAGFINAL1 ") {
            if line.contains("NormalizedForeignCall{") {
                self.foreign_operands(line);
            }
            return;
        }
        if !["DAGPROVIDER", "DAGFOREIGN", "DAGCONTRACT", "DAGABI"]
            .iter()
            .any(|tag| line.starts_with(tag))
        {
            return;
        }
        let mut columns = line.split('\t');
        let mut header = columns.next().unwrap().split(' ');
        let tag = header.next().unwrap();
        let serial = header.next().unwrap().parse().unwrap();
        let caller = header.next().unwrap().parse().unwrap();
        match tag {
            "DAGPROVIDER1" => {
                let instruction = header.next().unwrap().parse().unwrap();
                let boundary = header.next().unwrap().parse().unwrap();
                let candidate = header.next().unwrap().parse().unwrap();
                self.providers
                    .push(((serial, caller, instruction), boundary, candidate));
            }
            "DAGFOREIGN1" => {
                let instruction = header.next().unwrap().parse().unwrap();
                let ordinal = header.next().unwrap().parse::<u32>().unwrap();
                let boundary = header.next().unwrap().parse::<u64>().unwrap();
                let site = Arc::from(header.next().unwrap());
                assert_eq!(
                    header.next(),
                    Some("None"),
                    "unsupported suspension crossing"
                );
                let slots = header.next().unwrap();
                assert!(slots.is_empty() || slots.ends_with(';'));
                let mut arguments = Vec::new();
                for slot in slots.split_terminator(';') {
                    let mut parts = slot.splitn(3, ':');
                    let index = parts.next().unwrap().parse::<usize>().unwrap();
                    let value = parts.next().unwrap().parse().unwrap();
                    let kind = Arc::from(parts.next().unwrap());
                    arguments.push(Scalar {
                        value,
                        kind,
                        placement: Arc::from(index.to_string()),
                    });
                }
                let origin = Arc::from(format!(
                    "NormalizedForeignCall{{boundary:BoundaryMachineId({boundary}),ordinal:{ordinal}}}"
                ));
                self.calls.push(Call {
                    serial,
                    caller,
                    instruction,
                    site,
                    origin,
                    target: None,
                    arguments,
                });
            }
            "DAGCONTRACT1" => {
                header.next().unwrap();
                let instruction = header.next().unwrap().parse().unwrap();
                let site = Arc::from(columns.next().unwrap());
                assert_eq!(
                    columns.next(),
                    Some("[]"),
                    "inlined call needs separate coverage"
                );
                let origin = Arc::from(columns.next().unwrap());
                let target = columns
                    .next()
                    .unwrap()
                    .strip_prefix("Machine(MachineId(")
                    .unwrap()
                    .strip_suffix("))")
                    .unwrap()
                    .parse()
                    .unwrap();
                let arguments = actuals(columns.next().unwrap());
                assert_eq!(columns.by_ref().count(), 3);
                self.calls.push(Call {
                    serial,
                    caller,
                    instruction,
                    site,
                    origin,
                    target: Some(target),
                    arguments,
                });
            }
            "DAGABI1" => {
                let index = self
                    .final_sites
                    .iter()
                    .position(|(key, _)| *key == (serial, caller))
                    .expect("missing selected function");
                self.final_sites.swap_remove(index);
                header.next().unwrap();
                header.next().unwrap();
                let parameters = columns
                    .next()
                    .unwrap()
                    .strip_prefix("Some(")
                    .unwrap()
                    .strip_suffix(')')
                    .unwrap();
                let formals = list(parameters)
                    .map(|item| scalar(item, field(item, "placement: ")))
                    .collect();
                self.formals.push(Abi {
                    key: (serial, caller),
                    parameters: formals,
                    placements: columns.next().unwrap().into(),
                });
            }
            _ => panic!("unknown call evidence"),
        }
        assert!(
            header.next().is_none() && columns.next().is_none(),
            "trailing call fields"
        );
    }

    fn foreign_operands(&mut self, line: &str) {
        let mut parts = line.split(' ');
        let final_plan = parts.next() == Some("DAGFINAL1");
        let serial = parts.next().unwrap().parse().unwrap();
        if !final_plan {
            parts.next().unwrap();
        }
        let caller = parts.next().unwrap().parse().unwrap();
        let sites = if final_plan {
            self.final_sites
                .iter()
                .find(|(key, _)| *key == (serial, caller))
                .unwrap()
                .1
                .as_ref()
        } else {
            parts.next().unwrap()
        };
        let stream = parts.next().unwrap();
        let mut sections = stream.split('!');
        let registers = sections
            .next()
            .unwrap()
            .split_terminator(';')
            .collect::<Vec<_>>();
        let input = Input::new(serial, 0, sites, stream);
        for (position, (site, row)) in sites
            .split_terminator(',')
            .zip(sections.next().unwrap().split_terminator(';'))
            .enumerate()
        {
            let mut fields = row.split('~');
            let opcode = fields.next().unwrap();
            if !opcode.starts_with("NormalizedForeignCall{") {
                continue;
            }
            let mut ids = site[1..].split('.');
            let instruction = ids.next().unwrap().parse().unwrap();
            let operation = ids.next().unwrap().parse::<u64>().unwrap();
            assert!(ids.next().is_none());
            let mut arguments = Vec::new();
            let mut pointers = Vec::new();
            for (index, read) in fields.next().unwrap().split_terminator(',').enumerate() {
                let register = read.parse::<usize>().unwrap();
                let mut declaration = registers[register].split('~').skip(2);
                let kind = declaration.next().unwrap();
                let origin = declaration.next().unwrap();
                if origin.starts_with("AbiTransport{") {
                    pointers.push((index, input.foreign_pointer(&registers, register, position)));
                    continue;
                }
                let value = origin
                    .split_once(",source_value:ValueId(")
                    .unwrap()
                    .1
                    .strip_suffix(")}")
                    .unwrap()
                    .parse()
                    .unwrap();
                let (producer, origin) = ScalarOrigin::read(origin, value);
                assert_eq!(origin, ScalarOrigin::Matching);
                let scalar = ScalarInput {
                    register,
                    producer,
                    origin,
                    call: position,
                };
                input.check_scalar_inputs(std::slice::from_ref(&scalar));
                let (source, _) = input.call_source(&scalar, &registers);
                assert!(
                    !matches!(source.definition, Definition::Literal(_)),
                    "unproved foreign literal"
                );
                assert_eq!(source.actual, value, "wrong foreign scalar source");
                arguments.push((index, value, Arc::from(kind)));
            }
            self.foreign.push(Foreign {
                result: input
                    .foreign_result(&registers, position)
                    .map(|(value, kind)| (value, Arc::from(kind))),
                pointers,
                serial,
                caller,
                instruction,
                operation,
                opcode: Arc::from(opcode),
                arguments,
            });
        }
    }

    fn abi(&self, serial: usize, machine: u64) -> &Abi {
        let index = self
            .formals
            .binary_search_by_key(&(serial, machine), |item| item.key)
            .expect("missing ABI");
        &self.formals[index]
    }
    fn parameters(&self, serial: usize, machine: u64) -> &[Scalar] {
        &self.abi(serial, machine).parameters
    }

    pub(super) fn finish(
        mut self,
        source: &Source,
        plans: &[Plan],
        sealed: &sealed::Audit,
        passes: &[(usize, super::Visit)],
        outputs: &super::outputs::Audit,
    ) {
        assert!(self.final_sites.is_empty(), "missing selected ABI");
        self.formals.sort_unstable_by_key(|item| item.key);
        assert!(
            self.formals
                .windows(2)
                .all(|pair| pair[0].key != pair[1].key),
            "duplicate ABI"
        );
        self.providers.sort_unstable();
        self.calls
            .sort_unstable_by(|left, right| left.key().cmp(&right.key()));
        assert!(
            self.calls
                .windows(2)
                .all(|pair| pair[0].key() != pair[1].key()),
            "duplicate retained call"
        );
        let (module, fingerprint) = source.decode();
        for (caller, root) in outputs.sources() {
            let machine = module
                .machine(semantic_vocabulary::MachineId::new(caller).unwrap())
                .expect("unknown scalar caller");
            source::check_root(machine, root);
        }
        let mut checked = 0;
        let mut installed = 0;
        let mut observed = 0;
        for plan in plans {
            let main = sealed.main(plan.owner, *fingerprint);
            let mut substitutions = 0;
            let forwards = plans
                .iter()
                .find(|item| item.serial == plan.owner)
                .unwrap()
                .arguments
                .as_ref()
                .expect("missing argument table");
            let mut slots = 0;
            let mut forwarded = 0;
            let mut foreign = 0;
            let mut foreign_pointers = 0;
            let mut opaque = 0;
            for reached in &main.invocations {
                let caller = reached.caller.get();
                let invocation = &reached.invocation;
                let semantic_vocabulary::CallableInvocationSite::Invocation(site) = invocation.site
                else {
                    panic!("unsupported cleanup call")
                };
                let name = format!("{site:?}");
                let index = self
                    .calls
                    .binary_search_by(|row| row.key().cmp(&(plan.serial, caller, name.as_str())))
                    .unwrap_or_else(|_| panic!("missing retained call {caller} {name}"));
                let call = &self.calls[index];
                if plan.serial != plan.owner {
                    let source = self
                        .calls
                        .binary_search_by(|row| row.key().cmp(&(plan.owner, caller, name.as_str())))
                        .unwrap();
                    let prior = &self.calls[source];
                    assert_eq!(call.target, prior.target, "changed selected target");
                    assert_eq!(
                        call.arguments, prior.arguments,
                        "changed selected scalar arguments"
                    );
                }
                checked += 1;
                let machine = module
                    .machine(reached.caller)
                    .expect("unknown caller in Psi");
                source::check_site(machine, invocation, site);
                substitutions +=
                    call.check_actuals(&invocation.scalar_arguments, |original, argument| {
                        let selected = semantic_vocabulary::ValueId::new(argument.value).unwrap();
                        assert!(
                            source::equivalent(machine, original, selected, &argument.kind),
                            "unproved substitution in {caller} {name} from {} to {} type {}",
                            source::explain(machine, original),
                            source::explain(machine, selected),
                            argument.kind
                        );
                    });
                slots += call.arguments.len();
                let boundary = invocation.boundary.map(|id| id.get());
                match (&invocation.target, &reached.target) {
                    (
                        CallableInvocationTarget::Machine(machine),
                        ReachedCallableTarget::Declaration(target),
                    ) => {
                        assert_eq!(machine, target);
                        assert_eq!(reached.selected_machines, [*machine]);
                        assert_eq!(call.target, Some(machine.get()), "wrong sealed machine");
                    }
                    (CallableInvocationTarget::Opaque, ReachedCallableTarget::Opaque) => {
                        assert!(
                            boundary.is_some() && reached.selected_machines.is_empty(),
                            "unbound opaque call"
                        );
                        opaque += 1;
                    }
                    _ => panic!("unsupported callable target"),
                }
                if let Some(target) = call.target {
                    if let Some(boundary) = boundary {
                        assert_eq!(call.origin.as_ref(), format!("\"provider:{boundary}\""));
                        let key = (plan.serial, caller, call.instruction);
                        assert!(
                            self.providers
                                .binary_search(&(key, boundary, target))
                                .is_ok(),
                            "wrong installed provider"
                        );
                        installed += 1;
                    } else {
                        assert_eq!(call.origin.as_ref(), "\"authored\"");
                    }
                    let parameters = self.parameters(plan.serial, target);
                    assert_eq!(call.arguments.len(), parameters.len(), "wrong formal count");
                    for (slot, (argument, formal)) in
                        call.arguments.iter().zip(parameters).enumerate()
                    {
                        assert_eq!(argument.kind, formal.kind, "wrong formal type");
                        assert_eq!(
                            argument.placement, formal.placement,
                            "wrong formal placement"
                        );
                        if let (Some(operation), CallableInvocationTarget::Machine(_)) =
                            (invocation.operation, &invocation.target)
                            && let Some((parameter, source)) = self
                                .parameters(plan.serial, caller)
                                .iter()
                                .enumerate()
                                .find(|(_, item)| {
                                    item.value == invocation.scalar_arguments[slot].get()
                                })
                        {
                            assert_eq!(source.kind, formal.kind);
                            forwards.check_forward(
                                (caller, operation.get(), slot),
                                (
                                    target,
                                    formal.value,
                                    parameter,
                                    invocation.scalar_arguments[slot].get(),
                                    &formal.kind,
                                ),
                            );
                            forwarded += 1;
                        }
                    }
                } else {
                    let abi = &self.abi(plan.serial, caller).placements;
                    let (exports, result) = call.exports(
                        module,
                        machine,
                        invocation,
                        super::TARGETS[plan.target],
                        abi,
                    );
                    foreign_pointers += exports.len();
                    let operation = invocation.operation.unwrap().get();
                    let boundary = boundary.unwrap();
                    assert!(
                        call.origin.starts_with(&format!(
                            "NormalizedForeignCall{{boundary:BoundaryMachineId({boundary}),"
                        )),
                        "wrong foreign boundary"
                    );
                    let mut visits = 0;
                    for (target, visit) in passes {
                        if *target == plan.target
                            && visit.machine == caller
                            && visit.argument_owner == Some(plan.owner)
                            && plan.serial == plan.owner
                        {
                            self.check_foreign(call, visit.serial, operation, false)
                                .check_exports(&exports, &result);
                            observed += 1;
                            visits += 1;
                        }
                    }
                    if plan.serial == plan.owner {
                        assert_ne!(visits, 0, "no foreign visit");
                    } else {
                        self.check_foreign(call, plan.serial, operation, true)
                            .check_exports(&exports, &result);
                        observed += 1;
                    }
                    foreign += 1;
                }
            }
            if plan.serial == plan.owner {
                plan.arguments
                    .as_ref()
                    .unwrap()
                    .check_totals(slots, forwarded);
                eprintln!(
                    "DAG retained calls {} stage={} calls={} boundary_resolved={opaque} foreign={foreign} foreign_pointers={foreign_pointers} slots={slots} forwarded={forwarded} substitutions={substitutions}",
                    super::TARGETS[plan.target],
                    plan.serial,
                    main.invocations.len()
                );
            }
        }
        assert!(checked > 0, "empty retained call population");
        assert_eq!(checked, self.calls.len(), "unmatched selected call");
        assert_eq!(
            installed,
            self.providers.len(),
            "unmatched provider declaration"
        );
        assert_eq!(
            observed,
            self.foreign.len(),
            "unmatched foreign instruction"
        );
    }

    fn check_foreign(
        &self,
        call: &Call,
        serial: usize,
        operation: u64,
        final_plan: bool,
    ) -> &Foreign {
        let mut matches = self.foreign.iter().filter(|row| {
            row.serial == serial && row.caller == call.caller && row.operation == operation
        });
        let row = matches.next().expect("missing foreign instruction");
        assert!(matches.next().is_none(), "duplicate foreign instruction");
        if final_plan {
            assert_eq!(row.instruction, call.instruction);
        }
        assert_eq!(row.opcode, call.origin, "wrong foreign opcode");
        let expected = call.arguments.iter().map(|item| {
            (
                item.placement.parse::<usize>().unwrap(),
                item.value,
                item.kind.as_ref(),
            )
        });
        assert!(
            row.arguments
                .iter()
                .map(|(index, value, kind)| (*index, *value, kind.as_ref()))
                .eq(expected),
            "wrong foreign scalar inputs"
        );
        row
    }
}

impl Call {
    fn key(&self) -> (usize, u64, &str) {
        (self.serial, self.caller, &self.site)
    }
    fn check_actuals(
        &self,
        values: &[semantic_vocabulary::ValueId],
        mut validate: impl FnMut(semantic_vocabulary::ValueId, &Scalar),
    ) -> usize {
        assert_eq!(self.arguments.len(), values.len(), "wrong retained arity");
        let mut substitutions = 0;
        for (&original, argument) in values.iter().zip(&self.arguments) {
            validate(original, argument);
            substitutions += usize::from(original.get() != argument.value);
        }
        substitutions
    }
}

#[cfg(test)]
mod tests {
    use super::Audit;

    #[test]
    fn retained_slots_preserve_order_and_multiplicity() {
        let mut audit = Audit::default();
        let argument = |value| {
            format!(
                "Scalar {{ source: AbstractResult {{ value: ValueId({value}), scalar_type: u32 }}, placement: register }}"
            )
        };
        audit.record(&format!("DAGCONTRACT1 0 5 0 88\tOperation(OperationId(7))\t[]\t\"authored\"\tMachine(MachineId(2))\t[{}, {}, {}]\t[]\t[]\tNone",argument(8),argument(9),argument(8)));
        let call = &audit.calls[0];
        let check = |values: Vec<u64>| {
            let ids = values
                .into_iter()
                .map(|value| semantic_vocabulary::ValueId::new(value).unwrap())
                .collect::<Vec<_>>();
            call.check_actuals(&ids, |original, argument| {
                assert_eq!(original.get(), argument.value)
            })
        };
        assert_eq!(check(vec![8, 9, 8]), 0);
        for changed in [vec![9, 8, 8], vec![8, 9], vec![8, 8, 8]] {
            assert!(std::panic::catch_unwind(|| check(changed)).is_err());
        }
    }

    #[test]
    fn foreign_inputs_bind_the_boundary_site_and_producer() {
        let row = "DAGFINAL1 4 5 0~0~u32~EntryParameter{source_value:ValueId(8),parameter_index:0}~None~None~;1~0~u32~InstructionResult{instruction:SelectedInstructionId(3),source_value:ValueId(8)}~None~None~;!CopyI64~0,~1,~v8,;NormalizedForeignCall{boundary:BoundaryMachineId(2),ordinal:0}~1,~~v8,;~~~;!";
        let check = |row: &str| {
            let mut audit = Audit::default();
            audit.record("DAGFUNC1 4 5 i3,i4.7,t5,");
            audit.record("DAGFOREIGN1 4 5 4 0 2 Operation(OperationId(7)) None 0:8:u32;");
            audit.record(row);
            audit.check_foreign(&audit.calls[0], 4, 7, true);
        };
        check(row);
        let redirected = row.replace("!CopyI64~0,", "2~0~u32~EntryParameter{source_value:ValueId(9),parameter_index:1}~None~None~;!CopyI64~2,");
        assert!(std::panic::catch_unwind(|| check(&redirected)).is_err());
        for changed in [
            row.replace("MachineId(2)", "MachineId(3)"),
            row.replace("ValueId(8)", "ValueId(9)"),
            row.replace("InstructionId(3)", "InstructionId(4)"),
            row.replace("~u32~", "~i32~"),
            row.replace("~1,~~", "~~~"),
        ] {
            assert!(std::panic::catch_unwind(|| check(&changed)).is_err());
        }
    }
}
