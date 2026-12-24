// Binds an entire group of forwarded inlined arguments to the callee's entry unsigned
// threshold comparison so nested calls reusing formal slots cannot match an isolated copy.
use super::super::super::{retained, sealed, visits::X86_ARGUMENTS};
use super::{Arguments, Input};
use semantic_vocabulary::{
    CallableInvocationSite, IntegerSign, IntegerValue, InvocationSite, ScalarType,
};
use std::sync::Arc;
use terminal_psi::execution::callable_reach::CallableInvocationTarget;
use terminal_psi::{OperationKind, TerminalMachine, Terminator};

struct Receiver {
    slot: usize,              // Callee parameter position in 0..X86_ARGUMENTS.len().
    formal: u64,              // Callee formal parameter `ValueId`.
    actual: u64,              // Caller actual argument `ValueId`.
    kind: Arc<str>,           // Compact `ScalarType` debug string (whitespace stripped).
    parameter: Option<usize>, // Caller `EntryParameter` index, or None for the computed compared slot.
}

pub(super) struct Group {
    pub(super) caller: u64,     // Caller machine ID.
    target: u64,                // Inlined callee machine ID.
    operation: u64,             // Outer Psi invocation operation ID tagging the copies and guard.
    threshold: u16, // `limit + 1` from callee's `limit < word` lowered as `word >= threshold`.
    compared: usize, // Callee parameter slot tested by the entry `CompareI64Immediate`.
    receivers: Vec<Receiver>, // Ordered receiver copies immediately preceding the guard comparison.
    pub(super) visits: usize, // Snapshots where this group matched cleanly.
    pub(super) attempts: usize, // Total caller snapshots inspected; must equal `visits` if callee omitted.
}

// The entry tests an unsigned scalar against a constant before any
// nested invocation. Lowering can implement limit < word as word >= limit + 1.
fn entry_test(machine: &TerminalMachine) -> Option<(usize, u16)> {
    let entry = machine.block(&machine.entry)?;
    let Terminator::Conditional { condition, .. } = &entry.terminator else {
        return None;
    };
    if entry
        .operations
        .iter()
        .any(|row| row.module_invocation().is_some() || row.suspension_crossing.is_some())
    {
        return None;
    }
    let OperationKind::IntegerLessThan { left, right } = retained::definition(machine, *condition)?
    else {
        return None;
    };
    let OperationKind::IntegerConstant {
        value: IntegerValue::Unsigned(limit),
    } = retained::definition(machine, *left)?
    else {
        return None;
    };
    let slot = machine
        .parameters
        .iter()
        .position(|formal| formal.id == *right)?;
    let ScalarType::Integer(kind) = machine.parameters[slot].scalar_type else {
        return None;
    };
    if kind.sign() != IntegerSign::Unsigned || kind.bits() != Some(64) {
        return None;
    }
    Some((slot, u16::try_from(*limit).ok()?.checked_add(1)?))
}

impl Arguments {
    pub(in crate::aegraph::byte_site_replay) fn bind_groups(
        &mut self,
        owner: usize,
        source: &retained::Source,
        sealed: &sealed::Audit,
    ) {
        let (module, fingerprint) = source.decode();
        let main = sealed.main(owner, *fingerprint);
        for reached in &main.invocations {
            let invocation = &reached.invocation;
            let (Some(operation), CallableInvocationTarget::Machine(target)) =
                (invocation.operation, &invocation.target)
            else {
                continue;
            };
            let callee = module.machine(*target).unwrap();
            if callee.parameters.len() > X86_ARGUMENTS.len() {
                continue;
            }
            let Some((compared, threshold)) = entry_test(callee) else {
                continue;
            };
            let caller = module.machine(reached.caller).unwrap();
            let site = InvocationSite::Operation(operation);
            assert_eq!(invocation.site, CallableInvocationSite::Invocation(site));
            assert_eq!(reached.selected_machines, [*target]);
            retained::check_site(caller, invocation, site);
            assert_eq!(invocation.scalar_arguments.len(), callee.parameters.len());
            let mut receivers = Vec::new();
            for (slot, (formal, actual)) in callee
                .parameters
                .iter()
                .zip(&invocation.scalar_arguments)
                .enumerate()
            {
                let parameter = caller.parameters.iter().position(|item| item.id == *actual);
                let kind = Arc::from(format!("{:?}", formal.scalar_type).replace(' ', ""));
                if let Some(index) = parameter {
                    assert_eq!(caller.parameters[index].scalar_type, formal.scalar_type);
                    self.check_forward(
                        (caller.id.get(), operation.get(), slot),
                        (target.get(), formal.id.get(), index, actual.get(), &kind),
                    );
                } else if slot != compared {
                    continue;
                }
                receivers.push(Receiver {
                    slot,
                    formal: formal.id.get(),
                    actual: actual.get(),
                    kind,
                    parameter,
                });
            }
            if receivers.iter().any(|row| row.parameter.is_some())
                && receivers.iter().all(|row| {
                    row.parameter
                        .is_none_or(|index| index < X86_ARGUMENTS.len())
                })
            {
                self.groups.push(Group {
                    caller: caller.id.get(),
                    target: target.get(),
                    operation: operation.get(),
                    threshold,
                    compared,
                    receivers,
                    visits: 0,
                    attempts: 0,
                });
            }
        }
    }

    pub(in crate::aegraph::byte_site_replay) fn published(
        &self,
        caller: u64,
        input: &Input,
        stream: &str,
    ) {
        for group in self
            .groups
            .iter()
            .filter(|item| item.caller == caller && item.visits != 0)
        {
            assert!(
                group.check(input, stream).is_some(),
                "missing published scalar group"
            );
        }
    }

    pub(in crate::aegraph::byte_site_replay) fn check_groups(
        &self,
        published: impl Fn(u64) -> bool,
    ) {
        let mut calls = 0;
        let mut copies = 0;
        for group in &self.groups {
            if published(group.caller) && !published(group.target) {
                assert!(
                    group.visits > 0 && group.visits == group.attempts,
                    "missing inlined entry comparison in caller {} operation {}",
                    group.caller,
                    group.operation
                );
                calls += 1;
                copies += group
                    .receivers
                    .iter()
                    .filter(|item| item.parameter.is_some())
                    .count();
            }
        }
        if calls != 0 {
            eprintln!("DAG guarded scalar groups={calls} forwarded={copies}");
        }
    }
}

fn instruction<'a>(
    declaration: &'a str,
    register: usize,
    kind: &str,
    instruction: u32,
    value: u64,
) -> Option<&'a str> {
    let prefix = format!(
        "{register}~0~{kind}~InstructionResult{{instruction:SelectedInstructionId({instruction}),source_value:ValueId({value})}}~"
    );
    declaration.strip_prefix(&prefix)?.strip_suffix("~None~")
}

impl Group {
    pub(super) fn check(&self, input: &Input, stream: &str) -> Option<Vec<(u32, usize)>> {
        let tag = format!("{},", self.operation);
        let comparison = format!(
            "CompareI64Immediate{{immediate:Unsigned({})}}",
            self.threshold
        );
        let mut found = None;
        let declarations = stream
            .split_once('!')?
            .0
            .split_terminator(';')
            .collect::<Vec<_>>();
        for (block, bounds) in input.blocks.windows(2).enumerate() {
            let (branch, body) = input.rows[bounds[0]..bounds[1]].split_last()?;
            if branch.operations.as_ref() != tag
                || branch.kind.as_ref() != "ConditionalBranchU64GreaterOrEqual"
            {
                continue;
            }
            let Some((guard, prefix)) = body.split_last() else {
                continue;
            };
            if guard.kind.as_ref() != comparison
                || guard.operations.split_terminator(',').next_back()
                    != Some(self.operation.to_string().as_str())
            {
                continue;
            }
            let [tested] = guard.reads.as_slice() else {
                continue;
            };
            if !input
                .flow
                .unsigned_entry_test(block, *tested, self.threshold)
            {
                continue;
            }
            let Some(start) = prefix.len().checked_sub(self.receivers.len()) else {
                continue;
            };
            let rows = &prefix[start..];
            if !rows
                .iter()
                .all(|row| row.kind.as_ref() == "CopyI64" && row.operations.as_ref() == tag)
            {
                continue;
            }
            let mut copies = Vec::new();
            for (offset, (row, receiver)) in rows.iter().zip(&self.receivers).enumerate() {
                let ([source], [destination]) = (row.reads.as_slice(), row.writes.as_slice())
                else {
                    return None;
                };
                if receiver.slot == self.compared && destination != tested {
                    return None;
                }
                let home = &input.registers[*source];
                let writer = home.producer?;
                let entry = input.flow.entry_block();
                if home.definitions != 1
                    || input.registers[*destination].definitions != 1
                    || home.class != 0
                    || input.registers[*destination].class != 0
                    || writer < input.blocks[entry]
                    || writer + 1 >= input.blocks[entry + 1]
                    || !(if entry == block {
                        writer < bounds[0] + start + offset
                    } else {
                        input.flow.dominates(entry, block)
                    })
                {
                    return None;
                }
                let parent = &input.rows[writer];
                let kind = &receiver.kind;
                let receiver_declaration = declarations[*destination];
                if instruction(
                    receiver_declaration,
                    *destination,
                    kind,
                    row.id,
                    receiver.formal,
                )? != format!("Some(FunctionParameter({}))", receiver.slot)
                {
                    return None;
                }
                let declaration = declarations[*source];
                let actual = receiver.actual;
                let provenance = instruction(declaration, *source, kind, parent.id, actual)?;
                if !parent.operations.ends_with(&format!("v{actual},")) {
                    return None;
                }
                if let Some(parameter) = receiver.parameter {
                    let [original] = parent.reads.as_slice() else {
                        return None;
                    };
                    if parent.kind.as_ref() != "CopyI64"
                        || input.registers[*original].definitions != 1
                        || provenance != format!("Some(FunctionParameter({parameter}))")
                    {
                        return None;
                    }
                    let view = X86_ARGUMENTS[parameter].1;
                    let expected = format!(
                        "{original}~0~{kind}~EntryParameter{{source_value:ValueId({actual}),parameter_index:{parameter}}}~Some(FunctionParameter({parameter}))~Some(RegisterViewId({view}))~"
                    );
                    // Visit declarations may append a range. It is never a premise for identity.
                    if !declarations[*original].starts_with(&expected) {
                        return None;
                    }
                    copies.push((row.id, receiver.slot));
                } else if !provenance.starts_with("Some(Node{") {
                    return None;
                }
            }
            assert!(
                found.replace(copies).is_none(),
                "ambiguous inline scalar group"
            );
        }
        found
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn group() -> Group {
        Group {
            caller: 1,
            target: 2,
            operation: 9,
            threshold: 1,
            compared: 0,
            visits: 0,
            attempts: 0,
            receivers: (0..2)
                .map(|slot| Receiver {
                    slot,
                    formal: slot as u64 + 1,
                    actual: slot as u64 + 1,
                    kind: "Integer(IntegerType{kind:Fixed(Bits(64)),sign:Unsigned})".into(),
                    parameter: Some(slot),
                })
                .collect(),
        }
    }

    fn stream() -> String {
        let mut declarations = String::new();
        for register in 0..6 {
            let slot = register % 2;
            let value = slot + 1;
            let kind = "Integer(IntegerType{kind:Fixed(Bits(64)),sign:Unsigned})";
            let (origin, view) = if register < 2 {
                (
                    format!(
                        "EntryParameter{{source_value:ValueId({value}),parameter_index:{slot}}}"
                    ),
                    format!("Some(RegisterViewId({}))", [24, 20][slot]),
                )
            } else {
                (
                    format!(
                        "InstructionResult{{instruction:SelectedInstructionId({}),source_value:ValueId({value})}}",
                        register - 2
                    ),
                    "None".into(),
                )
            };
            declarations.push_str(&format!(
                "{register}~0~{kind}~{origin}~Some(FunctionParameter({slot}))~{view}~;"
            ));
        }
        declarations
            + concat!(
                "!CopyI64~0,~2,~v1,;CopyI64~1,~3,~v2,;CopyI64~2,~4,~;CopyI64~3,~5,~;",
                "CompareI64Immediate{immediate:Unsigned(1)}~4,~~;ConditionalBranchU64GreaterOrEqual~~~;~~~;~~~;",
                "!!flow2~0;5~uge,2,1~1,2,~4~[]~[RegisterUnitId(160)]~[]~[RegisterUnitId(160),RegisterUnitId(162)]~[RegisterUnitId(162)]~[];",
                "6~stop~~~[]~[]~[]~[]~[]~[];7~stop~~~[]~[]~[]~[]~[]~[];"
            )
    }

    fn check(stream: &str) -> Option<Vec<(u32, usize)>> {
        let input = Input::new(1, 0, "p0,p1,p2.9,p3.9,b4.9,t5.9,t6,t7,", stream);
        group().check(&input, stream)
    }

    #[test]
    fn ordered_forwarding_requires_the_guard_and_both_original_parameters() {
        let evidence = stream().replace("RegisterViewId(24))~;", "RegisterViewId(24))~1:0:7;");
        assert_eq!(check(&evidence), Some(vec![(2, 0), (3, 1)]));
        for (original, changed) in [
            ("~2,~4,~;CopyI64~3,~5,", "~3,~4,~;CopyI64~2,~5,"),
            ("~3,~5,", "~2,~5,"),
            ("RegisterViewId(24)", "RegisterViewId(20)"),
            ("Unsigned(1)}~4,", "Unsigned(1)}~5,"),
            ("Unsigned(1)}", "Unsigned(2)}"),
            (
                "ValueId(2)}~Some(FunctionParameter(1))~None~;!",
                "ValueId(2)}~Some(FunctionParameter(0))~None~;!",
            ),
            ("~v2,;", "~v2,v1,;"),
        ] {
            let mutation = evidence.replace(original, changed);
            assert_ne!(mutation, evidence);
            assert!(check(&mutation).is_none(), "{original}");
        }
    }

    #[test]
    #[should_panic(expected = "missing inlined entry comparison")]
    fn omitted_callee_needs_a_group_at_every_visit() {
        let mut arguments = Arguments::parse("0 0 ");
        arguments.groups.push(Group {
            visits: 1,
            attempts: 2,
            ..group()
        });
        arguments.check_groups(|machine| machine == 1);
    }
}
