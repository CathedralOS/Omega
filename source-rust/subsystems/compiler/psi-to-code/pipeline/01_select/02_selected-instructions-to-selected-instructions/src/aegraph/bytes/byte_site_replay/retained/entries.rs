// Proves unsigned entry-parameter upper bounds at the typed Psi boundary for
// `byte_site_replay`, without certifying ABI or inlined-copy word normalization.
use super::{sealed, source};
use semantic_vocabulary::{
    CallableInvocationSite, IntegerSign, IntegerValue, InvocationSite, MachineId, ScalarType,
    ValueId,
};
use terminal_psi::execution::callable_reach::{
    CallableInvocationTarget, ReachableCallableInvocations, ReachedCallableTarget,
};
use terminal_psi::{OperationKind, TerminalMachine, TerminalModule, Terminator};

pub(in crate::aegraph::byte_site_replay) struct Entries<'trace> {
    module: &'trace TerminalModule, // Decoded canonical Psi module for this captured trace.
    main: &'trace ReachableCallableInvocations, // Sealed reachability summary for the main root.
}

impl<'trace> Entries<'trace> {
    pub(in crate::aegraph::byte_site_replay) fn new(
        source: &'trace source::Source,
        sealed: &'trace sealed::Audit,
        owner: usize,
    ) -> Self {
        let (module, fingerprint) = source.decode();
        Self {
            module,
            main: sealed.main(owner, *fingerprint),
        }
    }

    pub(in crate::aegraph::byte_site_replay) fn proves(
        &self,
        machine: u64,
        declaration: &str,
        low: i128,
        high: i128,
    ) -> bool {
        let Some(machine) = MachineId::new(machine) else {
            return false;
        };
        let Some(callee) = self.module.machine(machine) else {
            return false;
        };
        let fields = declaration.split('~').collect::<Vec<_>>();
        let Some(slot) = fields[4]
            .strip_prefix("Some(FunctionParameter(")
            .and_then(|number| number.strip_suffix("))"))
            .and_then(|number| number.parse::<usize>().ok())
        else {
            return false;
        };
        let Some(formal) = callee.parameters.get(slot) else {
            return false;
        };
        let ScalarType::Integer(integer) = formal.scalar_type else {
            return false;
        };
        if fields[3]
            != format!(
                "EntryParameter{{source_value:{:?},parameter_index:{slot}}}",
                formal.id
            )
            || fields[2] != format!("{:?}", formal.scalar_type).replace(' ', "")
            || integer.sign() != IntegerSign::Unsigned
            || !matches!(integer.bits(), Some(8 | 16 | 32 | 64))
            || low != 0
            || high < 0
        {
            return false;
        }
        let mut proof = Proof::default();
        proof.establish((machine, slot), &|target, parameter| {
            self.parents(target, parameter, high as u128)
        })
    }

    fn parents(
        &self,
        machine: MachineId,
        slot: usize,
        maximum: u128,
    ) -> Option<Vec<(MachineId, usize)>> {
        if self.main.roots.contains(&machine) {
            return None;
        }
        let callee = self.module.machine(machine)?;
        let formal = callee.parameters.get(slot)?;
        // Count direct Psi calls independently. A missing site must not
        // make a universal bound easier to establish.
        let mut expected = 0;
        for &caller in &self.main.reached_machines {
            let body = self.module.machine(caller)?;
            expected += body
                .operations()
                .filter(|operation| {
                    operation
                        .module_invocation()
                        .is_some_and(|call| call.callee == machine)
                })
                .count();
        }
        let mut seen = 0;
        let mut parents = Vec::new();
        for reached in &self.main.invocations {
            let call = &reached.invocation;
            if !reached.targets_are_resolved() {
                return None;
            }
            if !reached.selected_machines.contains(&machine)
                && reached.target != ReachedCallableTarget::Declaration(machine)
                && call.target != CallableInvocationTarget::Machine(machine)
            {
                continue;
            }
            if reached.selected_machines != [machine]
                || reached.target != ReachedCallableTarget::Declaration(machine)
                || call.target != CallableInvocationTarget::Machine(machine)
                || call.scalar_arguments.len() != callee.parameters.len()
            {
                return None;
            }
            let CallableInvocationSite::Invocation(site @ InvocationSite::Operation(_)) = call.site
            else {
                return None;
            };
            let caller = self.module.machine(reached.caller)?;
            source::check_site(caller, call, site);
            let actual = call.scalar_arguments[slot];
            let mut values = caller.scalar_values().filter(|value| value.id == actual);
            if !values
                .next()
                .is_some_and(|value| value.scalar_type == formal.scalar_type)
                || values.next().is_some()
            {
                return None;
            }
            seen += 1;
            if literal(caller, actual).is_some_and(|value| value <= maximum)
                || guarded(caller, call.position.0, actual, maximum)
            {
                continue;
            }
            let parent = caller
                .parameters
                .iter()
                .position(|value| value.id == actual)?;
            if !parents.contains(&(reached.caller, parent)) {
                parents.push((reached.caller, parent));
            }
        }
        (seen != 0 && seen == expected).then_some(parents)
    }
}

type Parameter = (MachineId, usize);

#[derive(Default)]
struct Proof {
    path: Vec<Parameter>, // Active DFS stack; caps forwarding depth at 32 and rejects cycles.
    established: Vec<Parameter>, // Parameters already proved for the current bound.
}

impl Proof {
    // A shared forwarding chain is proved once for this bound. A cycle
    // cannot use its own parameter as evidence.
    fn establish(
        &mut self,
        parameter: Parameter,
        inputs: &impl Fn(MachineId, usize) -> Option<Vec<Parameter>>,
    ) -> bool {
        if self.established.contains(&parameter) {
            return true;
        }
        if self.path.len() >= 32 || self.path.contains(&parameter) {
            return false;
        }
        let Some(parents) = inputs(parameter.0, parameter.1) else {
            return false;
        };
        self.path.push(parameter);
        let proven = parents
            .into_iter()
            .all(|parent| self.establish(parent, inputs));
        self.path.pop();
        if proven {
            self.established.push(parameter);
        }
        proven
    }
}

fn literal(machine: &TerminalMachine, value: ValueId) -> Option<u128> {
    let OperationKind::IntegerConstant {
        value: IntegerValue::Unsigned(bits),
    } = source::definition(machine, value)?
    else {
        return None;
    };
    Some(*bits)
}

// The call must have exactly one incoming edge, namely the true arm of
// an unsigned comparison on the actual argument. Reject joins and entry.
fn guarded(
    machine: &TerminalMachine,
    block: semantic_vocabulary::BlockId,
    actual: ValueId,
    maximum: u128,
) -> bool {
    if block == machine.entry
        || !machine.crash_routes.is_empty()
        || machine
            .operations()
            .any(|operation| operation.suspension_crossing.is_some())
    {
        return false;
    }
    let mut incoming = machine.blocks.iter().flat_map(|prior| {
        prior
            .terminator
            .scalar_arguments_to(block)
            .map(move |_| prior)
    });
    let Some(prior) = incoming.next() else {
        return false;
    };
    if incoming.next().is_some() || prior.id == block {
        return false;
    }
    let Terminator::Conditional {
        condition,
        when_true,
        ..
    } = &prior.terminator
    else {
        return false;
    };
    if when_true.target != block {
        return false;
    }
    let Some(test) = source::definition(machine, *condition) else {
        return false;
    };
    proves_upper_bound(test, actual, maximum, |operand| literal(machine, operand))
}

fn proves_upper_bound(
    test: &OperationKind,
    actual: ValueId,
    maximum: u128,
    constant: impl FnOnce(ValueId) -> Option<u128>,
) -> bool {
    if let OperationKind::IntegerLessOrEqual { left, right } = test {
        *left == actual && constant(*right).is_some_and(|limit| limit <= maximum)
    } else if let OperationKind::IntegerLessThan { left, right } = test {
        *left == actual && constant(*right).is_some_and(|limit| limit != 0 && limit - 1 <= maximum)
    } else {
        false
    }
}

#[test]
fn only_a_bound_on_the_actual_unsigned_argument_is_evidence() {
    let actual = ValueId::new(1).unwrap();
    let limit = ValueId::new(2).unwrap();
    let other = ValueId::new(3).unwrap();
    let check = |test, maximum| {
        proves_upper_bound(&test, actual, maximum, |operand| {
            (operand == limit).then_some(15)
        })
    };
    let inclusive = |left, right| OperationKind::IntegerLessOrEqual { left, right };
    assert!(check(inclusive(actual, limit), 15));
    assert!(!check(inclusive(actual, limit), 14));
    assert!(!check(inclusive(other, limit), 15));
    assert!(!check(inclusive(limit, actual), 15));
    assert!(!check(inclusive(actual, other), 15));
    let strict = OperationKind::IntegerLessThan {
        left: actual,
        right: limit,
    };
    assert!(!proves_upper_bound(&strict, actual, 15, |_| Some(0)));
    assert!(check(strict, 14));
}

#[test]
fn every_forwarded_parameter_needs_an_independent_source() {
    let caller = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let check = |last: Option<Vec<Parameter>>| {
        Proof::default().establish((callee, 0), &|machine, slot| {
            if machine == callee {
                Some(vec![(caller, 0), (caller, 1)])
            } else if slot == 0 {
                Some(Vec::new())
            } else {
                last.clone()
            }
        })
    };
    assert!(check(Some(vec![(caller, 0)])));
    assert!(!check(None));
    assert!(!check(Some(vec![(callee, 0)])));
    assert!(!check(Some(vec![(caller, 1)])));
}
