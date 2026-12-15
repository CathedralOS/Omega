//! Decode the captured canonical Psi once. A substitution needs a typed
//! identity chain, independently of selected register and contract labels.
use semantic_vocabulary::ValueId;
use terminal_psi::{OperationKind, TerminalMachine, TerminalModule};

#[derive(Default)]
pub(super) struct Source {
    length: Option<usize>,
    bytes: Vec<u8>,
}

impl Source {
    pub(super) fn record(&mut self, line: &str) {
        let mut fields = line.split(' ');
        match fields.next().unwrap() {
            "DAGPSI1" => {
                let length = fields.next().unwrap().parse::<usize>().unwrap();
                assert!(
                    length > 0 && self.length.replace(length).is_none(),
                    "duplicate or empty Psi"
                );
            }
            "DAGPSICHUNK1" => {
                let remaining = self.length.expect("missing Psi header") - self.bytes.len();
                assert!(remaining > 0);
                assert_eq!(
                    fields.next().unwrap(),
                    (self.bytes.len() / 4096).to_string(),
                    "wrong Psi chunk index"
                );
                let hex = fields.next().unwrap();
                assert_eq!(hex.len(), remaining.min(4096) * 2, "wrong Psi chunk size");
                assert!(hex.bytes().all(|byte| byte.is_ascii_hexdigit()));
                for start in (0..hex.len()).step_by(2) {
                    self.bytes
                        .push(u8::from_str_radix(&hex[start..start + 2], 16).unwrap());
                }
            }
            _ => panic!("unknown Psi record"),
        }
        assert!(fields.next().is_none());
    }

    pub(super) fn decode(&self) -> (TerminalModule, [u8; 32]) {
        assert_eq!(
            self.length,
            Some(self.bytes.len()),
            "missing or incomplete Psi"
        );
        let module = terminal_wire::decode_module(&self.bytes).expect("invalid captured Psi");
        let fingerprint = terminal_wire::sealing::encoded_fingerprint(&module, &self.bytes);
        (module, *fingerprint.as_bytes())
    }
}

pub(super) fn check_site(
    machine: &TerminalMachine,
    invocation: &terminal_psi::execution::callable_reach::CallableInvocation,
    site: semantic_vocabulary::InvocationSite,
) {
    use semantic_vocabulary::InvocationSite;
    use terminal_psi::execution::callable_reach::CallableInvocationTarget;
    let values: &[ValueId] = match site {
        InvocationSite::Operation(id) => {
            assert_eq!(invocation.operation, Some(id));
            let operation = machine.operation(id).expect("missing Psi call");
            assert!(
                operation.suspension_crossing.is_none(),
                "unverified suspension crossing"
            );
            if let Some(call) = operation.module_invocation() {
                assert_eq!(
                    invocation.target,
                    CallableInvocationTarget::Machine(call.callee),
                    "wrong Psi callee"
                );
                call.arguments
            } else if let OperationKind::BoundaryCall {
                boundary,
                arguments,
                ..
            } = &operation.kind
            {
                assert_eq!(invocation.boundary, Some(*boundary));
                arguments
            } else {
                panic!("unsupported Psi invocation")
            }
        }
        InvocationSite::ExternalCompletion(edge) => {
            assert!(invocation.operation.is_none());
            machine
                .blocks
                .iter()
                .find_map(|block| {
                    if let terminal_psi::Terminator::ExternalCompletion {
                        edge: owner,
                        boundary,
                        arguments,
                        ..
                    } = &block.terminator
                        && *owner == edge
                    {
                        assert_eq!(invocation.boundary, Some(*boundary));
                        Some(arguments.as_slice())
                    } else {
                        None
                    }
                })
                .expect("missing Psi completion")
        }
        _ => panic!("unsupported call site"),
    };
    assert_eq!(
        values, invocation.scalar_arguments,
        "sealed arguments disagree with Psi"
    );
}

fn definition(machine: &TerminalMachine, value: ValueId) -> Option<&OperationKind> {
    machine
        .operations()
        .find(|operation| {
            operation
                .result
                .as_scalar()
                .is_some_and(|result| result.id == value)
        })
        .map(|operation| &operation.kind)
}

// Walk backwards from the authored value. A block parameter may be
// replaced only if every incoming edge supplies the same representative.
// A cycle or a missing edge yields no evidence.
pub(super) fn equivalent(
    machine: &TerminalMachine,
    original: ValueId,
    selected: ValueId,
    kind: &str,
) -> bool {
    let mut pending = vec![original];
    let mut seen = Vec::new();
    let Some(ty) = machine
        .scalar_values()
        .find(|row| row.id == selected)
        .map(|row| row.scalar_type)
    else {
        return false;
    };
    if format!("{ty:?}").replace(' ', "") != kind {
        return false;
    }
    while let Some(value) = pending.pop() {
        if value == selected {
            continue;
        }
        if seen.contains(&value)
            || !machine
                .scalar_values()
                .any(|row| row.id == value && row.scalar_type == ty)
        {
            return false;
        }
        seen.push(value);
        match definition(machine, value) {
            Some(OperationKind::ScalarRepresentationView {
                operand,
                landing_obligation: None,
            }) => pending.push(*operand),
            Some(
                source @ (OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }),
            ) if definition(machine, selected) == Some(source) => {}
            None => {
                let Some((block, slot)) = machine.blocks.iter().find_map(|block| {
                    block
                        .parameters
                        .iter()
                        .position(|row| row.id == value)
                        .map(|slot| (block, slot))
                }) else {
                    return false;
                };
                if block.id == machine.entry {
                    return false;
                }
                let mut incoming = machine
                    .blocks
                    .iter()
                    .flat_map(|prior| prior.terminator.scalar_arguments_to(block.id));
                let Some(&first) = incoming.next().and_then(|edge| edge.get(slot)) else {
                    return false;
                };
                if !incoming.all(|edge| edge.get(slot) == Some(&first)) {
                    return false;
                }
                pending.push(first);
            }
            _ => return false,
        }
    }
    true
}

pub(super) fn explain(machine: &TerminalMachine, value: ValueId) -> String {
    format!(
        "{value:?} {:?} {:?}",
        machine.scalar_values().find(|row| row.id == value),
        definition(machine, value)
    )
}
