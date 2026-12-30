// Lazily decodes the captured canonical Psi module for `byte_site_replay` so
// scalar substitutions can be checked against typed value identity chains.
use semantic_vocabulary::{ScalarType, ValueId};
use terminal_psi::{OperationKind, TerminalMachine, TerminalModule};

#[derive(Default)]
pub(in crate::aegraph::byte_site_replay) struct Source {
    decoded: std::cell::OnceCell<(TerminalModule, [u8; 32])>, // Cached decoded module and its encoded fingerprint.
    length: Option<usize>, // Expected total byte length from `DAGPSI1`; must match `bytes.len()`.
    bytes: Vec<u8>,        // Reassembled canonical Psi wire bytes from `DAGPSICHUNK1` records.
}

#[test]
fn committed_traces_embed_current_psi() {
    use std::io::{BufRead, BufReader, Read};

    let mut directories =
        vec![std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/byte_oracle")];
    let mut checked = 0;
    while let Some(directory) = directories.pop() {
        for entry in std::fs::read_dir(directory).unwrap() {
            let entry = entry.unwrap();
            if entry.file_type().unwrap().is_dir() {
                directories.push(entry.path());
            } else if entry.file_name().to_string_lossy().ends_with(".trace.gz") {
                let file = std::fs::File::open(entry.path()).unwrap();
                let trace = flate2::read::MultiGzDecoder::new(file).take(16 * 1024 * 1024);
                let mut source = Source::default();
                for line in BufReader::new(trace).lines() {
                    let line = line.unwrap();
                    if line.starts_with("DAGPSI1 ") || line.starts_with("DAGPSICHUNK1 ") {
                        source.record(&line);
                    }
                }
                assert_eq!(
                    source.bytes.get(8..10),
                    Some(
                        &u16::try_from(terminal_wire::FORMAT_MARKER)
                            .unwrap()
                            .to_le_bytes()[..]
                    ),
                    "regenerate {} with the current Psi encoder",
                    entry.path().display()
                );
                source.decode();
                checked += 1;
            }
        }
    }
    assert!(checked > 0, "missing byte-oracle captures");
}

impl Source {
    pub(in crate::aegraph::byte_site_replay) fn record(&mut self, line: &str) {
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

    pub(in crate::aegraph::byte_site_replay) fn decode(&self) -> &(TerminalModule, [u8; 32]) {
        self.decoded.get_or_init(|| {
            assert_eq!(
                self.length,
                Some(self.bytes.len()),
                "missing or incomplete Psi"
            );
            let module = terminal_wire::decode_module(&self.bytes).expect("invalid captured Psi");
            let fingerprint = terminal_wire::sealing::encoded_fingerprint(&module, &self.bytes);
            (module, *fingerprint.as_bytes())
        })
    }
}

pub(in crate::aegraph::byte_site_replay) fn check_site(
    machine: &TerminalMachine,
    invocation: &terminal_psi::execution::callable_reach::CallableInvocation,
    site: semantic_vocabulary::InvocationSite,
) {
    use semantic_vocabulary::InvocationSite;
    use terminal_psi::execution::callable_reach::CallableInvocationTarget;
    let (block, offset) = invocation.position;
    let offset = offset as usize;
    let block = machine.block(&block).expect("missing Psi call block");
    let values: &[ValueId] = match site {
        InvocationSite::Operation(id) => {
            assert_eq!(invocation.operation, Some(id));
            let operation = block.operations.get(offset).expect("missing Psi call");
            assert_eq!(operation.id, id, "wrong Psi call position");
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
            assert_eq!(offset, block.operations.len());
            let terminal_psi::Terminator::ExternalCompletion {
                edge: owner,
                boundary,
                arguments,
                ..
            } = &block.terminator
            else {
                panic!("missing Psi completion")
            };
            assert_eq!(edge, *owner);
            assert_eq!(invocation.boundary, Some(*boundary));
            assert_eq!(invocation.target, CallableInvocationTarget::Opaque);
            arguments
        }
        InvocationSite::InvokeNoNormal(edge) => {
            assert!(invocation.operation.is_none() && invocation.boundary.is_none());
            assert_eq!(offset, block.operations.len());
            let terminal_psi::Terminator::InvokeNoNormal {
                edge: owner,
                callee,
                arguments,
                ..
            } = &block.terminator
            else {
                panic!("missing nonreturning Psi call")
            };
            assert_eq!(edge, *owner);
            assert_eq!(
                invocation.target,
                CallableInvocationTarget::Machine(*callee)
            );
            arguments
        }
        InvocationSite::Cleanup { .. } => {
            panic!("unsupported call site")
        }
    };
    assert_eq!(
        values, invocation.scalar_arguments,
        "sealed arguments disagree with Psi"
    );
}

pub(in crate::aegraph::byte_site_replay) fn definition(
    machine: &TerminalMachine,
    value: ValueId,
) -> Option<&OperationKind> {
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

// Comparing two snapshots alone would accept the same wrong copy in both.
pub(super) fn check_root(machine: &TerminalMachine, root: &super::super::bindings::CallSource) {
    use super::super::bindings::Definition;
    use semantic_vocabulary::IntegerValue;
    let expected = ValueId::new(root.expected).unwrap();
    let actual = ValueId::new(root.actual).unwrap();
    let mut input = expected;
    // A widening of an already normalized integer leaves its word intact.
    // Follow only the operand named by Psi, never another same-width value.
    for _ in 0..machine.scalar_values().count() {
        if input == actual {
            break;
        }
        match definition(machine, input) {
            Some(
                OperationKind::IntegerWiden { operand }
                | OperationKind::ScalarRepresentationView {
                    operand,
                    landing_obligation: None,
                },
            ) => input = *operand,
            _ => break,
        }
    }
    if let Definition::Literal(word) = root.definition {
        // Selection can share the same word across distinct typed constants.
        let original = match definition(machine, input) {
            Some(OperationKind::IntegerConstant {
                value: IntegerValue::Signed(value),
            }) => i64::try_from(*value).unwrap() as u64,
            Some(OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(value),
            }) => u64::try_from(*value).unwrap(),
            Some(OperationKind::BooleanConstant { value }) => u64::from(*value),
            _ => panic!(
                "unproved scalar materialization {}",
                explain(machine, input)
            ),
        };
        assert_eq!(word, original, "wrong materialized Psi scalar");
    } else {
        assert!(
            input == actual || equivalent(machine, expected, actual, &root.kind),
            "unproved scalar copy from {} to {}",
            explain(machine, actual),
            explain(machine, expected)
        );
    }
}

fn trace_type_matches(ty: ScalarType, kind: &str) -> bool {
    format!("{ty:?}").replace(' ', "") == kind
}

#[test]
fn boolean_trace_requires_an_exact_width() {
    let byte = ScalarType::boolean_storage_type(8).unwrap();
    assert!(!trace_type_matches(byte, "Boolean"));
    assert!(!trace_type_matches(byte, "BooleanBits(BooleanWidth(1))"));
    assert!(trace_type_matches(byte, "BooleanBits(BooleanWidth(8))"));
}

// Walk backwards from the authored value. A block parameter may be
// replaced only if every incoming edge supplies the same representative.
// A self transfer preserves the incoming value. Require an independent
// initializer and reject other cycles.
pub(in crate::aegraph::byte_site_replay) fn equivalent(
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
    if !trace_type_matches(ty, kind) {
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
                let incoming = machine
                    .blocks
                    .iter()
                    .flat_map(|prior| prior.terminator.scalar_arguments_to(block.id))
                    .map(|edge| edge.get(slot).copied());
                let Some(source) = invariant_input(value, incoming) else {
                    return false;
                };
                pending.push(source);
            }
            _ => return false,
        }
    }
    true
}

fn invariant_input(
    value: ValueId,
    incoming: impl Iterator<Item = Option<ValueId>>,
) -> Option<ValueId> {
    let mut representative = None;
    for argument in incoming {
        let argument = argument?;
        if argument == value {
            continue;
        }
        if representative.is_some_and(|prior| prior != argument) {
            return None;
        }
        representative = Some(argument);
    }
    representative
}

pub(super) fn explain(machine: &TerminalMachine, value: ValueId) -> String {
    let incoming = machine
        .blocks
        .iter()
        .filter_map(|block| {
            let slot = block.parameters.iter().position(|row| row.id == value)?;
            Some((
                block.id,
                machine
                    .blocks
                    .iter()
                    .flat_map(|prior| prior.terminator.scalar_arguments_to(block.id))
                    .map(|args| args.get(slot))
                    .collect::<Vec<_>>(),
            ))
        })
        .collect::<Vec<_>>();
    format!(
        "{value:?} {incoming:?} {:?} {:?}",
        machine.scalar_values().find(|row| row.id == value),
        definition(machine, value)
    )
}

#[test]
fn a_loop_argument_needs_an_initializer_and_every_back_edge() {
    let parameter = ValueId::new(4).unwrap();
    let initial = Some(ValueId::new(2).unwrap());
    let other = Some(ValueId::new(3).unwrap());
    let carry = Some(parameter);
    assert_eq!(
        invariant_input(parameter, [carry, initial, carry, initial].into_iter()),
        initial
    );
    for invalid in [
        vec![],
        vec![carry],
        vec![initial, None],
        vec![initial, carry, other],
    ] {
        assert_eq!(invariant_input(parameter, invalid.into_iter()), None);
    }
}
