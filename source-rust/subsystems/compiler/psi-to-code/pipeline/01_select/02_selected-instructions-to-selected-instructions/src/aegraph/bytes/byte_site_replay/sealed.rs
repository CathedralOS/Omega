// Cross-checks captured `DAGREACH1`/`DAGINVOKE1` rows against the sealed
// `DAGSEALED1` execution bytes independently of the selector.
use psi_declaration_encoding::invocations::decode_callable_invocations;
use semantic_vocabulary::MachineId;
use std::sync::Arc;
use terminal_psi::execution::callable_reach::{
    ReachableCallableInvocation, ReachableCallableInvocations, ReachedCallableTarget,
};
use wire::digest_encoder::DomainDigestEncoder;

// @Volatile: must match the domain prefix and fixed header layout written by
// `execution.encode` in `byte_sites/invocations.rs`.
const DOMAIN: &[u8] = b"omega.native-execution-facts.v2\0";

#[derive(Default)]
pub(super) struct Audit {
    enabled: bool,      // Only audits when `OMEGA_DAG_INVOCATIONS=1` records are expected.
    inputs: Vec<Input>, // One per captured `DAGEXEC1` compilation unit, keyed by serial.
}

struct Input {
    serial: usize,                              // Stage serial from `DAGSTAGE1`.
    target: usize,                              // Index into `super::TARGETS`.
    header: Option<Header>,                     // Parsed `DAGEXEC1` header; set once before chunks.
    fingerprint: Option<[u8; 32]>, // Encoded Psi fingerprint extracted from the sealed header.
    bodies: Option<Arc<str>>,      // Raw `DAGBODY1` body-protection flags.
    entry: Option<MachineId>,      // Main entry machine ID decoded from the sealed bytes.
    protected: Vec<u64>, // Sorted deduplicated root and non-declaration target machine IDs.
    decoded: bool,       // True once all `DAGSEALED1` chunks have been unpacked.
    bytes: Vec<u8>,      // In-flight chunk buffer; cleared once `decoded` flips true.
    scopes: Vec<Scope>,  // Remaining reachability scopes in stack order (main on top).
    main: Option<ReachableCallableInvocations>, // Retained main scope after its rows are verified.
    calls: usize,        // Total `DAGINVOKE1` rows checked across all scopes.
    slots: usize,        // Total scalar argument slots checked across all scopes.
    unresolved: usize,   // Count of invocations whose targets were not resolved.
    opaque_with_boundary: usize, // Count of opaque invocations carrying a boundary ID.
}

struct Header {
    entries: usize,     // Number of independent entry roots beyond `entry`.
    length: usize,      // Exact expected byte length of the sealed payload.
    identity: Arc<str>, // Debug-formatted digest over the full sealed byte slice.
}

struct Scope {
    name: Arc<str>,                            // `"main"` or the numeric entry machine ID.
    invocations: ReachableCallableInvocations, // Ground-truth invocations decoded from `DAGSEALED1`.
    started: bool,                             // True after `DAGREACH1` opens this scope.
    next: usize, // Next expected `DAGINVOKE1` index within `invocations`.
}

fn number(bytes: &mut &[u8]) -> u64 {
    u64::from_le_bytes(bytes.split_off(..8).unwrap().try_into().unwrap())
}

fn summary(bytes: &mut &[u8], root: MachineId, name: Arc<str>) -> Scope {
    let length = usize::try_from(number(bytes)).unwrap();
    let encoded = bytes.split_off(..length).unwrap();
    let invocations = decode_callable_invocations(encoded).expect("invalid invocation encoding");
    let roots = &invocations.roots;
    let reached = &invocations.reached_machines;
    assert!(roots.windows(2).all(|pair| pair[0] < pair[1]));
    assert!(roots.binary_search(&root).is_ok(), "missing execution root");
    assert!(reached.windows(2).all(|pair| pair[0] < pair[1]));
    assert!(roots.iter().all(|root| reached.binary_search(root).is_ok()));
    assert!(
        invocations
            .invocations
            .windows(2)
            .all(|pair| (pair[0].caller, pair[0].invocation.site)
                < (pair[1].caller, pair[1].invocation.site)),
        "unordered or duplicate invocation"
    );
    for call in &invocations.invocations {
        assert!(
            reached.binary_search(&call.caller).is_ok(),
            "unreachable caller"
        );
        assert!(
            call.selected_machines
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        );
    }
    Scope {
        name,
        invocations,
        started: false,
        next: 0,
    }
}

fn unpack(header: &Header, mut bytes: &[u8]) -> (MachineId, Vec<Scope>) {
    assert_eq!(bytes.len(), header.length, "incomplete execution bytes");
    let mut digest = DomainDigestEncoder::new(b"");
    digest.raw(bytes);
    assert_eq!(
        format!("{:?}", digest.finish()),
        header.identity.as_ref(),
        "wrong execution digest"
    );
    bytes = bytes.strip_prefix(DOMAIN).expect("wrong execution domain");
    // Psi fingerprint and vocabulary, unit, work marker, selection
    // identity, and budget. They participate in the digest but are not
    // independently authenticated here.
    bytes = &bytes[32 + 2 + 32 + 4 + 32 + 40..];
    let entry = MachineId::new(number(&mut bytes)).unwrap();
    let main = summary(&mut bytes, entry, Arc::from("main"));
    let count = number(&mut bytes);
    assert_eq!(count, header.entries as u64);
    assert_eq!(
        header.entries,
        main.invocations.roots.len() - 1,
        "missing independent entry"
    );
    let mut scopes = Vec::new();
    for &root in &main.invocations.roots {
        if root == entry {
            continue;
        }
        assert_eq!(number(&mut bytes), root.get(), "wrong entry order");
        scopes.push(summary(&mut bytes, root, Arc::from(root.get().to_string())));
    }
    assert!(bytes.is_empty(), "trailing execution bytes");
    scopes.reverse();
    scopes.push(main);
    (entry, scopes)
}

fn check_call(
    call: &ReachableCallableInvocation,
    fields: &mut std::str::Split<'_, char>,
    columns: &mut std::str::Split<'_, char>,
) {
    let invocation = &call.invocation;
    assert_eq!(fields.next().unwrap(), call.caller.get().to_string());
    assert_eq!(
        fields.next().unwrap(),
        invocation.scalar_arguments.len().to_string()
    );
    let actuals = fields.next().unwrap();
    assert!(actuals.is_empty() || actuals.ends_with(','));
    assert!(
        actuals.split_terminator(',').eq(invocation
            .scalar_arguments
            .iter()
            .map(|value| value.get().to_string())),
        "wrong ordered scalar arguments"
    );
    for expected in [
        format!("{:?}", invocation.site),
        format!("{:?}", invocation.operation),
        format!("{:?}", invocation.boundary),
        format!("{:?}", invocation.target),
        format!("{:?}", call.target),
        format!("{:?}", call.selected_machines),
        format!("{:?}", invocation.successor),
        format!("{:?}", invocation.position),
    ] {
        assert_eq!(columns.next().unwrap(), expected, "wrong invocation field");
    }
}

impl Input {
    fn new(serial: usize, target: usize) -> Self {
        Self {
            serial,
            target,
            header: None,
            fingerprint: None,
            bodies: None,
            entry: None,
            protected: Vec::new(),
            decoded: false,
            bytes: Vec::new(),
            scopes: Vec::new(),
            main: None,
            calls: 0,
            slots: 0,
            unresolved: 0,
            opaque_with_boundary: 0,
        }
    }

    fn record(
        &mut self,
        tag: &str,
        mut fields: std::str::Split<'_, char>,
        mut columns: std::str::Split<'_, char>,
    ) {
        match tag {
            "DAGBODY1" => {
                assert!(
                    self.bodies
                        .replace(Arc::from(fields.by_ref().collect::<Vec<_>>().join(" ")))
                        .is_none(),
                    "duplicate body protections"
                );
            }
            "DAGEXEC1" => {
                assert!(self.header.is_none(), "duplicate execution header");
                let entries = fields
                    .next()
                    .unwrap()
                    .parse()
                    .expect("unavailable execution evidence");
                let length = fields.next().unwrap().parse().unwrap();
                let identity = Arc::from(columns.next().unwrap());
                let target = columns.next().unwrap();
                assert!(
                    target::NativeTarget::hosted_targets()
                        .iter()
                        .any(|candidate| format!("{candidate:?}") == target
                            && super::target(&format!("{:?}", candidate.architecture))
                                == self.target),
                    "foreign execution target"
                );
                self.header = Some(Header {
                    entries,
                    length,
                    identity,
                });
            }
            "DAGSEALED1" => {
                let header = self.header.as_ref().expect("missing execution header");
                assert!(!self.decoded, "chunk after decoding");
                let index = fields.next().unwrap().parse::<usize>().unwrap();
                let offset = self.bytes.len();
                assert!(
                    offset < header.length && offset.is_multiple_of(4096) && index == offset / 4096,
                    "wrong chunk index"
                );
                let chunk = fields.next().unwrap();
                assert_eq!(
                    chunk.len(),
                    2 * (header.length - offset).min(4096),
                    "wrong chunk size"
                );
                assert!(chunk.bytes().all(|byte| byte.is_ascii_hexdigit()));
                for start in (0..chunk.len()).step_by(2) {
                    self.bytes
                        .push(u8::from_str_radix(&chunk[start..start + 2], 16).unwrap());
                }
                if self.bytes.len() == header.length {
                    let (entry, scopes) = unpack(header, &self.bytes);
                    self.entry = Some(entry);
                    for scope in &scopes {
                        self.protected
                            .extend(scope.invocations.roots.iter().map(|machine| machine.get()));
                        for call in &scope.invocations.invocations {
                            if !matches!(call.target, ReachedCallableTarget::Declaration(_)) {
                                self.protected.extend(
                                    call.selected_machines.iter().map(|machine| machine.get()),
                                );
                            }
                        }
                    }
                    self.protected.sort_unstable();
                    self.protected.dedup();
                    self.scopes = scopes;
                    self.fingerprint = Some(
                        self.bytes[DOMAIN.len()..DOMAIN.len() + 32]
                            .try_into()
                            .unwrap(),
                    );
                    self.decoded = true;
                    self.bytes = Vec::new();
                }
            }
            "DAGREACH1" | "DAGINVOKE1" => {
                let scope = self
                    .scopes
                    .last_mut()
                    .expect("unexpected invocation projection");
                assert_eq!(
                    fields.next().unwrap(),
                    scope.name.as_ref(),
                    "wrong entry scope"
                );
                let rows = &scope.invocations.invocations;
                if tag == "DAGREACH1" {
                    assert!(!scope.started, "duplicate reachability header");
                    scope.started = true;
                    assert_eq!(fields.next().unwrap(), rows.len().to_string());
                    let slots = rows
                        .iter()
                        .map(|call| call.invocation.scalar_arguments.len())
                        .sum::<usize>();
                    assert_eq!(fields.next().unwrap(), slots.to_string());
                    assert_eq!(
                        columns.next().unwrap(),
                        format!("{:?}", scope.invocations.roots)
                    );
                    assert_eq!(
                        columns.next().unwrap(),
                        format!("{:?}", scope.invocations.reached_machines)
                    );
                    self.slots += slots;
                } else {
                    assert!(scope.started, "missing reachability header");
                    assert_eq!(
                        fields.next().unwrap(),
                        scope.next.to_string(),
                        "wrong invocation index"
                    );
                    let call = &rows[scope.next];
                    check_call(call, &mut fields, &mut columns);
                    self.unresolved += usize::from(!call.targets_are_resolved());
                    self.opaque_with_boundary += usize::from(
                        matches!(call.target, ReachedCallableTarget::Opaque)
                            && call.invocation.boundary.is_some(),
                    );
                    scope.next += 1;
                    self.calls += 1;
                }
                if scope.next == rows.len() {
                    let scope = self.scopes.pop().unwrap();
                    if scope.name.as_ref() == "main" {
                        self.main = Some(scope.invocations);
                    }
                }
            }
            _ => panic!("unknown execution row"),
        }
        assert!(
            fields.next().is_none() && columns.next().is_none(),
            "extra execution field"
        );
    }
}

impl Audit {
    pub(super) fn enable(&mut self) {
        self.enabled = true;
    }
    pub(super) fn input(&mut self, serial: usize, target: usize) {
        if self.enabled {
            self.inputs.push(Input::new(serial, target));
        }
    }
    pub(super) fn record(&mut self, line: &str) {
        if !self.enabled {
            return;
        }
        let mut columns = line.split('\t');
        let mut fields = columns.next().unwrap().split(' ');
        let tag = fields.next().unwrap();
        let serial = fields.next().unwrap().parse::<usize>().unwrap();
        self.inputs
            .iter_mut()
            .find(|input| input.serial == serial)
            .expect("foreign execution owner")
            .record(tag, fields, columns);
    }
    pub(super) fn main(
        &self,
        serial: usize,
        fingerprint: [u8; 32],
    ) -> &ReachableCallableInvocations {
        let input = self
            .inputs
            .iter()
            .find(|input| input.serial == serial)
            .unwrap();
        assert_eq!(
            input.header.as_ref().unwrap().entries,
            0,
            "independent entry needs separate call coverage"
        );
        assert_eq!(
            input.fingerprint,
            Some(fingerprint),
            "wrong Psi fingerprint"
        );
        input
            .main
            .as_ref()
            .expect("missing main invocation inventory")
    }
    pub(super) fn body_protections(&self, serial: usize) -> Option<(u64, &str, &[u64])> {
        if !self.enabled {
            return None;
        }
        let input = self.inputs.iter().find(|row| row.serial == serial).unwrap();
        assert!(
            input.decoded && input.scopes.is_empty(),
            "incomplete execution inventory"
        );
        assert_eq!(
            input.unresolved, 0,
            "unresolved indirect target during body removal"
        );
        Some((
            input.entry.unwrap().get(),
            input.bodies.as_deref().expect("missing body protections"),
            &input.protected,
        ))
    }

    pub(super) fn finish(self) {
        if !self.enabled {
            return;
        }
        assert!(!self.inputs.is_empty(), "missing execution inputs");
        for input in self.inputs {
            let header = input.header.expect("missing execution inventory");
            assert!(
                input.decoded && input.scopes.is_empty(),
                "incomplete execution inventory"
            );
            eprintln!(
                "DAG sealed invocations {} serial={} entries={} calls={} slots={} unresolved={} opaque_with_boundary={}",
                super::TARGETS[input.target],
                input.serial,
                header.entries,
                input.calls,
                input.slots,
                input.unresolved,
                input.opaque_with_boundary
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use psi_declaration_encoding::invocations::encode_callable_invocations;
    use semantic_vocabulary::{
        BlockId, CallableInvocationSite, InvocationSite, OperationId, ValueId,
    };
    use terminal_psi::execution::callable_reach::{CallableInvocation, CallableInvocationTarget};

    fn fixture() -> Vec<String> {
        let entry = MachineId::new(1).unwrap();
        let other = MachineId::new(2).unwrap();
        let operation = OperationId::new(3).unwrap();
        let first = ValueId::new(5).unwrap();
        let second = ValueId::new(7).unwrap();
        let call = ReachableCallableInvocation {
            caller: entry,
            invocation: CallableInvocation {
                site: CallableInvocationSite::Invocation(InvocationSite::Operation(operation)),
                operation: Some(operation),
                boundary: None,
                position: (BlockId::new(1).unwrap(), 4),
                successor: None,
                target: CallableInvocationTarget::Machine(other),
                scalar_arguments: vec![first, second, first],
                structural_arguments: vec![],
                structural_actual_types: vec![],
            },
            target: ReachedCallableTarget::Declaration(other),
            selected_machines: vec![other],
        };
        let mut bytes = DOMAIN.to_vec();
        bytes.extend([0; 32 + 2 + 32 + 4 + 32 + 40]);
        for (machine, roots, calls) in [
            (entry, vec![entry, other], vec![call]),
            (other, vec![other], vec![]),
        ] {
            if machine == other {
                bytes.extend(1u64.to_le_bytes());
            }
            bytes.extend(machine.get().to_le_bytes());
            let encoded = encode_callable_invocations(&ReachableCallableInvocations {
                reached_machines: roots.clone(),
                roots,
                invocations: calls,
                inputs: vec![],
            })
            .unwrap();
            bytes.extend((encoded.len() as u64).to_le_bytes());
            bytes.extend_from_slice(&encoded);
        }
        let mut digest = DomainDigestEncoder::new(b"");
        digest.raw(&bytes);
        use std::fmt::Write;
        let mut chunk = String::new();
        for byte in &bytes {
            write!(chunk, "{byte:02x}").unwrap();
        }
        vec![
            format!("DAGEXEC1 0 1 {}\t{:?}\tNativeTarget {{ architecture: Aarch64, object_format: Elf, pointer_size: 8, pointer_alignment: 8 }}",bytes.len(),digest.finish()),
            format!("DAGSEALED1 0 0 {chunk}"),
            "DAGREACH1 0 main 1 3\t[MachineId(1), MachineId(2)]\t[MachineId(1), MachineId(2)]".into(),
            "DAGINVOKE1 0 main 0 1 3 5,7,5,\tInvocation(Operation(OperationId(3)))\tSome(OperationId(3))\tNone\tMachine(MachineId(2))\tDeclaration(MachineId(2))\t[MachineId(2)]\tNone\t(BlockId(1), 4)".into(),
            "DAGREACH1 0 2 0 0\t[MachineId(2)]\t[MachineId(2)]".into(),
        ]
    }

    fn replay(rows: &[String]) {
        let mut audit = Audit {
            enabled: true,
            inputs: vec![],
        };
        audit.input(0, super::super::target("Aarch64"));
        for row in rows {
            audit.record(row);
        }
        audit.finish();
    }

    #[test]
    fn body_inventory_binds_the_sealed_entry_and_all_independent_roots() {
        let mut audit = Audit::default();
        audit.enable();
        audit.input(0, super::super::target("Aarch64"));
        for row in fixture() {
            audit.record(&row);
        }
        assert!(std::panic::catch_unwind(|| audit.body_protections(0)).is_err());
        let row = "DAGBODY1 0 1 1:1:1:0:0:0 2:1:1:0:0:0";
        audit.record(row);
        let (entry, _, protected) = audit.body_protections(0).unwrap();
        assert_eq!(entry, 1);
        assert_eq!(protected, [1, 2]);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| audit.record(row))).is_err()
        );
    }
    #[test]
    fn independent_entry_and_ordered_invocation_are_required() {
        let rows = fixture();
        replay(&rows);
        for index in 0..rows.len() {
            let mut changed = rows.clone();
            changed.remove(index);
            assert!(std::panic::catch_unwind(|| replay(&changed)).is_err());
            let mut changed = rows.clone();
            changed.insert(index, rows[index].clone());
            assert!(std::panic::catch_unwind(|| replay(&changed)).is_err());
        }
    }

    #[test]
    fn bytes_and_projection_must_agree() {
        let rows = fixture();
        for (index, original, changed) in [
            (0, "Aarch64", "X86_64"),
            (0, "Elf", "Unknown"),
            (0, "\t[", "\t[1, "),
            (1, "0 0 ", "0 1 "),
            (1, "6f6d", "6f6c"),
            (2, "1 3", "1 2"),
            (2, "[MachineId(1), ", "["),
            (3, "5,7,5,", "7,5,5,"),
            (3, "5,7,5,", "5,7,"),
            (3, "main 0 1", "main 0 2"),
            (3, "OperationId(3)", "OperationId(4)"),
            (3, "MachineId(2)", "MachineId(1)"),
            (3, "BlockId(1), 4", "BlockId(1), 5"),
            (4, "0 2 0", "0 1 0"),
        ] {
            let mut altered = rows.clone();
            altered[index] = rows[index].replace(original, changed);
            assert_ne!(altered, rows);
            assert!(
                std::panic::catch_unwind(|| replay(&altered)).is_err(),
                "{original}"
            );
        }
    }
}
