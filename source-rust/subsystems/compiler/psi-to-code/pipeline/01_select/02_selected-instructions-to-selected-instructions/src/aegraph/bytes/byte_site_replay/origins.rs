// Support for `byte_site_replay`: matches every visited and published call
// contract back to its pre-inlining source contract using `(site, path)` chains
// and digests, and triggers omitted-body and expansion audits.
#[path = "origins/bodies.rs"]
mod bodies;
use super::{Function, Plan, Visit, visits};
use std::sync::Arc;
use wire::digest_encoder::DomainDigestEncoder;

#[derive(Default)]
pub(super) struct Audit {
    pub(super) require_retained: bool,
    stages: Vec<Contract>,    // `DAGCONTRACT1` rows from input and output plans
    visits: Vec<Contract>,    // `DAGVISITCONTRACT1` rows from per-pass visits
    calls: Vec<Call>,         // `DAGCALL1` / `DAGVISITCALL1` instruction records
    snapshots: Vec<Snapshot>, // Active `DAGFUNC1` rosters awaiting closing `DAGABI1`
    inventories: Vec<(usize, u64, usize)>, // Closed `(serial, machine, contract_count)` tuples
}

// A DAGFUNC1 precedes its calls and a DAGABI1 closes the function.
// Retain only the unconsumed position for each active traversal.
struct Snapshot {
    key: (usize, u64),
    roster: Arc<str>,
    consumed: usize,
}

impl Snapshot {
    fn bind(&mut self, instruction: u32, terminator: bool, operations: &[u64]) {
        for site in self.roster[self.consumed..].split_inclusive(',') {
            self.consumed += site.len();
            let (kind, ids) = site.strip_suffix(',').unwrap().split_at(1);
            let mut ids = ids.split('.');
            if ids.next().unwrap().parse::<u32>().unwrap() == instruction {
                assert_eq!(kind == "t", terminator, "wrong call location");
                assert!(
                    ids.map(|id| id.parse::<u64>().unwrap())
                        .eq(operations.iter().copied()),
                    "wrong snapshot call operations"
                );
                return;
            }
        }
        panic!("missing or reordered snapshot call")
    }
}

#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Origin {
    site: Arc<str>,        // Root invocation site in the enclosing machine
    path: Vec<(u64, u64)>, // Ordered `(callee_machine, operation)` inline hops
}

struct Call {
    key: (usize, u64, u32), // `(serial, machine, instruction_id)`
    traversal: usize,       // Block-traversal ordinal within `(serial, machine)`
    target: Arc<str>,
    operations: Vec<u64>,
    edges: Vec<u64>,
    location: Arc<str>,
    kind: Arc<str>,
}

impl Call {
    fn check(&self, contract: &mut Contract) {
        assert_eq!(self.key, contract.key(), "wrong call instruction");
        assert_eq!(
            self.target.as_ref(),
            visits::selected_target(&contract.target),
            "wrong call target"
        );
        contract.traversal = self.traversal;
        let site = self.origin_site(contract);
        if let Some(operation) = site.strip_prefix("Operation(OperationId(") {
            let owner = positive(operation.strip_suffix("))").unwrap());
            assert!(self.operations.contains(&owner), "wrong operation owner");
            assert!(self.location.as_ref() == "body" || self.location.starts_with("tail:"));
            if !contract.origin.path.is_empty() {
                assert!(self.target.starts_with("Machine("), "indirect copied call");
            }
            return;
        }
        assert!(contract.origin.path.is_empty(), "non-operation inline root");
        if let Some(installation) = site.strip_prefix("Installation { operation: OperationId(") {
            let (operation, role) = installation.split_once("), role: ").unwrap();
            let owner = positive(operation);
            assert!(self.operations.contains(&owner), "wrong installation owner");
            match role {
                "Validate }" => assert_eq!(self.kind.as_ref(), "CallScalar"),
                "Work }" => assert_eq!(self.location.as_ref(), format!("operation:{owner}")),
                _ => panic!("unknown installation role"),
            }
            return;
        }
        let edge = if let Some(invoke) = site.strip_prefix("InvokeNoNormal(EdgeId(") {
            let owner = positive(invoke.strip_suffix("))").unwrap());
            assert_eq!(self.location.as_ref(), format!("invoke:{owner}"));
            owner
        } else if let Some(cleanup) = site.strip_prefix("CleanupAction { edge: EdgeId(") {
            let (edge, ordinal) = cleanup.split_once("), action_ordinal: ").unwrap();
            let ordinal = ordinal.strip_suffix(" }").unwrap();
            assert_eq!(ordinal.parse::<u32>().unwrap().to_string(), ordinal);
            assert_eq!(self.kind.as_ref(), "CallUnit");
            positive(edge)
        } else {
            assert_eq!(self.kind.as_ref(), "CallUnit");
            let completion = site
                .strip_prefix("ExternalCompletion(EdgeId(")
                .expect("unsupported call owner");
            positive(completion.strip_suffix("))").unwrap())
        };
        assert_eq!(self.edges, [edge], "wrong edge owner");
    }

    fn origin_site<'a>(&self, contract: &'a Contract) -> &'a str {
        &contract.origin.site
    }
}

struct Contract {
    serial: usize,
    machine: u64,
    instruction: u32,
    ordinal: usize,   // Index in the contract table (independent of `traversal`)
    traversal: usize, // Populated from the matching `Call` during `reconcile`
    origin: Origin,
    target: Arc<str>,
    payload: [u8; 32], // Domain digest of the 6 tab-separated contract fields
    arguments: Option<Arc<str>>, // Retained only for `DAGCONTRACT1` (not visit contracts)
}

fn positive(value: &str) -> u64 {
    let number = value.parse::<std::num::NonZeroU64>().unwrap().get();
    assert_eq!(number.to_string(), value);
    number
}

fn path(text: &str) -> Vec<(u64, u64)> {
    if text == "[]" {
        return Vec::new();
    }
    text.strip_prefix("[(MachineId(")
        .unwrap()
        .strip_suffix("))]")
        .unwrap()
        .split(")), (MachineId(")
        .map(|step| {
            let (machine, operation) = step.split_once("), OperationId(").unwrap();
            (positive(machine), positive(operation))
        })
        .collect()
}

impl Contract {
    fn key(&self) -> (usize, u64, u32) {
        (self.serial, self.machine, self.instruction)
    }

    fn check_source(&self, stage: usize, inputs: &[Contract]) {
        let find = |machine, site: &str| {
            let index = inputs
                .binary_search_by(|row| {
                    (row.serial, row.machine, row.origin.site.as_ref()).cmp(&(stage, machine, site))
                })
                .expect("missing source call");
            &inputs[index]
        };
        let mut source = find(self.machine, &self.origin.site);
        for &(callee, operation) in &self.origin.path {
            assert_eq!(
                source.target.as_ref(),
                format!("Machine(MachineId({callee}))"),
                "wrong inline callee"
            );
            source = find(callee, &format!("Operation(OperationId({operation}))"));
        }
        assert_eq!(
            self.payload, source.payload,
            "changed source call contract at machine {} instruction {}",
            self.machine, self.instruction
        );
    }
}

impl Audit {
    pub(super) fn snapshot(&mut self, serial: usize, machine: u64, sites: &str) {
        self.snapshots.push(Snapshot {
            key: (serial, machine),
            roster: Arc::from(sites),
            consumed: 0,
        });
    }

    pub(super) fn record(&mut self, line: &str) {
        let mut fields = line.split('\t');
        let mut header = fields.next().unwrap().split(' ');
        let kind = header.next().unwrap();
        let serial = header.next().unwrap().parse().unwrap();
        let machine = positive(header.next().unwrap());
        let first = header.next().unwrap().parse::<usize>().unwrap();
        let second = header.next().unwrap().parse::<u32>().unwrap();
        if matches!(kind, "DAGCALL1" | "DAGVISITCALL1") {
            let location = header.next().unwrap();
            assert!(header.next().is_none());
            let [opcode, _, _, _, _, provenance, _] =
                std::array::from_fn(|_| fields.next().expect("truncated call snapshot"));
            assert!(fields.next().is_none());
            let opcode = opcode.replace(' ', "");
            let terminator = visits::terminator(&opcode, location);
            let target = visits::target(&opcode).expect("unknown snapshot call");
            let (operations, edges, _) = visits::references(provenance);
            if kind == "DAGCALL1" {
                self.snapshots
                    .iter_mut()
                    .find(|row| row.key == (serial, machine))
                    .expect("call outside snapshot")
                    .bind(second, terminator, &operations);
            }
            self.calls.push(Call {
                kind: Arc::from(opcode.split_once('{').unwrap().0),
                key: (serial, machine, second),
                traversal: 0,
                target: Arc::from(target),
                operations,
                edges,
                location: Arc::from(location),
            });
            return;
        }
        assert!(header.next().is_none());
        if kind == "DAGABI1" {
            assert_eq!(fields.count(), 2, "malformed ABI snapshot");
            assert_eq!(first, second as usize, "unpaired snapshot calls");
            let index = self
                .snapshots
                .iter()
                .position(|row| row.key == (serial, machine))
                .expect("missing function snapshot");
            self.snapshots.swap_remove(index);
            self.inventories.push((serial, machine, first));
            return;
        }
        let site = Arc::from(fields.next().unwrap());
        let path = path(fields.next().unwrap());
        // Keep the exact spelling, order and multiplicity of the six
        // tab-separated fields. The digest limits retained memory. It
        // provides no authentication of the compiler that wrote the trace.
        let payload = line.splitn(4, '\t').nth(3).unwrap();
        let mut fields = payload.split('\t');
        let _origin = fields.next().unwrap();
        let target = Arc::from(fields.next().unwrap());
        let arguments = fields.next().expect("missing arguments");
        assert_eq!(fields.count(), 3, "malformed source contract");
        let mut digest = DomainDigestEncoder::new(b"omega.call.contract.v1\0");
        digest.raw(payload.as_bytes());
        let contract = Contract {
            serial,
            machine,
            instruction: second,
            ordinal: first,
            traversal: 0,
            origin: Origin { site, path },
            target,
            payload: digest.finish(),
            arguments: (kind == "DAGCONTRACT1").then(|| Arc::from(arguments)),
        };
        match kind {
            "DAGCONTRACT1" => self.stages.push(contract),
            "DAGVISITCONTRACT1" => self.visits.push(contract),
            _ => panic!("bad contract version"),
        }
    }

    fn reconcile(&mut self, functions: &[Function]) {
        assert!(self.snapshots.is_empty(), "unclosed function snapshot");
        // Different functions can interleave. Within one machine the
        // instruction stream is in block traversal order. Contract indices
        // come from a different table and need not match that order.
        self.calls.sort_by_key(|call| (call.key.0, call.key.1));
        for group in self
            .calls
            .chunk_by_mut(|left, right| (left.key.0, left.key.1) == (right.key.0, right.key.1))
        {
            for (position, call) in group.iter_mut().enumerate() {
                call.traversal = position;
            }
        }
        self.calls.sort_unstable_by_key(|call| call.key);
        assert!(
            self.calls.windows(2).all(|pair| pair[0].key != pair[1].key),
            "repeated call"
        );
        let mut contracts = self
            .stages
            .iter_mut()
            .chain(self.visits.iter_mut())
            .collect::<Vec<_>>();
        contracts.sort_unstable_by_key(|row| row.key());
        assert_eq!(self.calls.len(), contracts.len(), "missing call");
        for (call, contract) in self.calls.iter().zip(contracts) {
            call.check(contract);
        }
        self.inventories.sort_unstable();
        assert_eq!(
            self.inventories.len(),
            functions.len(),
            "missing snapshot inventory"
        );
        self.stages
            .sort_unstable_by_key(|row| (row.serial, row.machine, row.ordinal));
        let mut rows = self.stages.iter();
        for (&(serial, machine, count), function) in self.inventories.iter().zip(functions) {
            assert_eq!(
                (serial, machine),
                (function.serial, function.machine),
                "wrong snapshot owner"
            );
            for ordinal in 0..count {
                let row = rows.next().expect("missing snapshot contract");
                assert_eq!(
                    (row.serial, row.machine, row.ordinal),
                    (serial, machine, ordinal),
                    "wrong contract occurrence"
                );
            }
        }
        assert!(rows.next().is_none(), "extra snapshot contract");
    }

    pub(super) fn finish(
        mut self,
        plans: &[Plan],
        functions: &[Function],
        passes: &[(usize, Visit)],
        sealed: &super::sealed::Audit,
        psi: &super::retained::Source,
        mut observations: Option<&mut super::outputs::Audit>,
    ) {
        self.reconcile(functions);
        // The enclosing coverage check has already ruled out overlapping
        // stages for one architecture, absent serials and duplicate visits.
        let mut owners = vec![None; plans.len() + passes.len()];
        for plan in plans {
            owners[plan.serial] = Some(plan.owner);
        }
        let (mut inputs, mut outputs): (Vec<_>, Vec<_>) = self
            .stages
            .into_iter()
            .partition(|row| owners[row.serial] == Some(row.serial));
        assert!(
            inputs.iter().all(|row| row.origin.path.is_empty()),
            "unexpected pre-inlined source"
        );
        sort_unique(&mut inputs);
        sort_unique(&mut outputs);
        sort_unique(&mut self.visits);
        let mut total_visited = 0;
        let mut total_published = 0;
        let (pairs, extra) = plans.as_chunks::<2>();
        assert!(extra.is_empty());
        for [input, output] in pairs {
            let mut visited = 0;
            let mut nested = 0;
            let mut hops = 0;
            let mut published = 0;
            let roster = |serial| {
                let start = functions.partition_point(|row| row.serial < serial);
                let end = functions.partition_point(|row| row.serial <= serial);
                &functions[start..end]
            };
            let original = roster(input.serial);
            let published_bodies = roster(output.serial);
            let mut routes = Vec::new();
            let mut group = passes
                .iter()
                .filter_map(|(target, visit)| {
                    (*target == input.target
                        && input.serial < visit.serial
                        && visit.serial < output.serial)
                        .then_some(visit)
                })
                .collect::<Vec<_>>();
            group.sort_unstable_by_key(|visit| (visit.machine, visit.serial));
            for machine in group.chunk_by(|left, right| left.machine == right.machine) {
                for visit in machine {
                    let calls = occurrences(&self.visits, visit.serial, visit.machine);
                    if self.require_retained {
                        let original = occurrences(&inputs, input.serial, visit.machine);
                        assert!(
                            original
                                .iter()
                                .map(|row| &row.origin)
                                .eq(calls.iter().map(|row| &row.origin)),
                            "incomplete retained visit"
                        );
                    }
                    for call in calls {
                        call.check_source(input.serial, &inputs);
                        visited += 1;
                        nested += usize::from(!call.origin.path.is_empty());
                        hops += call.origin.path.len();
                    }
                }
                let last = machine.last().unwrap();
                let before = occurrences(&self.visits, last.serial, last.machine);
                let after = occurrences(&outputs, output.serial, last.machine);
                assert_eq!(before.len(), after.len(), "changed final call count");
                for (original, retained) in before.iter().zip(after) {
                    assert_eq!(original.origin, retained.origin, "changed final call path");
                    assert_eq!(original.traversal, retained.traversal, "changed call order");
                    assert_eq!(original.ordinal, retained.ordinal, "changed contract index");
                    assert_eq!(
                        original.payload, retained.payload,
                        "changed final call contract"
                    );
                    if !original.origin.path.is_empty() {
                        routes.push(super::bindings::incoming::Route {
                            visit: original.key(),
                            publication: retained.key(),
                            site: &original.origin.site,
                            path: &original.origin.path,
                        });
                    }
                    published += 1;
                }
            }
            if original
                .iter()
                .map(|row| row.machine)
                .ne(published_bodies.iter().map(|row| row.machine))
                && let Some(protections) = sealed.body_protections(input.serial)
            {
                let paths =
                    bodies::check(original, published_bodies, &inputs, &outputs, protections);
                if let Some(observations) = observations.as_deref_mut() {
                    let incoming = &mut observations.incoming;
                    let deficits = bodies::inventory(
                        original,
                        published_bodies,
                        &inputs,
                        &outputs,
                        &paths,
                        psi,
                        sealed,
                    );
                    if super::TARGETS[input.target] == "X86_64" {
                        bodies::expansions(
                            original,
                            published_bodies,
                            &inputs,
                            &deficits,
                            &observations.expansions,
                            &psi.decode().0,
                        );
                    }
                    let removed = original
                        .iter()
                        .map(|row| row.machine)
                        .filter(|machine| {
                            published_bodies
                                .binary_search_by_key(machine, |row| row.machine)
                                .is_err()
                        })
                        .collect::<Vec<_>>();
                    let calls = inputs
                        .iter()
                        .filter(|row| row.serial == input.serial)
                        .filter_map(|row| {
                            Some(super::bindings::incoming::Call {
                                caller: row.machine,
                                target: bodies::direct(row)?,
                                site: &row.origin.site,
                                arguments: row.arguments.as_deref(),
                            })
                        })
                        .collect::<Vec<_>>();
                    incoming.inlined(input.serial, &removed, &calls);
                    incoming.forwarded(input.serial, &removed, &calls, &routes, psi, sealed);
                }
            }
            let input_count = inputs.partition_point(|row| row.serial <= input.serial)
                - inputs.partition_point(|row| row.serial < input.serial);
            eprintln!(
                "DAG call origins {} stage={} input={input_count} visited={visited} nested={nested} hops={hops} output={published}",
                super::TARGETS[input.target],
                input.serial
            );
            total_visited += visited;
            total_published += published;
        }
        assert_eq!(total_visited, self.visits.len(), "orphan visit contract");
        assert_eq!(total_published, outputs.len(), "unvisited output call");
    }
}

fn sort_unique(rows: &mut [Contract]) {
    rows.sort_unstable_by(|left, right| {
        (left.serial, left.machine, &left.origin).cmp(&(right.serial, right.machine, &right.origin))
    });
    for pair in rows.windows(2) {
        let [left, right] = pair else { unreachable!() };
        if (left.serial, left.machine, &left.origin.site)
            == (right.serial, right.machine, &right.origin.site)
        {
            // Inlining consumes the parent. Lexicographic order puts any
            // retained prefix immediately before one of its descendants.
            assert!(
                !right.origin.path.starts_with(&left.origin.path),
                "duplicate or overlapping call path"
            );
        }
    }
}

fn occurrences(rows: &[Contract], serial: usize, machine: u64) -> &[Contract] {
    let first = rows.partition_point(|row| (row.serial, row.machine) < (serial, machine));
    let end = rows.partition_point(|row| (row.serial, row.machine) <= (serial, machine));
    &rows[first..end]
}

#[cfg(test)]
mod tests {
    use super::*;

    const LEAF: &str = "[(MachineId(2), OperationId(8)), (MachineId(3), OperationId(9))]";
    const SIBLING: &str = "[(MachineId(2), OperationId(8)), (MachineId(3), OperationId(10))]";

    fn fixture() -> Vec<String> {
        let mut lines = Vec::new();
        let mut record = |header: &str, operation, target, path: &str, value| {
            let (stage, instruction) = header.rsplit_once(' ').unwrap();
            let (prefix, location) = stage.split_once(' ').unwrap();
            let (machine, _) = location.rsplit_once(' ').unwrap();
            lines.push(format!("{prefix}CALL1 {machine} 0 {instruction} body\tCallUnit {{ target: Machine(MachineId({target})) }}\t[]\t[]\t[]\t[]\tSelectedInstructionProvenanceData {{ operations: [OperationId({operation})], values: [], edges: [], obligations: [], work: [] }}\t[]"));
            lines.push(format!("{prefix}CONTRACT1 {location} {instruction}\tOperation(OperationId({operation}))\t{path}\t\"authored\"\tMachine(MachineId({target}))\t[ValueId({value}), ValueId(2)]\t[]\t[ObligationId(1)]\tSome(1)"));
        };
        record("DAG 0 1 0 11", 7, 2, "[]", 1);
        record("DAG 0 2 0 12", 8, 3, "[]", 1);
        record("DAG 0 3 0 13", 9, 4, "[]", 1);
        record("DAG 0 3 1 14", 10, 4, "[]", 3);
        record("DAGVISIT 1 1 0 23", 7, 4, LEAF, 1);
        record("DAGVISIT 1 1 1 27", 7, 4, SIBLING, 3);
        record("DAG 2 1 0 33", 7, 4, LEAF, 1);
        record("DAG 2 1 1 37", 7, 4, SIBLING, 3);
        for (serial, machine, count) in [(0, 1, 1), (0, 2, 1), (0, 3, 2), (2, 1, 2)] {
            lines.push(format!(
                "DAGABI1 {serial} {machine} {count} {count}\tSome([])\tSome([])"
            ));
        }
        lines
    }

    fn replay(lines: &[String]) {
        let mut audit = Audit::default();
        audit.snapshot(0, 1, "i11.7,");
        audit.snapshot(0, 2, "i12.8,");
        audit.snapshot(0, 3, "i13.9,i14.10,");
        audit.snapshot(2, 1, "i33.7,i37.7,");
        for line in lines {
            audit.record(line);
        }
        let plans = [0, 2].map(|serial| Plan {
            serial,
            owner: 0,
            arguments: None,
            target: 1,
            instructions: 0,
            functions: 0,
        });
        let functions = [(0, 1), (0, 2), (0, 3), (2, 1)]
            .map(|(serial, machine)| Function::new(serial, machine));
        let visit = Visit {
            serial: 1,
            machine: 1,
            argument_owner: None,
            claims: Vec::new(),
        };
        audit.finish(
            &plans,
            &functions,
            &[(1, visit)],
            &Default::default(),
            &Default::default(),
            None,
        );
    }

    #[test]
    fn input_contract_survives_two_inline_hops_and_renumbering() {
        replay(&fixture());
        for (row, from, to) in [
            (9, "ValueId(1), ValueId(2)", "ValueId(2), ValueId(1)"),
            (9, "ValueId(1)", "ValueId(2)"),
            (9, "authored", "provider"),
            (9, "[ObligationId(1)]", "[]"),
            (9, "Some(1)", "None"),
            (9, "MachineId(2)", "MachineId(3)"),
            (9, "OperationId(8)", "OperationId(12)"),
            (9, "OperationId(7)", "OperationId(8)"),
            (5, "ValueId(1)", "ValueId(2)"),
            (13, "Some(1)", "Some(2)"),
            (0, "OperationId(7)", "OperationId(8)"),
            (0, "OperationId(7)", "OperationId(7), OperationId(8)"),
            (0, " 11 body", " 12 body"),
            (8, " body", ""),
            (16, "\tSome([])", ""),
            (11, SIBLING, LEAF),
            (11, SIBLING, "[(MachineId(2), OperationId(8))]"),
        ] {
            let mut changed = fixture();
            let original = &changed[row];
            assert!(original.contains(from));
            changed[row] = original.replacen(from, to, 1);
            assert!(
                std::panic::catch_unwind(|| replay(&changed)).is_err(),
                "accepted {from} to {to} in row {row}"
            );
        }
    }

    #[test]
    #[should_panic(expected = "changed call order")]
    fn swapping_same_target_sibling_instructions_changes_order() {
        let mut lines = fixture();
        lines[9] = lines[9].replace(" 23\t", " 27\t");
        lines[11] = lines[11].replace(" 27\t", " 23\t");
        replay(&lines);
    }

    #[test]
    #[should_panic(expected = "changed contract index")]
    fn swapping_sibling_contract_indices_changes_occurrence() {
        let mut lines = fixture();
        lines[9] = lines[9].replace(" 0 23\t", " 1 23\t");
        lines[11] = lines[11].replace(" 1 27\t", " 0 27\t");
        lines.swap(9, 11);
        replay(&lines);
    }
}

#[cfg(test)]
#[test]
fn auxiliary_call_sites_keep_their_full_owner() {
    for (site, kind, location, operations, edges) in [
        (
            "Installation { operation: OperationId(7), role: Validate }",
            "CallScalar",
            "body",
            vec![7],
            vec![],
        ),
        (
            "Installation { operation: OperationId(7), role: Work }",
            "InvokeNoNormal",
            "operation:7",
            vec![7],
            vec![],
        ),
        (
            "CleanupAction { edge: EdgeId(9), action_ordinal: 0 }",
            "CallUnit",
            "body",
            vec![],
            vec![9],
        ),
        (
            "InvokeNoNormal(EdgeId(9))",
            "InvokeNoNormal",
            "invoke:9",
            vec![],
            vec![9],
        ),
        (
            "ExternalCompletion(EdgeId(9))",
            "CallUnit",
            "body",
            vec![],
            vec![9],
        ),
    ] {
        let call = Call {
            key: (1, 1, 23),
            traversal: 0,
            operations,
            edges,
            location: Arc::from(location),
            kind: Arc::from(kind),
            target: Arc::from("Machine(MachineId(2))"),
        };
        let mut contract = Contract {
            serial: 1,
            machine: 1,
            instruction: 23,
            ordinal: 0,
            traversal: 0,
            origin: Origin {
                site: Arc::from(site),
                path: Vec::new(),
            },
            target: call.target.clone(),
            payload: [0; 32],
            arguments: None,
        };
        call.check(&mut contract);
        contract.origin.path.push((2, 9));
        assert!(std::panic::catch_unwind(move || call.check(&mut contract)).is_err());
    }
}
