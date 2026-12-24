// Support for `origins`: checks body-omission liveness (acyclicity, protection
// flags, and direct-caller coverage), accounts for unselected Psi operations in
// omitted bodies, and dispatches single-level expansion checks.
#[path = "bodies/branches.rs"]
mod branches;
#[path = "bodies/places.rs"]
mod places;
#[path = "bodies/structural.rs"]
mod structural;
use super::{Contract, Function, occurrences, positive};

pub(super) fn direct(call: &Contract) -> Option<u64> {
    // The contract and selected instruction targets have already agreed.
    let target = call.target.strip_prefix("Machine(MachineId(")?;
    Some(positive(target.strip_suffix("))").unwrap()))
}

fn index(roster: &[Function], machine: u64) -> Option<usize> {
    roster
        .binary_search_by_key(&machine, |row| row.machine)
        .ok()
}

pub(super) fn check(
    input: &[Function],
    output: &[Function],
    before: &[Contract],
    after: &[Contract],
    (entry, record, protected): (u64, &str, &[u64]),
) -> Vec<u64> {
    let mut fields = record.split(' ');
    assert_eq!(
        positive(fields.next().unwrap()),
        entry,
        "wrong execution entry"
    );
    assert!(index(output, entry).is_some(), "missing entry body");
    let mut pending = vec![0usize; input.len()];
    let mut incoming = vec![false; input.len()];
    let mut paths = vec![0u64; input.len()];
    let mut omitted = vec![false; input.len()];
    let mut removed = 0;
    for (position, function) in input.iter().enumerate() {
        let machine = function.machine;
        let mut row = fields.next().expect("missing body protection").split(':');
        assert_eq!(
            positive(row.next().unwrap()),
            machine,
            "wrong protected machine"
        );
        let flags = std::array::from_fn::<_, 5, _>(|_| match row.next() {
            Some("0") => false,
            Some("1") => true,
            _ => panic!("missing or invalid body flag"),
        });
        assert!(row.next().is_none());
        if index(output, machine).is_none() {
            assert_eq!(
                flags,
                [false, true, false, false, false],
                "protected body removed"
            );
            assert!(
                protected.binary_search(&machine).is_err(),
                "sealed entry or indirect target removed"
            );
            omitted[position] = true;
            removed += 1;
        }
    }
    assert!(fields.next().is_none(), "extra body protection");
    for function in output {
        assert!(index(input, function.machine).is_some(), "invented body");
        for target in occurrences(after, function.serial, function.machine)
            .iter()
            .filter_map(direct)
        {
            assert!(
                index(output, target).is_some(),
                "surviving call to missing body"
            );
        }
    }

    // Every omission needs a former direct caller. Peel the graph induced
    // by omitted bodies so a cycle cannot justify its own disappearance.
    let mut sites = 0;
    for (position, function) in input.iter().enumerate() {
        for target in occurrences(before, function.serial, function.machine)
            .iter()
            .filter_map(direct)
        {
            let target_index = index(input, target).expect("missing original target");
            if omitted[target_index] {
                sites += 1;
                if !omitted[position] {
                    paths[target_index] = paths[target_index]
                        .checked_add(1)
                        .expect("too many root calls");
                }
                incoming[target_index] = true;
                pending[target_index] += usize::from(omitted[position]);
            }
        }
    }
    let mut ready = Vec::new();
    for (position, &missing) in omitted.iter().enumerate() {
        if missing {
            assert!(incoming[position], "omitted body without direct caller");
            if pending[position] == 0 {
                ready.push(position);
            }
        }
    }
    let mut checked = 0;
    let mut occurrences_total = 0u64;
    while let Some(position) = ready.pop() {
        checked += 1;
        occurrences_total = occurrences_total
            .checked_add(paths[position])
            .expect("too many omitted occurrences");
        let function = &input[position];
        for target in occurrences(before, function.serial, function.machine)
            .iter()
            .filter_map(direct)
        {
            let target_index = index(input, target).unwrap();
            if omitted[target_index] {
                paths[target_index] = paths[target_index]
                    .checked_add(paths[position])
                    .expect("too many expansion paths");
                pending[target_index] -= 1;
                if pending[target_index] == 0 {
                    ready.push(target_index);
                }
            }
        }
    }
    assert_eq!(checked, removed, "cyclic omitted bodies");
    eprintln!(
        "DAG body liveness input={} published={} omitted={checked} original_direct_sites={sites} paths={occurrences_total}",
        input.len(),
        output.len()
    );
    paths
}

fn add_occurrences(total: &mut u64, paths: u64, count: usize) {
    *total = paths
        .checked_mul(u64::try_from(count).unwrap())
        .and_then(|added| total.checked_add(added))
        .expect("too many operation occurrences");
}

// These structural operations can lack an instruction reference; keep every
// such absence accounted for, and fail on any other unselected Psi operation.
#[derive(Default)]
struct Unselected {
    reads: usize,     // `ByteSequenceLength` consumed by `ByteSequenceRead`
    writes: usize,    // `ByteSequenceLength` consumed by `ByteSequenceWrite`
    scalars: usize,   // `ByteSequenceLength` consumed by a scalar comparison/subtract
    pairs: usize,     // `StructuralLeafCopy` paired with a call + `ReleaseReference`
    transfers: usize, // `StructuralLeafCopy` forwarded across a block edge
    lengths: usize,   // Total unselected `ByteSequenceLength` ops (`reads + writes + scalars`)
    copies: usize,    // Total unselected `StructuralLeafCopy` ops (`pairs + transfers`)
    releases: usize,  // Total unselected `ReleaseReference` ops (must equal `pairs`)
}

impl Unselected {
    fn record(&mut self, machine: u64, operation: u64, kind: &terminal_psi::OperationKind) {
        use terminal_psi::OperationKind;
        if let OperationKind::ByteSequenceLength { .. } = kind {
            self.lengths += 1;
        } else if let OperationKind::StructuralLeafCopy { .. } = kind {
            self.copies += 1;
        } else if let OperationKind::ReleaseReference { .. } = kind {
            self.releases += 1;
        } else {
            panic!(
                "unaccounted Psi operation in omitted machine {machine} operation {operation}: {kind:?}"
            );
        }
    }
}

// The path count describes static call sites before simplification. A path
// may become unreachable. Neither omission nor replication proves its result.
pub(super) fn inventory<'input>(
    input: &[Function],
    output: &[Function],
    before: &'input [Contract],
    after: &[Contract],
    paths: &[u64],
    source: &super::super::retained::Source,
    sealed: &super::super::sealed::Audit,
) -> Vec<(u64, &'input str, u64, u64)> {
    use semantic_vocabulary::{CallableInvocationSite, InvocationSite, MachineId};
    use terminal_psi::execution::callable_reach::CallableInvocationTarget;
    let (module, fingerprint) = source.decode();
    let serial = input[0].serial;
    let main = sealed.main(serial, *fingerprint);
    let mut expected = Vec::new();
    for reached in &main.invocations {
        let invocation = &reached.invocation;
        let (
            CallableInvocationSite::Invocation(site @ InvocationSite::Operation(_)),
            CallableInvocationTarget::Machine(target),
        ) = (&invocation.site, &invocation.target)
        else {
            continue;
        };
        assert_eq!(reached.selected_machines, [*target]);
        let caller = module.machine(reached.caller).expect("missing Psi caller");
        super::super::retained::check_site(caller, invocation, *site);
        expected.push((reached.caller.get(), format!("{site:?}"), target.get()));
    }
    expected.sort_unstable();
    let mut original = Vec::new();
    let mut selected = 0;
    let mut expanded = 0;
    let mut psi_operations = 0;
    let mut gaps = Unselected::default();
    let mut remaining_calls = 0;
    let mut expanded_psi = 0;
    let mut unmatched = Vec::new();
    assert_eq!(input.len(), paths.len());
    let mut other_calls = 0;
    for (function, &copies) in input.iter().zip(paths) {
        let caller = function.machine;
        assert_eq!(copies == 0, index(output, caller).is_some());
        let calls = occurrences(before, serial, caller);
        for call in calls {
            if let Some(target) = direct(call)
                && call.origin.site.starts_with("Operation(")
            {
                original.push((caller, call.origin.site.as_ref(), target));
            } else {
                other_calls += 1;
            }
            if direct(call).is_none_or(|target| index(output, target).is_some()) {
                add_occurrences(&mut remaining_calls, copies.max(1), 1);
                unmatched.push((caller, call.origin.site.as_ref(), copies.max(1)));
            }
        }
        if copies == 0 {
            continue;
        }
        let machine = module
            .machine(MachineId::new(caller).unwrap())
            .expect("missing omitted Psi machine");
        let mut ids = machine
            .operations()
            .map(|operation| operation.id.get())
            .collect::<Vec<_>>();
        ids.sort_unstable();
        check_operations(&ids, &function.operations);
        structural::check(&mut gaps, module, machine, function);
        psi_operations += ids.len();
        add_occurrences(&mut expanded_psi, copies, ids.len());
        selected += function.operations.len();
        add_occurrences(&mut expanded, copies, function.operations.len());
    }
    assert!(
        original
            .iter()
            .copied()
            .eq(expected
                .iter()
                .map(|(caller, site, target)| (*caller, site.as_str(), *target))),
        "selected direct calls disagree with sealed Psi"
    );
    assert_eq!(
        psi_operations - selected,
        gaps.lengths + gaps.copies + gaps.releases
    );
    eprintln!(
        "DAG unselected structural lengths={} leaf_copies={} releases={}",
        gaps.lengths, gaps.copies, gaps.releases
    );
    assert_eq!(gaps.lengths, gaps.reads + gaps.writes + gaps.scalars);
    assert_eq!(gaps.copies, gaps.pairs + gaps.transfers);
    assert_eq!(gaps.releases, gaps.pairs);
    eprintln!(
        "DAG structural consumers reads={} writes={} scalar={} call_releases={} transfers={}",
        gaps.reads, gaps.writes, gaps.scalars, gaps.pairs, gaps.transfers
    );
    let mut matched = 0u64;
    let mut beyond = 0;
    for body in output {
        for call in occurrences(after, body.serial, body.machine) {
            // check_source established the complete origin chain and
            // sort_unique ruled out duplicate paths. Stop at a retained
            // target even if a particular caller inlined it further.
            if call
                .origin
                .path
                .iter()
                .all(|(machine, _)| index(output, *machine).is_none())
            {
                let (caller, site) = match call.origin.path.last() {
                    Some((machine, operation)) => (
                        *machine,
                        std::borrow::Cow::Owned(format!("Operation(OperationId({operation}))")),
                    ),
                    None => (body.machine, std::borrow::Cow::Borrowed(&*call.origin.site)),
                };
                let position = unmatched
                    .binary_search_by_key(&(caller, site.as_ref()), |&(machine, site, _)| {
                        (machine, site)
                    })
                    .expect("unaccounted published call");
                let remaining = &mut unmatched[position].2;
                *remaining = remaining
                    .checked_sub(1)
                    .expect("extra published source occurrence");
                matched += 1;
            } else {
                beyond += 1;
            }
        }
    }
    // Keep the original site identity when checking a removed branch.
    let mut deficits = Vec::new();
    for (caller, site, count) in unmatched {
        if count > 0 {
            let call = occurrences(before, serial, caller)
                .iter()
                .find(|call| call.origin.site.as_ref() == site)
                .unwrap();
            if let Some(leaf) = direct(call) {
                deficits.push((caller, site, leaf, count));
            }
            eprintln!(
                "DAG unmatched call serial={serial} caller={caller} site={site} occurrences={count}"
            );
        }
    }
    let missing = remaining_calls
        .checked_sub(matched)
        .expect("extra published call paths");
    eprintln!(
        "DAG omitted inventory direct_calls={} other_calls={other_calls} psi_operations={psi_operations} selected_operations={selected} unselected={} psi_occurrences={expanded_psi} operation_occurrences={expanded} expected_calls={remaining_calls} matched={matched} unmatched={missing} beyond_retained={beyond}",
        original.len(),
        psi_operations - selected
    );
    deficits
}

pub(super) fn expansions(
    input: &[Function],
    output: &[Function],
    before: &[Contract],
    deficits: &[(u64, &str, u64, u64)],
    audit: &super::super::bindings::expansions::Audit,
    module: &terminal_psi::TerminalModule,
) {
    let stage = (input[0].serial, output[0].serial);
    let original = |machine| occurrences(before, stage.0, machine);
    let mut compared = 0;
    let mut unreachable = 0;
    let machine = |id| {
        module
            .machine(semantic_vocabulary::MachineId::new(id).unwrap())
            .unwrap()
    };
    let operation_id = |name: &str| {
        name.strip_prefix("Operation(OperationId(")
            .and_then(|value| value.strip_suffix("))"))
            .map(positive)
    };
    let mut total = 0;
    for &(caller, site, leaf, count) in deficits {
        total += count;
        // Require a single retained destination and one level of removed
        // callers. Deeper paths cannot be identified from an outer tag.
        if index(output, caller).is_some()
            || original(caller)
                .iter()
                .filter(|call| direct(call).is_none_or(|target| index(output, target).is_some()))
                .count()
                != 1
        {
            continue;
        }
        let mut roots = Vec::new();
        let mut incoming = 0u64;
        for body in input {
            for call in original(body.machine)
                .iter()
                .filter(|call| direct(call) == Some(caller))
            {
                incoming += 1;
                if let Some(operation) = operation_id(&call.origin.site)
                    && index(output, body.machine).is_some()
                {
                    roots.push((body.machine, operation, call));
                }
            }
        }
        if incoming != count || roots.len() as u64 != count {
            continue;
        }
        for (root, operation, call) in roots {
            if let Some(inner) = operation_id(site)
                && let Some(literal) = branches::excluded(
                    machine(root),
                    operation,
                    machine(caller),
                    inner,
                    leaf,
                    call.arguments.as_deref().unwrap(),
                )
            {
                audit.check_literal(stage, root, &literal);
                unreachable += 1;
                eprintln!(
                    "DAG unreachable nested call root={root} operation={operation} helper={caller} inner={inner} target={leaf} slot={} value={}",
                    literal.slot, literal.value
                );
            } else if original(leaf).is_empty() {
                let (block, node) =
                    branches::call_site(machine(root), operation).expect("missing outer call");
                let result = block.operations[node]
                    .result
                    .as_scalar()
                    .expect("expected scalar inline result");
                let expected = format!(
                    "0~{:?}~{}~Some(Node{{block:{:?},node:{node}}})",
                    result.scalar_type,
                    result.id.get(),
                    block.id
                )
                .replace(' ', "");
                let scalars = branches::initial(
                    machine(caller),
                    operation_id(site).expect("missing nested operation"),
                    machine(leaf),
                )
                .expect("unsupported initial loop arguments");
                let places = places::inputs(
                    module,
                    machine(root),
                    operation,
                    machine(caller),
                    operation_id(site).unwrap(),
                    machine(leaf),
                    call.arguments.as_deref().unwrap(),
                )
                .expect("unsupported structural inputs");
                let initial = super::super::bindings::expansions::Setup { scalars, places };
                audit.check(stage, root, operation, leaf, &expected, &initial);
                compared += 1;
            }
        }
    }
    eprintln!(
        "DAG nested structure compared={compared} unreachable={unreachable} unclassified={}",
        total - compared - unreachable
    );
}

fn check_operations(ids: &[u64], selected: &[u64]) {
    assert!(
        ids.windows(2).all(|pair| pair[0] < pair[1]),
        "duplicate Psi operation"
    );
    for operation in selected {
        assert!(
            ids.binary_search(operation).is_ok(),
            "unknown omitted operation {operation}"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::super::Origin;
    use super::*;

    fn call(serial: usize, machine: u64, target: u64) -> Contract {
        Contract {
            serial,
            machine,
            instruction: 1,
            ordinal: 0,
            traversal: 0,
            origin: Origin {
                site: "Operation(OperationId(1))".into(),
                path: Vec::new(),
            },
            target: format!("Machine(MachineId({target}))").into(),
            payload: [0; 32],
            arguments: None,
        }
    }

    #[test]
    fn shared_callees_multiply_nested_occurrences_and_stop_at_published_targets() {
        let input = [1, 2, 3, 4].map(|machine| Function::new(0, machine));
        let output = [Function::new(2, 1)];
        let mut calls = [
            call(0, 1, 2),
            call(0, 1, 2),
            call(0, 1, 3),
            call(0, 2, 4),
            call(0, 3, 4),
            call(0, 4, 1),
        ];
        calls[1].origin.site = "Operation(OperationId(2))".into();
        calls[2].origin.site = "Operation(OperationId(3))".into();
        let record = "1 1:1:1:0:0:0 2:0:1:0:0:0 3:0:1:0:0:0 4:0:1:0:0:0";
        let paths = check(&input, &output, &calls, &[], (1, record, &[1]));
        assert_eq!(paths, [0, 2, 1, 3]);
        let mut count = 0;
        add_occurrences(&mut count, paths[3], 11);
        assert_eq!(count, 33);
    }

    #[test]
    fn omitted_operations_must_belong_to_their_machine() {
        check_operations(&[1, 3, 4], &[1, 4]);
        assert!(std::panic::catch_unwind(|| check_operations(&[1, 3, 4], &[1, 2])).is_err());
        assert!(std::panic::catch_unwind(|| check_operations(&[1, 3, 3], &[1, 3])).is_err());
        assert!(std::panic::catch_unwind(|| add_occurrences(&mut 0, u64::MAX, 2)).is_err());
    }

    #[test]
    #[should_panic(expected = "unaccounted Psi operation")]
    fn losing_a_scalar_reference_is_not_a_structural_gap() {
        Unselected::default().record(
            1,
            2,
            &terminal_psi::OperationKind::BooleanConstant { value: true },
        );
    }

    #[test]
    fn removed_chain_requires_external_protection_and_direct_call_evidence() {
        let input = [1, 2, 3].map(|machine| Function::new(0, machine));
        let output = [Function::new(2, 1)];
        let original = [call(0, 1, 2), call(0, 2, 3)];
        let record = "1 1:1:1:0:0:0 2:0:1:0:0:0 3:0:1:0:0:0";
        let audit = |rows: &str, roots: &[u64], before: &[Contract], after: &[Contract]| {
            check(&input, &output, before, after, (1, rows, roots))
        };
        audit(record, &[1], &original, &[]);
        for mutation in [
            "2:1:1:0:0:0",
            "2:0:0:0:0:0",
            "2:0:1:1:0:0",
            "2:0:1:0:1:0",
            "2:0:1:0:0:1",
            "2:0:1:0:0",
            "3:0:1:0:0:0",
            "2:0:1:0:0:2",
        ] {
            let altered = record.replace("2:0:1:0:0:0", mutation);
            assert!(std::panic::catch_unwind(|| audit(&altered, &[1], &original, &[])).is_err());
        }
        for root in [2, 3] {
            assert!(
                std::panic::catch_unwind(|| audit(record, &[1, root], &original, &[])).is_err()
            );
            assert!(
                std::panic::catch_unwind(|| audit(record, &[1], &original, &[call(2, 1, root)]))
                    .is_err()
            );
        }
        assert!(std::panic::catch_unwind(|| audit(record, &[1], &original[..1], &[])).is_err());
        let cycle = [call(0, 1, 2), call(0, 2, 3), call(0, 3, 2)];
        assert!(std::panic::catch_unwind(|| audit(record, &[1], &cycle, &[])).is_err());
        assert!(
            std::panic::catch_unwind(|| audit(
                &record.replacen("1 ", "2 ", 1),
                &[1],
                &original,
                &[]
            ))
            .is_err()
        );
    }
}
