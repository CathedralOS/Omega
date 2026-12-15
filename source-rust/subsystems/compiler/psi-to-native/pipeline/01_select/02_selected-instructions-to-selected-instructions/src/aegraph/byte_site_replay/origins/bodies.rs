//! Independently check the liveness conditions for dropping internal bodies.
//! A body that is not needed as a call target can still have unproved
//! inlined copies. This check gives no credit for those copies.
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
) {
    let mut fields = record.split(' ');
    assert_eq!(
        positive(fields.next().unwrap()),
        entry,
        "wrong execution entry"
    );
    assert!(index(output, entry).is_some(), "missing entry body");
    let mut pending = vec![0usize; input.len()];
    let mut incoming = vec![false; input.len()];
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
    while let Some(position) = ready.pop() {
        checked += 1;
        let function = &input[position];
        for target in occurrences(before, function.serial, function.machine)
            .iter()
            .filter_map(direct)
        {
            let target_index = index(input, target).unwrap();
            if omitted[target_index] {
                pending[target_index] -= 1;
                if pending[target_index] == 0 {
                    ready.push(target_index);
                }
            }
        }
    }
    assert_eq!(checked, removed, "cyclic omitted bodies");
    eprintln!(
        "DAG body liveness input={} published={} omitted={checked} original_direct_sites={sites}",
        input.len(),
        output.len()
    );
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
            target: format!("Machine(MachineId({target}))"),
            payload: [0; 32],
            arguments: None,
        }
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
