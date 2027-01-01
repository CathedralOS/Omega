use super::*;
use semantic_vocabulary::{BlockId, BoundaryMachineId, ContractId, EdgeId, InvocationSite};
use std::hint::black_box;
use std::time::Instant;
use terminal_check_tables::program::LoweredBuildSelection;
use terminal_psi::{Block, Operation, OperationKind, OperationResult, Terminator};

fn selection(machine: u64, operation: u64) -> LoweredBuildSelectionCall {
    LoweredBuildSelectionCall {
        machine: MachineId::new(machine).unwrap(),
        operation: OperationId::new(operation).unwrap(),
        selection: LoweredBuildSelection::DescribeService {
            source_span: Default::default(),
            service_path: format!("service_{machine}_{operation}").into_boxed_str(),
        },
    }
}

#[test]
fn selection_sites_preserve_first_exact_match() {
    for mut rows in [
        vec![],
        vec![selection(1, 1), selection(1, 2), selection(2, 1)],
        vec![selection(2, 1), selection(1, 2), selection(1, 1)],
    ] {
        if !rows.is_empty() {
            rows.push(selection(2, 1));
        }
        let sites = SelectionSites::new(&rows);
        for machine in (1..=3).map(|raw| MachineId::new(raw).unwrap()) {
            for operation in (1..=3).map(|raw| OperationId::new(raw).unwrap()) {
                let expected = rows
                    .iter()
                    .find(|row| row.machine == machine && row.operation == operation);
                assert_eq!(
                    sites.get(machine, operation).map(std::ptr::from_ref),
                    expected.map(std::ptr::from_ref)
                );
            }
        }
    }
}

/// Time only the Stage 07 boundary walk and selection join. Construct the
/// module outside the trials and check every matched site against its caller.
#[test]
fn selection_scaling() {
    let block = BlockId::new(1).unwrap();
    let mut machines = Vec::new();
    let mut rows = Vec::new();
    for raw in 1..=10_000 {
        let row = selection(raw, 1 + raw % 100);
        let mut machine =
            crate::empty_test_machine(row.machine, block, ContractId::new(raw).unwrap());
        let mut body = Block::plain(
            block,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        );
        body.operations = (1..=100)
            .map(|position| {
                let operation = OperationId::new(position).unwrap();
                let kind = if operation == row.operation {
                    OperationKind::BoundaryCall {
                        boundary: BoundaryMachineId::new(1).unwrap(),
                        arguments: Vec::new().into(),
                        structural_arguments: Vec::new().into(),
                        completion_receipts: Vec::new().into(),
                        requirement_obligations: Vec::new().into(),
                    }
                } else {
                    OperationKind::Call {
                        callee: MachineId::new(1).unwrap(),
                        arguments: Vec::new().into(),
                        erased_arguments: Vec::new().into(),
                        erased_proof_arguments: Vec::new().into(),
                        requirement_obligations: Vec::new().into(),
                        crash_continuations: Vec::new().into(),
                    }
                };
                Operation::unsuspended(operation, OperationResult::Unit, kind)
            })
            .collect();
        machine.blocks.push(body);
        machines.push(machine);
        rows.push(row);
    }
    let mut trials = [Vec::new(), Vec::new(), Vec::new()];
    for round in 0..8 {
        for offset in 0..3 {
            let mode = (offset + round) % 3;
            let started = Instant::now();
            let index = (mode == 1).then(|| SelectionSites::new(black_box(&rows)));
            let mut matched = 0;
            for machine in black_box(&machines) {
                for invocation in machine.boundary_invocations() {
                    let InvocationSite::Operation(operation) = invocation.site else {
                        panic!("expected ordinary call")
                    };
                    let row = match &index {
                        Some(index) => index.get(machine.id, operation).unwrap(),
                        None if mode == 0 => rows
                            .iter()
                            .find(|row| row.machine == machine.id && row.operation == operation)
                            .unwrap(),
                        None => &rows[matched],
                    };
                    assert!(std::ptr::eq(black_box(row), &rows[matched]));
                    matched += 1;
                }
            }
            let elapsed = started.elapsed().as_nanos();
            assert_eq!(matched, rows.len());
            if round != 0 {
                trials[mode].push(elapsed);
            }
        }
    }
    eprintln!(
        "operation_bytes={} counts=10000x100 reference_probes=50005000 trials_ns [scan, indexed, walk_only]={trials:?}",
        std::mem::size_of::<Operation>()
    );
}
