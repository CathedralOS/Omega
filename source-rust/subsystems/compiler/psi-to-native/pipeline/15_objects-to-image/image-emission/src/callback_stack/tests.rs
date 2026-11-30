use super::*;
use machine_code::physical_stack::{LocalStackExtent, PhysicalStackFunction};
use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

fn leaf_program() -> PhysicalStackProgram {
    let psi = TerminalPsiIdentity {
        vocabulary_marker: VocabularyMarker::CURRENT,
        program_fingerprint: SemanticFingerprint::from_bytes([3; 32]),
    };
    let entry = MachineId::new(1).unwrap();
    PhysicalStackProgram {
        psi,
        entry,
        target: target::NativeTarget::linux_x64(),
        functions: vec![PhysicalStackFunction {
            machine: entry,
            local: LocalStackExtent::Finite(16),
            calls: vec![],
            foreign_calls: vec![],
        }],
    }
}

#[test]
fn diamond_evaluates_each_reachable_body_once_and_preserves_bridge_costs() {
    let program = leaf_program();
    let psi = program.psi;
    let entry = program.functions[0].machine;
    let identity = |row| MachineFunctionIdentity::callback_thunk(psi, row).unwrap();
    let body = |rows: &[usize], entry_cost| CallbackStackBody {
        program: &program,
        entry,
        callbacks: rows.iter().copied().map(identity).collect(),
        entry_cost,
    };
    // Root calls 0 and 1. Both call 2. An unreachable body calls itself.
    let edges: &[&[usize]] = &[&[2, 2], &[2], &[], &[3]];
    let mut visits = vec![];
    let actual = compose(
        body(&[0, 1, 0], 0),
        &[0, 1, 2, 3],
        |row| identity(*row),
        |&row| body(edges[row], 8 * (row as u64 + 1)),
        |body, callback, children| {
            visits.push(callback);
            measure(body, callback, children)
        },
    )
    .unwrap();
    assert_eq!(
        visits,
        [
            Some(identity(2)),
            Some(identity(0)),
            Some(identity(1)),
            None
        ]
    );

    let demand = |children| derive_physical_stack_demand(&program, entry, children).unwrap();
    let shared = demand(vec![]).with_entry_cost(24, 16).unwrap();
    let left = demand(vec![(identity(2), shared.clone())])
        .with_entry_cost(8, 16)
        .unwrap();
    let right = demand(vec![(identity(2), shared)])
        .with_entry_cost(16, 16)
        .unwrap();
    assert_eq!(
        actual,
        demand(vec![(identity(0), left), (identity(1), right)])
    );
}

#[test]
fn first_body_or_bridge_failure_precedes_a_later_missing_or_cyclic_edge() {
    let mut program = leaf_program();
    let entry = program.functions[0].machine;
    let child = MachineFunctionIdentity::callback_thunk(program.psi, 0).unwrap();
    let missing = MachineFunctionIdentity::callback_thunk(program.psi, 1).unwrap();
    let run = |program: &PhysicalStackProgram, root_edges: Vec<_>, child_edges: Vec<_>, cost| {
        let body = |callbacks, entry_cost| CallbackStackBody {
            program,
            entry,
            callbacks,
            entry_cost,
        };
        derive(
            body(root_edges, 0),
            &[child],
            |id| *id,
            |_| body(child_edges.clone(), cost),
        )
    };
    assert!(
        matches!(run(&program, vec![child, missing], vec![], u64::MAX),
        Err(Error::EntryCostOverflow(id)) if id == child)
    );
    assert!(matches!(
        run(&program, vec![child, missing], vec![], 0),
        Err(Error::MissingBody)
    ));
    assert!(
        matches!(run(&program, vec![child, missing], vec![child], 0),
        Err(Error::Cycle(machine)) if machine == entry)
    );
    program.functions[0].local = LocalStackExtent::Unaccounted;
    assert!(matches!(run(&program, vec![child, missing], vec![], 0),
        Err(Error::Body(StackDemandError::UnaccountedTerminalStack(machine))) if machine == entry));
}
