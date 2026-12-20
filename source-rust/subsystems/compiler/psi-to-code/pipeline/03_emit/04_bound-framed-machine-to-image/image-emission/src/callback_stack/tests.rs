// Unit tests for callback stack-demand composition: diamond deduplication, first-failure precedence, and all three `RosterLookup` tiers.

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
            measure(body, callback, children, None)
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

    let demand = |children| {
        derive_physical_stack_demand(&program, StackEntry::Primary(entry), children).unwrap()
    };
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
            None,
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

#[test]
fn roster_lookup_and_flat_children_preserve_order_and_first_duplicate_row() {
    let program = leaf_program();
    let psi = program.psi;
    let entry = program.functions[0].machine;
    let id = |slot| MachineFunctionIdentity::callback_thunk(psi, slot).unwrap();

    // 1. Small roster (<= 8, Linear path) with duplicate identity picks first row (cost 16, not 992).
    let small_roster: Vec<(usize, u64)> = vec![(0, 16), (1, 32), (0, 992), (2, 48)];
    assert!(matches!(
        RosterLookup::new(&small_roster, &|(slot, _)| id(*slot)),
        RosterLookup::Linear(_)
    ));
    let mut small_costs = Vec::new();
    let mut small_root_children = Vec::new();
    compose(
        CallbackStackBody {
            program: &program,
            entry,
            callbacks: vec![id(0), id(2), id(0)],
            entry_cost: 0,
        },
        &small_roster,
        |(slot, _)| id(*slot),
        |&(_, cost)| CallbackStackBody {
            program: &program,
            entry,
            callbacks: vec![],
            entry_cost: cost,
        },
        |body, callback, children| {
            if let Some(cb) = callback {
                small_costs.push((cb, body.entry_cost));
            } else {
                small_root_children = children.iter().map(|(cid, _)| *cid).collect();
            }
            measure(body, callback, children, None)
        },
    )
    .unwrap();
    assert_eq!(small_costs, vec![(id(0), 16), (id(2), 48)]);
    assert_eq!(small_root_children, vec![id(0), id(2)]);

    // 2. Large sorted roster (> 8, DirectSorted zero-alloc path) with duplicate identity
    // and > 16 root callbacks exercising reusable open-addressed dedup buckets.
    let mut sorted_roster: Vec<(usize, u64)> = Vec::new();
    for slot in 0..24 {
        sorted_roster.push((slot, 16));
    }
    // Duplicate slot 23 with huge cost after the first entry; must stay non-decreasing and pick first row.
    sorted_roster.push((23, 4096));
    assert!(matches!(
        RosterLookup::new(&sorted_roster, &|(slot, _)| id(*slot)),
        RosterLookup::DirectSorted(_)
    ));
    let mut wide_callbacks: Vec<MachineFunctionIdentity> = (0..24).map(&id).collect();
    wide_callbacks.extend((0..12).map(&id));
    let mut sorted_root_children = Vec::new();
    let mut sorted_slot0_children = Vec::new();
    compose(
        CallbackStackBody {
            program: &program,
            entry,
            callbacks: wide_callbacks.clone(),
            entry_cost: 0,
        },
        &sorted_roster,
        |(slot, _)| id(*slot),
        |&(slot, cost)| CallbackStackBody {
            program: &program,
            entry,
            callbacks: if slot == 0 {
                (1..20).map(&id).chain((1..6).map(&id)).collect()
            } else {
                vec![]
            },
            entry_cost: cost,
        },
        |body, callback, children| {
            if callback.is_some() {
                assert_eq!(body.entry_cost, 16, "duplicate row 4096 must not be chosen");
            }
            if callback == Some(id(0)) {
                sorted_slot0_children = children.iter().map(|(cid, _)| *cid).collect();
            } else if callback.is_none() {
                sorted_root_children = children.iter().map(|(cid, _)| *cid).collect();
            }
            measure(body, callback, children, None)
        },
    )
    .unwrap();
    assert_eq!(sorted_root_children, (0..24).map(&id).collect::<Vec<_>>());
    assert_eq!(sorted_slot0_children, (1..20).map(&id).collect::<Vec<_>>());

    // 3. Large unsorted roster (> 8, Indexed path) with duplicate identity picks first row.
    let mut unsorted_roster: Vec<(usize, u64)> = (0..24).rev().map(|slot| (slot, 16)).collect();
    unsorted_roster.push((0, 4096));
    assert!(matches!(
        RosterLookup::new(&unsorted_roster, &|(slot, _)| id(*slot)),
        RosterLookup::Indexed(_)
    ));
    let mut unsorted_root_children = Vec::new();
    compose(
        CallbackStackBody {
            program: &program,
            entry,
            callbacks: wide_callbacks,
            entry_cost: 0,
        },
        &unsorted_roster,
        |(slot, _)| id(*slot),
        |&(slot, cost)| CallbackStackBody {
            program: &program,
            entry,
            callbacks: if slot == 0 {
                (1..20).map(&id).chain((1..6).map(&id)).collect()
            } else {
                vec![]
            },
            entry_cost: cost,
        },
        |body, callback, children| {
            if callback.is_some() {
                assert_eq!(body.entry_cost, 16, "duplicate row 4096 must not be chosen");
            }
            if callback.is_none() {
                unsorted_root_children = children.iter().map(|(cid, _)| *cid).collect();
            }
            measure(body, callback, children, None)
        },
    )
    .unwrap();
    assert_eq!(unsorted_root_children, (0..24).map(&id).collect::<Vec<_>>());
}

#[test]
fn cohort_redirects_only_the_root_and_still_checks_the_compiled_entry() {
    let mut program = leaf_program();
    let primary = program.entry;
    let member = MachineId::new(2).unwrap();
    program.functions.push(PhysicalStackFunction {
        machine: member,
        local: LocalStackExtent::Finite(128),
        calls: vec![],
        foreign_calls: vec![],
    });
    let private = leaf_program();
    let identity = MachineFunctionIdentity::callback_thunk(program.psi, 0).unwrap();
    let run = |entry, selected, callback_entry| {
        derive(
            CallbackStackBody {
                program: &program,
                entry,
                callbacks: vec![identity],
                entry_cost: 0,
            },
            selected,
            std::slice::from_ref(&identity),
            |id| *id,
            |_| CallbackStackBody {
                program: &private,
                entry: callback_entry,
                callbacks: vec![],
                entry_cost: 0,
            },
        )
    };
    assert_eq!(
        run(primary, None, primary).unwrap().ceiling_bytes(),
        Some(16)
    );
    assert_eq!(
        run(primary, Some(member), primary).unwrap().ceiling_bytes(),
        Some(128)
    );
    assert!(matches!(
        run(member, Some(primary), primary),
        Err(Error::Body(StackDemandError::DifferentEntry { .. }))
    ));
    assert!(matches!(
        run(primary, Some(member), member),
        Err(Error::Body(StackDemandError::DifferentEntry { .. }))
    ));
    let missing = MachineId::new(3).unwrap();
    assert!(
        matches!(run(primary, Some(missing), primary), Err(Error::Body(StackDemandError::EntryFunctionMissing(id))) if id==missing)
    );
}
