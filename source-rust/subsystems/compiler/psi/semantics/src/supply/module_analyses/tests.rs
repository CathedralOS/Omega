// Unit tests for `module_analyses`, verifying that shared closures,
// invalidation walks, and machine-slot lookups match the standalone oracle.

use super::*;
use crate::descriptors::descriptor_results::{terminal_graph_closure, terminal_graph_rows};
use semantic_vocabulary::{BlockId, ContractId, EdgeId, OperationId};
use terminal_psi::{
    Block, MachineContract, Operation, OperationKind, OperationResult, RegisterTargetApplicability,
    TerminalMachineResult, Terminator,
};

mod affine;

thread_local! {
    pub(super) static SECOND_PASS_BODIES: std::cell::RefCell<Vec<MachineId>> = const { std::cell::RefCell::new(Vec::new()) };
}

const ROOT: u64 = 1;
const SELECTING: u64 = 2;
const LEAF: u64 = 3;
const CALLS_MISSING: u64 = 4;
const REALIZATION: u64 = 5;
const MISSING: u64 = 9;

const KINDS: [DescriptorSlotKind; SLOT_KINDS] = [
    DescriptorSlotKind::Views,
    DescriptorSlotKind::References,
    DescriptorSlotKind::BorrowedStorage,
    DescriptorSlotKind::AccessOrigins,
];

fn id(number: u64) -> MachineId {
    MachineId::new(number).unwrap()
}

pub(crate) fn machine(identity: u64, operations: Vec<Operation>) -> TerminalMachine {
    let entry = BlockId::new(1).unwrap();
    let mut block = Block::plain(
        entry,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    block.operations = operations.into();
    TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: id(identity),
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry,
        blocks: vec![block].into(),
        contract: MachineContract {
            result: TerminalMachineResult::Unit,
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
    }
}

fn call(operation: u64, callee: u64) -> Operation {
    Operation::unsuspended(
        OperationId::new(operation).unwrap(),
        OperationResult::Unit,
        OperationKind::CallUnit {
            callee: id(callee),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
    )
}

/// The root calls machines 2 and 3. Machine 4 calls a machine the module does
/// not declare, so its row fails.
fn module() -> TerminalModule {
    let mut module = TerminalModule::for_entry(id(ROOT));
    // Declaration order differs from identity order, so module order and
    // sorted lookup are both exercised.
    module.machines = vec![
        machine(LEAF, Vec::new()),
        machine(ROOT, vec![call(1, SELECTING), call(2, LEAF)]),
        machine(REALIZATION, Vec::new()),
        machine(SELECTING, Vec::new()),
        machine(CALLS_MISSING, vec![call(5, MISSING)]),
    ];
    module
}

/// Every row field that can be printed, plus each call's targets.
fn shape(row: &DescriptorMachine) -> String {
    let calls = row
        .calls
        .iter()
        .map(|(position, calls)| {
            let targets = calls.as_ref().map(|calls| {
                calls
                    .iter()
                    .map(|call| match &call.target {
                        DescriptorInvocationTarget::Machine(callee) => {
                            format!("machine {callee:?}")
                        }
                        DescriptorInvocationTarget::PrepareWorker { worker, .. } => {
                            format!("prepare {worker:?}")
                        }
                        DescriptorInvocationTarget::Public {
                            effects_machine,
                            realizations,
                            invalidates_contents,
                            ..
                        } => format!(
                            "public {effects_machine:?} {realizations:?} {invalidates_contents}"
                        ),
                        DescriptorInvocationTarget::Provider {
                            invalidates_contents,
                            ..
                        } => format!("provider {invalidates_contents}"),
                    })
                    .collect::<Vec<_>>()
            });
            format!("{position:?}: {targets:?}")
        })
        .collect::<Vec<_>>();
    format!(
        "{:?} returns {:?} places {:?} types {:?} entry {:?} flow {:?} cases {:?} {:?} {:?} \
         origins {:?} projections {:?} queries {:?} producers {:?} literals {:?} \
         derivations {:?} unresolved {:?} exits {:?} calls {:?}",
        row.id,
        row.returns,
        row.places
            .iter()
            .map(|place| place.place)
            .collect::<Vec<_>>(),
        row.place_types,
        row.entry,
        row.flow.keys().collect::<Vec<_>>(),
        row.case_constructors,
        row.zeroed_case_roots,
        row.case_successors,
        row.originations,
        row.projections,
        row.contents_queries,
        row.payload_producers,
        row.unsigned_index_literals,
        row.storage_derivations,
        row.unresolved_contents_writes,
        row.normal_exits,
        calls,
    )
}

fn shapes<'a>(rows: impl IntoIterator<Item = &'a DescriptorMachine>) -> Vec<String> {
    rows.into_iter().map(shape).collect()
}

#[test]
fn reference_end_changes_follow_reverse_calls_once_in_identity_order() {
    let mut module = TerminalModule::for_entry(id(8000));
    module.machines = vec![
        machine(90, vec![call(1, 30)]),
        machine(8000, vec![call(1, 10)]),
        machine(75, vec![call(1, 5000)]),
        machine(10, vec![call(1, 30), call(2, 30), call(3, 90)]),
        machine(5000, Vec::new()),
        machine(30, vec![call(1, 90)]),
    ];
    let analyses = ModuleAnalyses::new(&module).unwrap();
    analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [id(8000), id(75)])
        .unwrap();
    // A local edit can also be reached through a summary change. In that
    // case its callers are affected too. Unrelated local edits stop there.
    assert_eq!(
        analyses.reference_end_affected_machines(&[id(5000), id(10), id(5000)], &[id(90), id(90)]),
        Some(vec![id(10), id(30), id(90), id(5000), id(8000)])
    );
    assert_eq!(
        analyses.reference_end_affected_machines(&[], &[id(5000)]),
        Some(vec![id(75), id(5000)])
    );
    assert_eq!(
        analyses.reference_end_affected_machines(&[], &[id(MISSING)]),
        None
    );
}

#[test]
fn failed_caller_rows_force_a_full_scan_only_for_summary_changes() {
    let module = module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    assert!(
        analyses
            .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [id(CALLS_MISSING)])
            .is_err()
    );
    assert_eq!(
        analyses.reference_end_affected_machines(&[], &[id(LEAF)]),
        None
    );
    assert_eq!(
        analyses.reference_end_affected_machines(&[id(LEAF), id(ROOT), id(LEAF)], &[]),
        Some(vec![id(ROOT), id(LEAF)])
    );
}

#[test]
fn a_closure_without_dynamic_calls_shares_the_rows_the_free_closure_builds() {
    let module = module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    for kind in KINDS {
        let expected = terminal_graph_closure(&module, [id(ROOT)], kind, &[]).unwrap();
        assert_eq!(expected.len(), 3, "{kind:?}");
        // A second request reads the rows the first one adapted.
        for _ in 0..2 {
            let rows = analyses.descriptor_closure(kind, [id(ROOT)]).unwrap();
            assert!(matches!(rows, DescriptorRows::Shared { .. }), "{kind:?}");
            assert_eq!(shapes(rows.iter()), shapes(&expected), "{kind:?}");
            for row in &expected {
                assert_eq!(
                    rows.machine(row.id).map(shape),
                    Some(shape(row)),
                    "{kind:?}"
                );
            }
            assert!(rows.machine(id(REALIZATION)).is_none());
        }
    }
}

/// The closure walk as it stood before the bundle: it sorts the machines,
/// adapts each reached body, and adapts every row again against the closure's
/// rows when a reached body calls dynamically. Kept as an independent oracle.
fn rows_before_the_bundle(
    module: &TerminalModule,
    roots: impl IntoIterator<Item = MachineId>,
    kind: DescriptorSlotKind,
) -> Vec<RowResult> {
    let mut machines = module.machines.iter().collect::<Vec<_>>();
    machines.sort_unstable_by_key(|machine| machine.id);
    if let Some(pair) = machines.windows(2).find(|pair| pair[0].id == pair[1].id) {
        return vec![Err(DescriptorGraphError::MissingOrAmbiguousMachine(
            pair[1].id,
        ))];
    }
    let find = |identity: MachineId| {
        machines
            .binary_search_by_key(&identity, |machine| machine.id)
            .ok()
            .map(|position| machines[position])
    };
    let zeroed_cases = ZeroedCases::new(&module.types.structural_types);
    let adapt = |body: &TerminalMachine, _closure: Option<&[DescriptorMachine]>| {
        terminal_flow::adapt(
            crate::storage::native_borrows::tracks_native_addresses(module),
            module,
            &machines,
            body,
            kind,
            &[],
            None,
            GenericCallInputs::default(),
            &zeroed_cases,
            None,
            None,
            None,
        )
    };
    let mut pending = roots.into_iter().collect::<Vec<_>>();
    // Each reached identity once, with its row or the failure to find it.
    let mut reached: Vec<(MachineId, RowResult)> = Vec::new();
    while let Some(identity) = pending.pop() {
        if reached.iter().any(|(seen, _)| *seen == identity) {
            continue;
        }
        let Some(body) = find(identity) else {
            reached.push((
                identity,
                Err(DescriptorGraphError::MissingOrAmbiguousMachine(identity)),
            ));
            continue;
        };
        let row = adapt(body, None);
        if let Ok(row) = &row {
            push_callees(row, &mut pending);
        }
        reached.push((identity, row));
    }
    // Declared machines in module order, then undeclared ones by identity.
    let mut rows = Vec::new();
    for body in &module.machines {
        if let Some(index) = reached.iter().position(|(seen, _)| *seen == body.id) {
            rows.push(reached.swap_remove(index).1);
        }
    }
    reached.sort_unstable_by_key(|(identity, _)| *identity);
    rows.extend(reached.into_iter().map(|(_, row)| row));
    if !rows
        .iter()
        .filter_map(|row| row.as_ref().ok())
        .any(|row| find(row.id).is_some_and(body_calls_dynamically))
    {
        return rows;
    }
    let (initial, failures): (Vec<_>, Vec<_>) = rows.into_iter().partition(Result::is_ok);
    let initial = initial.into_iter().map(Result::unwrap).collect::<Vec<_>>();
    let mut rows = initial
        .iter()
        .map(|row| adapt(find(row.id).unwrap(), Some(&initial)))
        .collect::<Vec<_>>();
    rows.extend(failures);
    rows
}

#[test]
fn closures_give_the_rows_the_walk_before_the_bundle_gave() {
    let module = module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    for kind in KINDS {
        for roots in [
            vec![id(ROOT)],
            vec![id(LEAF)],
            vec![id(CALLS_MISSING), id(ROOT)],
            vec![id(MISSING), id(ROOT)],
            module.machines.iter().map(|machine| machine.id).collect(),
        ] {
            let expected = row_results(&rows_before_the_bundle(&module, roots.clone(), kind));
            let context = format!("{kind:?}, {roots:?}");
            assert_eq!(
                row_results(&analyses.closure_rows(
                    kind,
                    roots.clone(),
                    &[],
                    GenericCallInputs::default()
                )),
                expected,
                "{context}"
            );
            let complete = expected.iter().cloned().collect::<Result<Vec<_>, _>>();
            assert_eq!(
                analyses
                    .descriptor_closure(kind, roots)
                    .map(|rows| shapes(rows.iter())),
                complete,
                "{context}"
            );
        }
    }
}

fn row_results(
    rows: &[Result<DescriptorMachine, DescriptorGraphError>],
) -> Vec<Result<String, DescriptorGraphError>> {
    rows.iter()
        .map(|row| row.as_ref().map(shape).map_err(|error| *error))
        .collect()
}

#[test]
fn a_closure_reaching_a_failed_or_undeclared_machine_is_refused_as_the_free_closure_refuses_it() {
    let module = module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    for kind in KINDS {
        for roots in [[id(CALLS_MISSING), id(ROOT)], [id(MISSING), id(ROOT)]] {
            let expected = terminal_graph_closure(&module, roots, kind, &[]).err();
            assert!(expected.is_some(), "{kind:?}, {roots:?}");
            assert_eq!(
                analyses.descriptor_closure(kind, roots).err(),
                expected,
                "{kind:?}, {roots:?}"
            );
            // The per-row list keeps each failure beside the rows that succeeded.
            let rows = analyses.closure_rows(kind, roots, &[], GenericCallInputs::default());
            assert!(rows.iter().any(Result::is_ok));
            assert_eq!(
                row_results(&rows),
                row_results(&terminal_graph_rows(&module, roots, kind, &[])),
                "{kind:?}, {roots:?}"
            );
        }
        assert_eq!(
            analyses
                .descriptor_closure(kind, [id(MISSING), id(ROOT)])
                .err(),
            Some(DescriptorGraphError::MissingOrAmbiguousMachine(id(MISSING)))
        );
    }
}

#[test]
fn callable_projection_preserves_every_body_and_missing_target_in_table_order() {
    let module = module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    let roots = module.machines.iter().map(|body| body.id);
    let expected = analyses.closure_rows(
        DescriptorSlotKind::References,
        roots,
        &[],
        GenericCallInputs::default(),
    );
    assert!(expected.iter().any(Result::is_err));
    assert_eq!(
        row_results(&analyses.callable_reference_rows()),
        row_results(&expected)
    );
}

#[test]
fn machine_slots_distinguish_the_first_machine_from_holes_and_sparse_ids() {
    let mut module = TerminalModule::for_entry(id(6));
    let empty = MachineSlots::new(&module).unwrap();
    assert_eq!(empty.slot(id(6)), None);

    module.machines = vec![machine(6, vec![]), machine(2, vec![]), machine(4, vec![])];
    let dense = MachineSlots::new(&module).unwrap();
    assert_eq!(dense.slot(id(6)), Some(0));
    assert_eq!(dense.slot(id(2)), Some(1));
    assert_eq!(dense.slot(id(4)), Some(2));
    assert_eq!(dense.slot(id(3)), None);
    assert_eq!(dense.slot(id(7)), None);
    assert_eq!(dense.slot(id((1u64 << 32) + 6)), None);

    module.machines.push(machine(u64::MAX, vec![]));
    let sparse = MachineSlots::new(&module).unwrap();
    assert_eq!(sparse.slot(id(6)), Some(0));
    assert_eq!(sparse.slot(id(u64::MAX)), Some(3));
    assert_eq!(sparse.slot(id(3)), None);
}

#[test]
fn a_module_that_declares_one_machine_twice_is_refused_as_the_free_closure_refuses_it() {
    let mut module = module();
    module.machines.push(machine(LEAF, Vec::new()));
    let expected = terminal_graph_closure(&module, [id(ROOT)], DescriptorSlotKind::Views, &[]);
    assert_eq!(
        expected.err(),
        Some(DescriptorGraphError::MissingOrAmbiguousMachine(id(LEAF)))
    );
    assert_eq!(
        ModuleAnalyses::new(&module).err(),
        Some(DescriptorGraphError::MissingOrAmbiguousMachine(id(LEAF)))
    );
}

#[test]
fn analyses_over_shared_rows_find_each_member_and_recognize_their_own_rows() {
    let module = module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    let rows = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [id(ROOT)])
        .unwrap();
    let other = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [id(ROOT)])
        .unwrap();
    let types = &module.types.structural_types;
    let analysis =
        crate::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(types, &rows);
    assert!(analysis.uses_source_graph(types, &rows));
    // Equal rows held by another closure value are not these rows.
    assert!(!analysis.uses_source_graph(types, &other));
    assert_eq!(
        analysis
            .compatibility_machines()
            .map(|row| row.id)
            .collect::<Vec<_>>(),
        vec![id(LEAF), id(ROOT), id(SELECTING)]
    );
}

#[test]
fn the_bundle_can_be_shared_between_threads() {
    fn shared<T: Sync>(_: &T) {}
    let module = module();
    let analyses = ModuleAnalyses::new(&module).unwrap();
    shared(&analyses);
    std::thread::scope(|scope| {
        for kind in KINDS {
            let analyses = &analyses;
            scope.spawn(move || {
                assert!(analyses.descriptor_closure(kind, [id(LEAF)]).is_ok());
            });
        }
    });
}

#[test]
fn seeded_borrowed_storage_semantics_reuses_rows_and_summaries_and_fails_closed() {
    let module = module();
    let leaf_slot = module.machine_position(id(LEAF)).unwrap();

    let first = ModuleAnalyses::new(&module).unwrap();
    let rows = first
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [id(ROOT)])
        .unwrap();
    let mut analysis = first.analysis(DescriptorSlotKind::BorrowedStorage, &rows);
    let _ = analysis.flow_arc(id(ROOT)).unwrap();
    analysis.publish_summary(id(LEAF));
    assert!(first.holds_summary(id(LEAF)));

    let mut detached = first.into_reusable();
    assert!(
        detached
            .take_borrowed_storage_semantics(leaf_slot, id(ROOT))
            .is_none(),
        "mismatched machine identity must fail closed"
    );
    let semantics = detached
        .take_borrowed_storage_semantics(leaf_slot, id(LEAF))
        .expect("adapted borrowed-storage slot must extract");

    let second = ModuleAnalyses::new(&module).unwrap();
    second.seed_borrowed_storage_semantics(&[(leaf_slot, semantics.clone())]);
    assert!(second.holds_summary(id(LEAF)));
    let seeded_rows = second
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [id(ROOT)])
        .unwrap();
    assert_eq!(
        seeded_rows.iter().map(|row| row.id).collect::<Vec<_>>(),
        vec![id(LEAF), id(ROOT), id(SELECTING)]
    );

    // Mismatched slot/identity must not populate summaries.
    let mismatched = ModuleAnalyses::new(&module).unwrap();
    let root_slot = module.machine_position(id(ROOT)).unwrap();
    mismatched.seed_borrowed_storage_semantics(&[(root_slot, semantics)]);
    assert!(!mismatched.holds_summary(id(LEAF)));
    assert!(!mismatched.holds_summary(id(ROOT)));
}

#[test]
fn workers_publish_only_selected_frames_with_a_shared_callee() {
    let mut module = TerminalModule::for_entry(id(ROOT));
    module.machines.push(machine(ROOT, Vec::new()));
    for caller in 2..=33 {
        module.machines.push(machine(caller, vec![call(1, ROOT)]));
    }

    let infer = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let mut analyses = ModuleAnalyses::new(&module).unwrap();
                crate::borrowed_storage::inferred_published_write_frames_for_in(
                    &mut analyses,
                    std::iter::empty(),
                    &|machine| machine.id != id(ROOT),
                )
                .unwrap()
            })
    };
    let serial = infer(1);
    let parallel = infer(3);
    assert_eq!(parallel.get(id(ROOT)), Some(&None));
    for caller in 2..=33 {
        assert!(serial.get(id(caller)).unwrap().is_some());
        assert_eq!(parallel.get(id(caller)), serial.get(id(caller)));
    }
}

#[test]
fn scoped_write_frame_rows_adapt_only_included_closure_with_exact_parity() {
    let module = module();
    let leaf_slot = module.machine_position(id(LEAF)).unwrap();
    let root_slot = module.machine_position(id(ROOT)).unwrap();

    let full_analyses = ModuleAnalyses::new(&module).unwrap();
    let full_rows = full_analyses
        .borrowed_storage_write_frame_rows_for(
            &(0..module.machines.len()).collect::<Vec<_>>(),
            &|_| Ok(()),
        )
        .unwrap();

    // Scoping to LEAF alone adapts LEAF and omits ROOT / SELECTING.
    let leaf_only_analyses = ModuleAnalyses::new(&module).unwrap();
    let leaf_only_rows = leaf_only_analyses
        .borrowed_storage_write_frame_rows_for(&[leaf_slot], &|_| {
            panic!("unexpected unreadable graph")
        })
        .unwrap();
    assert_eq!(
        leaf_only_rows.iter().map(|row| row.id).collect::<Vec<_>>(),
        vec![id(LEAF)]
    );

    // Scoping to ROOT pulls in ROOT's transitive callees (LEAF, SELECTING)
    // and produces the exact same rows as the full module scan.
    let root_closure_analyses = ModuleAnalyses::new(&module).unwrap();
    let root_closure_rows = root_closure_analyses
        .borrowed_storage_write_frame_rows_for(&[root_slot], &|_| {
            panic!("unexpected unreadable graph")
        })
        .unwrap();
    let closure_ids: Vec<_> = root_closure_rows.iter().map(|row| row.id).collect();
    assert_eq!(closure_ids, vec![id(LEAF), id(ROOT), id(SELECTING)]);
    let full_ids: Vec<_> = full_rows.iter().map(|row| row.id).collect();
    assert!(closure_ids.iter().all(|machine| full_ids.contains(machine)));
    assert!(full_ids.len() > closure_ids.len());
}

#[test]
fn reading_callee_edges_after_eviction_keeps_body_rows_cold() {
    let module = module();
    let mut analyses = ModuleAnalyses::new(&module).unwrap();
    for kind in KINDS {
        let expected = terminal_graph_closure(&module, [id(ROOT)], kind, &[]).unwrap();
        let rows = analyses.descriptor_closure(kind, [id(ROOT)]).unwrap();
        assert_eq!(shapes(rows.iter()), shapes(&expected));
        let root = module.machine_position(id(ROOT)).unwrap();
        let edges = analyses
            .shared_row(kind, analyses.family(kind), root)
            .as_ref()
            .unwrap()
            .callees
            .clone();
        analyses.evict_descriptor_rows();
        let rows = analyses.descriptor_closure(kind, [id(ROOT)]).unwrap();
        let restored = analyses.family(kind).by_slot[root]
            .get()
            .unwrap()
            .as_ref()
            .unwrap();
        assert!(Arc::ptr_eq(&edges, &restored.callees));
        let mut callees = Vec::new();
        rows.visit_callees(|machine| callees.push(machine));
        assert_eq!(callees, [id(SELECTING), id(LEAF)]);
        assert_eq!(
            rows.view().machine_ids().collect::<Vec<_>>(),
            [id(LEAF), id(ROOT), id(SELECTING)]
        );
        let analysis = analyses.analysis(kind, &rows);
        let _permissions = crate::descriptors::dataflow::engine::PermissionStates::new(&analysis);
        assert_eq!(analyses.family(kind).populated_rows(), 1);
        assert_eq!(shapes(rows.iter()), shapes(&expected));
        assert_eq!(analyses.family(kind).populated_rows(), 3);
    }
}

#[test]
fn direct_frames_validate_targets_outside_the_requested_wave() {
    use crate::borrowed_storage::{DirectWriteFrameRequest, direct_write_frame_dependencies};
    let mut module = TerminalModule::for_entry(id(ROOT));
    for number in 1..=256 {
        module.machines.push(machine(number, Vec::new()));
    }
    let requests = [DirectWriteFrameRequest {
        owner: id(ROOT),
        static_callbacks: &[],
        forwarded_calls: &[],
    }];
    assert_eq!(
        direct_write_frame_dependencies(&module, &requests)
            .unwrap()
            .len(),
        1
    );
    module.machines.push(machine(257, vec![call(1, 258)]));
    let error = direct_write_frame_dependencies(&module, &requests).unwrap_err();
    assert_eq!(error.machine, Some(id(258)));
    module.machines.push(machine(258, Vec::new()));
    assert_eq!(
        direct_write_frame_dependencies(&module, &requests)
            .unwrap()
            .len(),
        1
    );
    module.machines.swap(0, 1);
    let error = direct_write_frame_dependencies(&module, &requests).unwrap_err();
    assert_eq!(error.machine, Some(id(2)));
}

#[test]
fn unreadable_frame_override_invalidates_all_of_its_callers() {
    let mut module = module();
    let intermediate = module.machine_position(id(SELECTING)).unwrap();
    module.machines[intermediate] = machine(SELECTING, vec![call(1, CALLS_MISSING)]);
    let root = module.machine_position(id(ROOT)).unwrap();
    let missing = module.machine_position(id(CALLS_MISSING)).unwrap();
    let mut replacements = vec![false; module.machines.len()];
    replacements[missing] = true;
    let analyses = ModuleAnalyses::new(&module).unwrap();
    let override_cache = WriteFrameOverrideCache::new(module.machines.len());
    let hybrid = analyses
        .hybrid_write_frame_rows(&[root], &replacements, &override_cache, &|error| {
            assert_eq!(error.machine(), id(CALLS_MISSING));
            Ok(())
        })
        .unwrap();
    assert!(!hybrid.view().contains_member(id(CALLS_MISSING)));
    assert!(hybrid.is_affected(missing));
    assert!(hybrid.is_affected(intermediate));
    assert!(hybrid.is_affected(root));
    assert!(!hybrid.is_affected(module.machine_position(id(LEAF)).unwrap()));
}

#[test]
fn frame_waves_release_temporary_callees_but_keep_summaries_and_input_rows() {
    // Span two warm waves with both callers and temporary callees subject to eviction.
    const LAST_CALLER: u64 = 2 + 2048 + 1;
    let mut module = TerminalModule::for_entry(id(ROOT));
    module.machines.push(machine(ROOT, Vec::new()));
    module.machines.push(machine(SELECTING, Vec::new()));
    for caller in 3..=LAST_CALLER {
        module
            .machines
            .push(machine(caller, vec![call(1, ROOT), call(2, SELECTING)]));
    }
    let kind = DescriptorSlotKind::BorrowedStorage;
    let mut analyses = ModuleAnalyses::new(&module).unwrap();
    analyses.descriptor_closure(kind, [id(ROOT)]).unwrap();
    let frames = crate::borrowed_storage::inferred_published_write_frames_for_in(
        &mut analyses,
        std::iter::empty(),
        &|machine| machine.id.get() >= 3,
    )
    .unwrap();
    assert_eq!(frames.get(id(ROOT)), Some(&None));
    assert_eq!(frames.get(id(SELECTING)), Some(&None));
    assert_eq!(frames.get(id(LAST_CALLER)), Some(&Some(Vec::new())));
    let family = analyses.family(kind);
    assert!(family.adapted(0).is_some());
    assert_eq!(family.populated_rows(), 1);
    assert!(family.callees_by_slot[1].get().is_some());
    let summaries = analyses.borrowed_storage_summaries().unwrap();
    assert!(summaries.precise_write_frame(id(3)).is_some());
}

#[test]
fn recursive_callees_precede_their_callers_even_with_a_lower_numbered_root() {
    let mut module = TerminalModule::for_entry(id(ROOT));
    // 1 -> (2 <-> 3) -> 4 -> (5 <-> 6) -> 7, with a second path
    // from 2 to 5. The parent components must wait for the lower cycle.
    module.machines = vec![
        machine(1, vec![call(1, 2)]),
        machine(2, vec![call(1, 3), call(2, 5)]),
        machine(3, vec![call(1, 2), call(2, 4)]),
        machine(4, vec![call(1, 6)]),
        machine(5, vec![call(1, 6), call(2, 7)]),
        machine(6, vec![call(1, 5)]),
        machine(7, Vec::new()),
    ];
    let slots = (0..module.machines.len()).collect::<Vec<_>>();
    for width in [1, 2, 3] {
        let waves = crate::borrowed_storage::bottom_up_slot_waves(&module, &slots, width);
        assert!(
            waves
                .iter()
                .all(|wave| !wave.is_empty() && wave.len() <= width)
        );
        assert_eq!(waves.concat(), [6, 4, 5, 3, 1, 2, 0]);
    }
}

#[test]
fn last_hybrid_root_is_prepared_even_when_its_edges_are_cached() {
    let module = module();
    let root = module.machine_position(id(ROOT)).unwrap();
    let mut analyses = ModuleAnalyses::new(&module).unwrap();
    let kind = DescriptorSlotKind::BorrowedStorage;
    analyses.descriptor_closure(kind, [id(ROOT)]).unwrap();
    analyses.evict_descriptor_rows();
    let mut replacements = vec![false; module.machines.len()];
    replacements[module.machine_position(id(SELECTING)).unwrap()] = true;
    let override_cache = WriteFrameOverrideCache::new(module.machines.len());
    let hybrid = analyses
        .hybrid_write_frame_rows(&[root], &replacements, &override_cache, &|_| {
            panic!("all reachable rows are readable")
        })
        .unwrap();
    assert!(hybrid.is_affected(root));
    assert!(analyses.family(kind).adapted(root).is_some());
    assert_eq!(analyses.family(kind).populated_rows(), 1);
}

#[test]
fn editing_a_callee_after_wave_eviction_invalidates_its_edges() {
    let mut module = TerminalModule::for_entry(id(ROOT));
    module.machines = (1..=130)
        .map(|number| machine(number, Vec::new()))
        .collect();
    module.machines[0] = machine(ROOT, vec![call(1, 65)]);
    module.machines[64] = machine(65, vec![call(1, 130)]);
    let kind = DescriptorSlotKind::BorrowedStorage;
    let mut analyses = ModuleAnalyses::new(&module).unwrap();
    let rows = analyses.descriptor_closure(kind, [id(ROOT)]).unwrap();
    assert_eq!(
        rows.view().machine_ids().collect::<Vec<_>>(),
        [id(ROOT), id(65), id(130)]
    );
    analyses.evict_descriptor_rows();
    let reusable = analyses.into_reusable();

    module.machines[64] = machine(65, vec![call(1, 131)]);
    let updated = ModuleAnalyses::from_reusable(&module, reusable, &[64]).unwrap();
    assert!(updated.descriptor_closure(kind, [id(ROOT)]).is_err());
}

#[test]
fn wave_body_slab_parity_across_module_analyses_and_w1b_passes_with_cleared_blocks() {
    let blocks_module = module();
    let mut slab_module = blocks_module.clone();
    slab_module.pack_wave_bodies_and_clear_blocks();
    assert!(slab_module.machines.iter().all(|m| m.blocks.is_empty()));
    assert!(!slab_module.wave_bodies.is_empty());

    // 1. ModuleAnalyses: tiles, callee_may_store, has_dynamic_calls, descriptor_closure,
    //    borrowed_storage_closure, and affine plans.
    let mut blocks_analyses = ModuleAnalyses::new(&blocks_module).expect("blocks analyses");
    let mut slab_analyses = ModuleAnalyses::new(&slab_module).expect("slab analyses");
    blocks_analyses.prepare_tiles(false);
    slab_analyses.prepare_tiles(false);

    assert_eq!(
        blocks_analyses.callee_may_store(),
        slab_analyses.callee_may_store()
    );
    assert_eq!(
        blocks_analyses.has_dynamic_calls(),
        slab_analyses.has_dynamic_calls()
    );
    for slot in 0..blocks_module.machines.len() {
        assert_eq!(
            blocks_analyses.tile_summary(slot),
            slab_analyses.tile_summary(slot),
            "tile summary parity at slot {slot}"
        );
    }

    for kind in [
        DescriptorSlotKind::BorrowedStorage,
        DescriptorSlotKind::Views,
        DescriptorSlotKind::References,
    ] {
        let blocks_rows = blocks_analyses
            .descriptor_closure(kind, [id(ROOT)])
            .expect("blocks descriptor closure");
        let slab_rows = slab_analyses
            .descriptor_closure(kind, [id(ROOT)])
            .expect("slab descriptor closure");
        assert_eq!(
            blocks_rows.view().machine_ids().collect::<Vec<_>>(),
            slab_rows.view().machine_ids().collect::<Vec<_>>(),
            "descriptor closure IDs parity for {kind:?}"
        );
        for (left, right) in blocks_rows.view().iter().zip(slab_rows.view().iter()) {
            assert_eq!(left.id, right.id);
            assert_eq!(left.entry, right.entry);
            assert_eq!(left.flow.len(), right.flow.len());
            assert_eq!(left.calls.len(), right.calls.len());
            assert_eq!(left.normal_exits, right.normal_exits);
            assert_eq!(left.places.len(), right.places.len());
        }
    }

    assert_eq!(
        format!(
            "{:?}",
            blocks_analyses.affine(id(ROOT)).map(|a| a.plan().is_ok())
        ),
        format!(
            "{:?}",
            slab_analyses.affine(id(ROOT)).map(|a| a.plan().is_ok())
        ),
    );

    // 2. control_graph::normal_completion_possible & required_invocation
    assert_eq!(
        crate::control_graph::normal_completion_possible(&blocks_module, id(ROOT)),
        crate::control_graph::normal_completion_possible(&slab_module, id(ROOT)),
    );
    assert_eq!(
        crate::control_graph::normal_return_possible_through_direct_calls(&blocks_module, id(ROOT)),
        crate::control_graph::normal_return_possible_through_direct_calls(&slab_module, id(ROOT)),
    );

    // 3. invocations::validate_empty_erased_invocation_inputs
    assert_eq!(
        crate::validate_empty_erased_invocation_inputs(&blocks_module, id(ROOT)),
        crate::validate_empty_erased_invocation_inputs(&slab_module, id(ROOT)),
    );

    // 4. synchronization::component_tokens
    assert_eq!(
        crate::synchronization::component_tokens(&blocks_module, id(ROOT)),
        crate::synchronization::component_tokens(&slab_module, id(ROOT)),
    );

    // 5. activation_storage::validate_module
    assert_eq!(
        crate::activation_storage::validate_module(&blocks_module),
        crate::activation_storage::validate_module(&slab_module),
    );
}
