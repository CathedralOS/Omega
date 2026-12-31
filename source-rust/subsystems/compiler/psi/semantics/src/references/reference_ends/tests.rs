// Unit tests for reference-end candidates and dead-tail cutoffs.

use super::*;
use semantic_vocabulary::{
    ContractId, IntegerSign, IntegerType, ScalarType, StructuralPlaceKind, StructuralTypeId,
    ValueId,
};
use terminal_psi::{
    Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
    RegisterTargetApplicability, StructuralMultiplicity, StructuralOperationResult,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralPlaceDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape, SuccessorEdge, TerminalIdentityIndex,
    TerminalMachine, TerminalMachineResult, ValueDeclaration,
};

fn release_location(place: u64) -> DescriptorLocation {
    DescriptorLocation {
        root: PlaceId::new(place).unwrap(),
        path: Vec::new(),
    }
}

fn release_candidates(count: u64) -> Vec<(DescriptorLocation, Option<Candidate>)> {
    (1..=count)
        .map(|place| {
            let location = release_location(place);
            let candidate = Candidate {
                argument: StructuralArgument {
                    place: location.root,
                    path: Vec::new().into(),
                    access: StructuralAccess::Owned,
                },
            };
            (location, Some(candidate))
        })
        .collect()
}

#[test]
fn vacant_retained_input_positions_have_no_index() {
    assert_eq!(retained_input_index(0), None);
    assert_eq!(retained_input_index(1), Some(0));
    assert_eq!(
        retained_input_index(u32::MAX),
        Some((u32::MAX - 1) as usize)
    );
}

#[test]
fn live_parents_match_all_three_candidate_graphs_and_seed_sets() {
    let locations = |mask: u8| {
        (0..3)
            .filter(|slot| mask & (1 << slot) != 0)
            .map(|slot| release_location(slot + 1))
            .collect::<Vec<_>>()
    };
    let mut parents = LiveParents::default();
    for graph in 0u8..64 {
        let mut dependencies = Vec::new();
        let mut direct = [0u8; 3];
        let mut bit = 1;
        for (child, targets) in direct.iter_mut().enumerate() {
            for parent in 0..3 {
                if child == parent {
                    continue;
                }
                if graph & bit != 0 {
                    *targets |= 1 << parent;
                    dependencies.push((
                        release_location(child as u64 + 1),
                        release_location(parent as u64 + 1),
                    ));
                }
                bit <<= 1;
            }
        }
        for seeds in 0u8..8 {
            let mut expected = seeds;
            // Every reachable vertex has a simple path of at most two edges.
            for _ in 0..2 {
                let previous = expected;
                for (child, targets) in direct.iter().enumerate() {
                    if previous & (1 << child) != 0 {
                        expected |= targets;
                    }
                }
            }
            let mut live = locations(seeds);
            parents.propagate(&dependencies, &mut live);
            assert_eq!(live, locations(expected), "graph {graph}, seeds {seeds}");
        }
    }
}

#[test]
fn live_parents_follow_paths_once_across_shared_ancestors_and_cycles() {
    use crate::descriptor_lifetimes::DescriptorPathSegment::FixedIndex;
    let path = |index| DescriptorLocation {
        root: PlaceId::new(1).unwrap(),
        path: vec![FixedIndex(index)],
    };
    let dependencies = [(0, 1), (1, 0), (2, 1), (3, 1), (4, 2), (4, 3), (5, 5)]
        .map(|(child, parent)| (path(child), path(parent)));
    let mut parents = LiveParents::default();
    let mut live = vec![path(4), path(6)];
    parents.propagate(&dependencies, &mut live);
    assert_eq!(live, [0, 1, 2, 3, 4, 6].map(path));

    let mut other = vec![path(2)];
    parents.propagate(&dependencies[..3], &mut other);
    assert_eq!(other, [0, 1, 2].map(path));
    parents.propagate(&dependencies, &mut other);
    assert_eq!(other, [0, 1, 2].map(path));
}

#[test]
fn release_order_reuses_scratch_for_branches_pruned_ancestors_and_cycles() {
    let mut order = ReleaseOrder::default();
    let dependency = |(child, parent)| (release_location(child), release_location(parent));
    let mut ordered = Vec::new();
    let places = |ordered: &[Candidate]| {
        ordered
            .iter()
            .map(|candidate| candidate.argument.place.get())
            .collect::<Vec<_>>()
    };
    let branches = [(2, 1), (3, 1), (4, 2), (5, 3), (6, 3)].map(dependency);
    assert!(order.emit(&mut release_candidates(6), &branches, &mut ordered));
    assert_eq!(places(&ordered), [4, 2, 5, 6, 3, 1]);

    // Place 7 survives. Its two parents and the cycle above them must
    // survive too, while the independent pair still ends child first.
    let retained = [(1, 2), (2, 1), (3, 1), (4, 2), (6, 5), (7, 3), (7, 4)].map(dependency);
    assert!(order.emit(&mut release_candidates(6), &retained, &mut ordered));
    assert_eq!(places(&ordered[6..]), [6, 5]);

    let mut selected = release_candidates(3);
    let cycle = [(1, 2), (2, 1)].map(dependency);
    assert!(!order.emit(&mut selected, &cycle, &mut ordered));
    assert_eq!(places(&ordered), [4, 2, 5, 6, 3, 1, 6, 5]);
    assert!(selected[0].1.is_some() && selected[1].1.is_some() && selected[2].1.is_none());

    let shared_child = [(3, 1), (3, 2)].map(dependency);
    assert!(order.emit(&mut release_candidates(3), &shared_child, &mut ordered));
    assert_eq!(places(&ordered[8..]), [3, 1, 2]);
}

fn block_edge(target: BlockId, ordinal: u32) -> crate::descriptor_lifetimes::DescriptorFlowEdge {
    crate::descriptor_lifetimes::DescriptorFlowEdge {
        borrowed_header_ends: std::sync::Arc::from([]),
        definitions: Vec::new(),
        edge: None,
        effects: Vec::new(),
        target: (target, ordinal),
        parameters: Vec::new(),
        bindings: Vec::new(),
    }
}

#[test]
fn block_cycle_membership_matches_reachability_for_all_four_block_graphs() {
    use crate::descriptor_lifetimes::DescriptorFlowStep;
    let mut module = cyclic_ancestry_module(false, false);
    let machine = &mut module.machines[0];
    machine.blocks.truncate(4);
    let ids = [1, 2, 3, 4].map(|id| BlockId::new(id).unwrap());
    for (block, id) in machine.blocks.iter_mut().zip(ids) {
        block.id = id;
    }
    // The twelve directed cross-block edges can each be present or absent.
    for mask in 0..(1 << 12) {
        let mut reachable = [0u8; 4];
        let mut flow = FlatIdMap::new();
        let mut bit = 1;
        for (source, source_id) in ids.into_iter().enumerate() {
            let mut step = DescriptorFlowStep::default();
            for (target, target_id) in ids.into_iter().enumerate() {
                if source == target {
                    continue;
                }
                if mask & bit != 0 {
                    reachable[source] |= 1 << target;
                    step.successors.push(block_edge(target_id, 0));
                }
                bit <<= 1;
            }
            flow.insert((source_id, 0), step);
        }
        for (via, _) in ids.iter().enumerate() {
            let targets = reachable[via];
            for row in &mut reachable {
                if *row & (1 << via) != 0 {
                    *row |= targets;
                }
            }
        }
        let graph = analyze_block_graph(machine, &flow);
        for (slot, targets) in reachable.into_iter().enumerate() {
            assert_eq!(
                graph.is_in_cycle(slot),
                targets & (1 << slot) != 0,
                "graph {mask}, slot {slot}"
            );
        }
    }
}

#[test]
fn sparse_block_ranges_keep_backedges_and_unknown_entries_conservative() {
    use crate::descriptor_lifetimes::DescriptorFlowStep;
    let mut module = cyclic_ancestry_module(false, false);
    let machine = &mut module.machines[0];
    let [first, second, third, last, unknown] =
        [10, 20, 30, 40, 50].map(|id| BlockId::new(id).unwrap());
    machine.blocks.truncate(4);
    for (block, id) in machine.blocks.iter_mut().zip([last, third, first, second]) {
        block.id = id;
    }
    let mut flow = FlatIdMap::new();
    for (source, ordinal, target, entry) in [
        (second, 0, first, 0),
        (first, 0, first, 1),
        (first, 1, second, 0),
        (first, 2, third, 1),
        (last, 2, last, 1),
    ] {
        let mut step = DescriptorFlowStep::default();
        step.successors.push(block_edge(target, entry));
        flow.insert((source, ordinal), step);
    }
    let graph = analyze_block_graph(machine, &flow);
    assert!(!graph.dense && !graph.is_acyclic);
    assert_eq!(
        (0..4)
            .map(|slot| graph.is_in_cycle(slot))
            .collect::<Vec<_>>(),
        [true, true, false, true]
    );
    assert_eq!(
        (0..4)
            .map(|slot| graph.is_unsafe_block(slot))
            .collect::<Vec<_>>(),
        [false, false, true, true]
    );
    let mut step = DescriptorFlowStep::default();
    step.successors.push(block_edge(unknown, 0));
    let graph = analyze_block_graph(machine, &FlatIdMap::from([((first, 0), step)]));
    assert!(!graph.is_acyclic);
    assert_eq!(
        (0..4)
            .map(|slot| graph.is_in_cycle(slot))
            .collect::<Vec<_>>(),
        [false; 4]
    );
}

fn cyclic_ancestry_module(cyclic: bool, with_exit_operation: bool) -> TerminalModule {
    let m_id = MachineId::new(1).unwrap();
    let scalar_type = StructuralTypeId::new(1).unwrap();
    let reference_type = StructuralTypeId::new(2).unwrap();
    let scalar_declaration = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: scalar_type,
        identity: TerminalIdentityIndex(1),
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        )),
        scalar_restriction: None,
    };
    let ref_declaration = StructuralTypeDeclaration {
        id: reference_type,
        identity: TerminalIdentityIndex(2),
        shape: StructuralTypeShape::Reference {
            referent: scalar_type,
            access: StructuralAccess::SharedBorrow,
        },
        ..scalar_declaration.clone()
    };

    let p_in = PlaceId::new(1).unwrap();
    let p_init_sub = PlaceId::new(2).unwrap();
    let p_a = PlaceId::new(3).unwrap();
    let p_b = PlaceId::new(4).unwrap();
    let p_sub_a = PlaceId::new(5).unwrap();
    let p_sub_b = PlaceId::new(6).unwrap();

    let v_c1 = ValueId::new(1).unwrap();
    let v_c2 = ValueId::new(2).unwrap();
    let v_out = ValueId::new(3).unwrap();

    let b_entry = BlockId::new(1).unwrap();
    let b_loop = BlockId::new(2).unwrap();
    let b_back_a = BlockId::new(3).unwrap();
    let b_check_b = BlockId::new(4).unwrap();
    let b_back_b = BlockId::new(5).unwrap();
    let b_exit = BlockId::new(6).unwrap();

    let op_init = OperationId::new(1).unwrap();
    let op_reborrow_a = OperationId::new(2).unwrap();
    let op_reborrow_b = OperationId::new(3).unwrap();
    let op_exit_const = OperationId::new(4).unwrap();

    let owned = |place: PlaceId| StructuralArgument {
        place,
        path: Vec::new().into(),
        access: StructuralAccess::Owned,
    };
    let reborrow = |id: OperationId, src: PlaceId, dst: PlaceId| {
        Operation::unsuspended(
            id,
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: dst,
                structural_type: reference_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::EstablishReference {
                source: StructuralArgument {
                    place: src,
                    path: vec![StructuralPathSegment::Referent].into(),
                    access: StructuralAccess::SharedBorrow,
                },
                storage: None,
            },
        )
    };
    let edge_to = |edge: u64, target: BlockId, args: Vec<StructuralArgument>| SuccessorEdge {
        edge: EdgeId::new(edge).unwrap(),
        target,
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        structural_arguments: args.into(),
        cleanup_actions: Vec::new().into(),
    };

    let mut entry_block = Block::plain(
        b_entry,
        Vec::new(),
        Terminator::Jump {
            edge: EdgeId::new(1).unwrap(),
            target: b_loop,
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![owned(p_in), owned(p_init_sub)].into(),
            cleanup_actions: Vec::new().into(),
        },
    );
    entry_block.operations = vec![reborrow(op_init, p_in, p_init_sub)].into();

    let mut loop_block = Block::plain(
        b_loop,
        Vec::new(),
        Terminator::Conditional {
            condition: v_c1,
            when_true: edge_to(2, b_back_a, Vec::new()).into(),
            when_false: edge_to(3, b_check_b, Vec::new()).into(),
        },
    );
    loop_block.structural_parameters = vec![
        StructuralParameterDeclaration {
            place: p_a,
            position: 0,
            structural_type: reference_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        },
        StructuralParameterDeclaration {
            place: p_b,
            position: 1,
            structural_type: reference_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        },
    ]
    .into();
    let mut back_a_block = Block::plain(
        b_back_a,
        Vec::new(),
        Terminator::Jump {
            edge: EdgeId::new(4).unwrap(),
            target: b_loop,
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: vec![owned(p_a), owned(p_sub_a)].into(),
            cleanup_actions: Vec::new().into(),
        },
    );
    back_a_block.operations = vec![reborrow(op_reborrow_a, p_a, p_sub_a)].into();

    let check_b_block = Block::plain(
        b_check_b,
        Vec::new(),
        Terminator::Conditional {
            condition: v_c2,
            when_true: edge_to(5, b_back_b, Vec::new()).into(),
            when_false: edge_to(6, b_exit, Vec::new()).into(),
        },
    );

    let (back_b_op, back_b_arguments) = if cyclic {
        (
            reborrow(op_reborrow_b, p_b, p_sub_b),
            vec![owned(p_sub_b), owned(p_b)],
        )
    } else {
        (
            reborrow(op_reborrow_b, p_a, p_sub_b),
            vec![owned(p_a), owned(p_sub_b)],
        )
    };
    let mut back_b_block = Block::plain(
        b_back_b,
        Vec::new(),
        Terminator::Jump {
            edge: EdgeId::new(7).unwrap(),
            target: b_loop,
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: back_b_arguments.into(),
            cleanup_actions: Vec::new().into(),
        },
    );
    back_b_block.operations = vec![back_b_op].into();

    let mut exit_block = Block::plain(
        b_exit,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(8).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    if with_exit_operation {
        exit_block.operations = vec![Operation::unsuspended(
            op_exit_const,
            OperationResult::Scalar(ValueDeclaration {
                id: v_out,
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::BooleanConstant { value: true },
        )]
        .into();
    }

    let mut machine = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: m_id,
        attachment: None,
        ranked_scc: None,
        structural_places: vec![
            StructuralPlaceDeclaration {
                id: p_in,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            },
            StructuralPlaceDeclaration {
                id: p_init_sub,
                kind: StructuralPlaceKind::OperationResult {
                    producer: op_init,
                    structural_type: reference_type,
                },
            },
            StructuralPlaceDeclaration {
                id: p_a,
                kind: StructuralPlaceKind::BlockParameter {
                    block: b_loop,
                    position: 0,
                },
            },
            StructuralPlaceDeclaration {
                id: p_b,
                kind: StructuralPlaceKind::BlockParameter {
                    block: b_loop,
                    position: 1,
                },
            },
            StructuralPlaceDeclaration {
                id: p_sub_a,
                kind: StructuralPlaceKind::OperationResult {
                    producer: op_reborrow_a,
                    structural_type: reference_type,
                },
            },
            StructuralPlaceDeclaration {
                id: p_sub_b,
                kind: StructuralPlaceKind::OperationResult {
                    producer: op_reborrow_b,
                    structural_type: reference_type,
                },
            },
        ]
        .into(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: b_entry,
        blocks: vec![
            entry_block,
            loop_block,
            back_a_block,
            check_b_block,
            back_b_block,
            exit_block,
        ]
        .into(),
        contract: MachineContract {
            result: TerminalMachineResult::Unit,
            parameters: vec![
                ValueDeclaration {
                    id: v_c1,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                },
                ValueDeclaration {
                    id: v_c2,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                },
            ],
            structural_parameters: vec![StructuralParameterDeclaration {
                place: p_in,
                position: 0,
                structural_type: reference_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            }],
            parameter_order: vec![
                BoundaryParameterKind::Scalar,
                BoundaryParameterKind::Scalar,
                BoundaryParameterKind::Structural,
            ],
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
    };
    let _ = &mut machine;
    let mut module = TerminalModule::for_entry(m_id);
    module.types.structural_types = vec![scalar_declaration, ref_declaration];
    module.machines = vec![machine];
    module
}

#[test]
fn reference_end_classification_preserves_the_cause_and_location() {
    use crate::descriptor_results::FlowLocationError;
    let module = cyclic_ancestry_module(false, false);
    let machine = &module.machines[0];
    let block = machine
        .blocks
        .iter()
        .find(|block| !block.operations.is_empty())
        .unwrap();
    let position = (block.id, 0);
    let backing = Error::from_graph(
        &module,
        FlowLocationError::InexactReferenceBacking.at(machine.id, position),
    );
    assert_eq!(backing.kind, ErrorKind::InexactReferenceBacking);
    assert_eq!(backing.operation, Some(block.operations[0].id));
    let stale = Error::from_graph(
        &module,
        FlowLocationError::InvalidStorage("stale storage").at(machine.id, position),
    );
    assert_eq!(stale.kind, ErrorKind::InvalidIdentity);
    for operation in [None, backing.operation] {
        let inventory = Error::non_finite_inventory(machine.id, operation);
        assert_eq!(inventory.kind, ErrorKind::NonFiniteInventory);
        assert_eq!(inventory.operation, operation);
    }
}

#[test]
fn cyclic_descriptor_ancestry_reports_real_edge_and_operation_coordinates() {
    let acyclic = cyclic_ancestry_module(false, false);
    assert!(
        candidates(&acyclic).is_ok(),
        "acyclic descriptor ancestry twin must succeed"
    );

    let cyclic_at_terminator = cyclic_ancestry_module(true, false);
    let error = candidates(&cyclic_at_terminator)
        .expect_err("cyclic descriptor ancestry at terminator must fail");
    assert_eq!(error.kind, ErrorKind::CyclicAncestry);
    assert_eq!(error.block, Some(BlockId::new(6).unwrap()));
    assert_eq!(error.edge, Some(EdgeId::new(8).unwrap()));
    assert!(
        error.operation.is_some(),
        "cyclic terminator error should keep a fallback borrow-formation operation"
    );

    let cyclic_at_operation = cyclic_ancestry_module(true, true);
    let op_error = candidates(&cyclic_at_operation)
        .expect_err("cyclic descriptor ancestry before exit operation must fail");
    assert_eq!(op_error.kind, ErrorKind::CyclicAncestry);
    assert_eq!(op_error.block, Some(BlockId::new(6).unwrap()));
    assert_eq!(op_error.operation, Some(OperationId::new(4).unwrap()));
    assert_eq!(op_error.edge, None);
}

#[test]
fn candidate_waves_publish_a_shared_callee_and_preserve_slot_order() {
    let mut module = cyclic_ancestry_module(false, false);
    let callee = MachineId::new(33).unwrap();
    let leaf = module.machines[0].clone();
    for identity in 2..=33 {
        let mut machine = leaf.clone();
        machine.id = MachineId::new(identity).unwrap();
        module.machines.push(machine);
    }
    for machine in &mut module.machines[..32] {
        machine.blocks[5].operations = vec![Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee,
                arguments: vec![ValueId::new(1).unwrap(), ValueId::new(2).unwrap()].into(),
                structural_arguments: vec![StructuralArgument {
                    place: PlaceId::new(3).unwrap(),
                    path: Default::default(),
                    access: StructuralAccess::Owned,
                }]
                .into(),
                erased_arguments: Default::default(),
                erased_proof_arguments: Default::default(),
                claim_transfers: Default::default(),
                requirement_obligations: Default::default(),
                crash_continuations: Default::default(),
            },
        )]
        .into();
    }
    let run = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let analyses = crate::ModuleAnalyses::new_for_storage(&module, false).unwrap();
                let wave = CandidateWave::new(
                    &analyses,
                    module.machines.iter().map(|body| body.id).collect(),
                )
                .ok()
                .unwrap();
                let results = wave
                    .map_nonempty(workers > 1, |slot, candidates, _| {
                        if workers > 1 && slot != 32 {
                            assert!(analyses.holds_summary(callee));
                        }
                        (slot, format!("{candidates:?}"))
                    })
                    .ok()
                    .unwrap();
                assert!(analyses.holds_summary(callee));
                assert!(!results.is_empty());
                results
            })
    };
    assert_eq!(run(1), run(16));
}

#[test]
fn reference_end_workers_preserve_candidates_and_first_cyclic_ancestry() {
    let mut module = cyclic_ancestry_module(false, false);
    for identity in 2..=32 {
        let mut machine = module.machines[0].clone();
        machine.id = MachineId::new(identity).unwrap();
        module.machines.push(machine);
    }
    let serial = worker_budget::ExecutionBudget::with_workers(1).unwrap();
    let parallel = worker_budget::ExecutionBudget::with_workers(3).unwrap();
    let expected = serial.run(|| candidates(&module)).ok().unwrap();
    let actual = parallel.run(|| candidates(&module)).ok().unwrap();
    for machine in &module.machines {
        assert_eq!(expected.get(machine.id), actual.get(machine.id));
    }

    // Either cyclic body can complete first. Report the earlier machine
    // even if the other worker reaches its invalid operation sooner.
    for (slot, with_exit_operation) in [(3, false), (21, true)] {
        let mut cyclic = cyclic_ancestry_module(true, with_exit_operation);
        let mut machine = cyclic.machines.pop().unwrap();
        machine.id = module.machines[slot].id;
        module.machines[slot] = machine;
    }
    let first = serial.run(|| candidates(&module)).expect_err("cycle");
    assert_eq!(first.machine, module.machines[3].id);
    assert_eq!(first.kind, ErrorKind::CyclicAncestry);
    let error = parallel.run(|| candidates(&module)).expect_err("cycle");
    assert_eq!(error.machine, first.machine);
    assert_eq!(error.kind, first.kind);
    assert_eq!(error.edge, first.edge);
    assert_eq!(error.operation, first.operation);
    assert_eq!(error.block, first.block);
}

#[test]
fn reference_wave_refuses_a_sparse_roster_even_when_skipped() {
    let mut module = cyclic_ancestry_module(false, false);
    let sparse = MachineId::new(42).unwrap();
    module.machines[0].id = sparse;
    let analyses = crate::ModuleAnalyses::new(&module).unwrap();
    let error = CandidateWave::new(&analyses, Vec::new()).err().unwrap();
    assert_eq!(error.machine, sparse);
    assert_eq!(error.kind, ErrorKind::InvalidIdentity);
}

#[test]
fn reference_wave_shares_only_the_requested_root_in_its_original_family() {
    let mut module = cyclic_ancestry_module(false, false);
    let first = MachineId::new(1).unwrap();
    let second = MachineId::new(2).unwrap();
    let skipped = MachineId::new(3).unwrap();
    for machine in [second, skipped] {
        let mut body = module.machines[0].clone();
        body.id = machine;
        module.machines.push(body);
    }
    let empty = MachineId::new(4).unwrap();
    let mut body = module.machines[0].clone();
    body.id = empty;
    body.blocks = Default::default();
    module.machines.push(body);
    let analyses = crate::ModuleAnalyses::new(&module).unwrap();
    let wave = CandidateWave::new(&analyses, vec![second, first, empty])
        .ok()
        .unwrap();
    assert!(wave.for_machine(skipped).ok().unwrap().is_none());
    let (candidates, history) = wave.for_machine(empty).ok().unwrap().unwrap();
    assert!(candidates.is_empty() && history.is_none());
    let (actual, history) = wave.for_machine(first).ok().unwrap().unwrap();
    assert_eq!(
        Some(&actual),
        candidates_in(&analyses).ok().unwrap().get(first)
    );
    let history = history.expect("concrete root computed its storage history");
    let kind = DescriptorSlotKind::BorrowedStorage;
    let rows = analyses.descriptor_closure(kind, [first]).unwrap();
    let prepare = || {
        analyses
            .analysis(kind, &rows)
            .with_reference_history(Some(&history))
    };
    assert!(history.shares_history_with(prepare(), 0));
    assert!(!history.shares_history_with(prepare(), 128));

    let independent = crate::ModuleAnalyses::new(&module).unwrap();
    let other_rows = independent.descriptor_closure(kind, [first]).unwrap();
    let separate = independent
        .analysis(kind, &other_rows)
        .with_reference_history(Some(&history));
    assert!(!history.shares_history_with(separate, 0));
}

#[test]
fn candidates_for_machines_in_scopes_work_and_falls_back_when_cold() {
    let mut two_machine = cyclic_ancestry_module(false, false);
    let machine_1 = MachineId::new(1).unwrap();
    let machine_2 = MachineId::new(2).unwrap();
    let mut second = two_machine.machines[0].clone();
    second.id = machine_2;
    two_machine.machines.push(second);

    // Cold analyses fail closed to full scan when summary-changed edits
    // exist and another borrowed-storage machine has no warm row yet.
    let cold = crate::ModuleAnalyses::new(&two_machine).unwrap();
    assert_eq!(
        cold.reference_end_affected_machines(&[], &[machine_1]),
        None
    );
    assert_eq!(
        cold.reference_end_affected_machines(&[machine_1], &[]),
        Some(vec![machine_1])
    );

    // After warming via a full pass, summary-changed edits with no callers
    // scope strictly to the edited machine.
    let full = candidates_in(&cold)
        .ok()
        .expect("full pass must succeed on acyclic module");
    assert_eq!(
        cold.reference_end_affected_machines(&[], &[machine_1]),
        Some(vec![machine_1])
    );
    let scoped = candidates_for_machines_in(&cold, Some(&[machine_1]))
        .ok()
        .expect("scoped pass must succeed on acyclic module");
    assert_eq!(scoped.get(machine_1), full.get(machine_1));
    assert!(scoped.get(machine_2).unwrap().is_empty());

    // Negative control: excluding a cyclic machine skips its walk while
    // selecting it reports the exact cyclic-ancestry error.
    let cyclic = cyclic_ancestry_module(true, false);
    let cyclic_analyses = crate::ModuleAnalyses::new(&cyclic).unwrap();
    let skipped = candidates_for_machines_in(&cyclic_analyses, Some(&[]))
        .ok()
        .expect("skipping cyclic machine must succeed");
    assert!(skipped.get(machine_1).unwrap().is_empty());
    let Err(selected_err) = candidates_for_machines_in(&cyclic_analyses, Some(&[machine_1])) else {
        panic!("selecting cyclic machine must still report its error");
    };
    assert_eq!(selected_err.kind, ErrorKind::CyclicAncestry);
    let wave = CandidateWave::new(&cyclic_analyses, vec![machine_1])
        .ok()
        .unwrap();
    let Err(error) = wave.for_machine(machine_1) else {
        panic!("the worker must reject the same cyclic ancestry");
    };
    assert_eq!(error.kind, selected_err.kind);
    assert_eq!(error.operation, selected_err.operation);
}

#[test]
fn fixed_array_symmetry_collapsing_preserves_explicit_and_symmetric_candidates() {
    let m_id = MachineId::new(1).unwrap();
    let scalar_type = StructuralTypeId::new(1).unwrap();
    let reference_type = StructuralTypeId::new(2).unwrap();
    let array_type = StructuralTypeId::new(3).unwrap();
    let scalar_declaration = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: scalar_type,
        identity: TerminalIdentityIndex(1),
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        )),
        scalar_restriction: None,
    };
    let ref_declaration = StructuralTypeDeclaration {
        id: reference_type,
        identity: TerminalIdentityIndex(2),
        shape: StructuralTypeShape::Reference {
            referent: scalar_type,
            access: StructuralAccess::SharedBorrow,
        },
        ..scalar_declaration.clone()
    };
    let array_declaration = StructuralTypeDeclaration {
        id: array_type,
        identity: TerminalIdentityIndex(3),
        shape: StructuralTypeShape::FixedArray {
            element: reference_type,
            length: terminal_psi::ArrayExtent::Literal(32),
        },
        ..scalar_declaration.clone()
    };

    let p_arr = PlaceId::new(1).unwrap();
    let p_copy = PlaceId::new(2).unwrap();
    let b_entry = BlockId::new(1).unwrap();
    let op_read_3 = OperationId::new(1).unwrap();

    let mut entry_block = Block::plain(
        b_entry,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    // Explicitly observe element [3] at ordinal 0; elements [0..3, 4..32]
    // are symmetric and dead immediately at ordinal 0, while [3] becomes
    // dead only at ordinal 1 (the terminator).
    entry_block.operations = vec![Operation::unsuspended(
        op_read_3,
        OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
            place: p_copy,
            structural_type: reference_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        })),
        OperationKind::EstablishReference {
            source: StructuralArgument {
                place: p_arr,
                path: vec![
                    StructuralPathSegment::FixedIndex(3),
                    StructuralPathSegment::Referent,
                ]
                .into(),
                access: StructuralAccess::SharedBorrow,
            },
            storage: None,
        },
    )]
    .into();

    let machine = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: m_id,
        attachment: None,
        ranked_scc: None,
        structural_places: vec![
            StructuralPlaceDeclaration {
                id: p_arr,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            },
            StructuralPlaceDeclaration {
                id: p_copy,
                kind: StructuralPlaceKind::OperationResult {
                    producer: op_read_3,
                    structural_type: reference_type,
                },
            },
        ]
        .into(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: b_entry,
        blocks: vec![entry_block].into(),
        contract: MachineContract {
            result: TerminalMachineResult::Unit,
            parameters: Vec::new(),
            structural_parameters: vec![StructuralParameterDeclaration {
                place: p_arr,
                position: 0,
                structural_type: array_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            }],
            parameter_order: vec![BoundaryParameterKind::Structural],
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
    };
    let mut module = TerminalModule::for_entry(m_id);
    module.types.structural_types = vec![scalar_declaration, ref_declaration, array_declaration];
    module.machines = vec![machine];

    let table = candidates(&module)
        .ok()
        .expect("32-element fixed array machine must succeed");
    let per_pos = table.get(m_id).expect("machine entry");
    let at_entry = per_pos
        .get(&(b_entry, 0))
        .expect("31 unused elements die at entry");
    assert_eq!(at_entry.len(), 31);
    let mut dead_at_entry: Vec<u64> = at_entry
        .iter()
        .map(|c| {
            assert_eq!(c.argument.place, p_arr);
            match c.argument.path.as_slice() {
                [StructuralPathSegment::FixedIndex(k)] => *k,
                other => panic!("unexpected path: {other:?}"),
            }
        })
        .collect();
    dead_at_entry.sort_unstable();
    let expected_at_entry: Vec<u64> = (0..32).filter(|&k| k != 3).collect();
    assert_eq!(dead_at_entry, expected_at_entry);

    let at_term = per_pos
        .get(&(b_entry, 1))
        .expect("element [3] and its copy die at terminator");
    assert!(at_term.iter().any(|c| {
        c.argument.place == p_arr
            && c.argument.path.as_slice() == [StructuralPathSegment::FixedIndex(3)]
    }));
}

#[test]
fn flat_candidates_preserves_sorted_keys_overwrite_and_group_appends() {
    let first_block = BlockId::new(1).unwrap();
    let second_block = BlockId::new(2).unwrap();
    let make = |place: u64| Candidate {
        argument: StructuralArgument {
            place: PlaceId::new(place).unwrap(),
            path: Vec::new().into(),
            access: StructuralAccess::Owned,
        },
    };
    let mut table = Candidates::from([
        ((second_block, 1), vec![make(2)]),
        ((first_block, 3), vec![make(1)]),
        ((second_block, 1), vec![make(3)]),
    ]);
    assert_eq!(table.len(), 2);
    assert_eq!(
        table.keys().copied().collect::<Vec<_>>(),
        vec![(first_block, 3), (second_block, 1)]
    );
    assert_eq!(table.get(&(second_block, 1)).unwrap().len(), 1);
    assert_eq!(
        table.get(&(second_block, 1)).unwrap()[0].argument.place,
        PlaceId::new(3).unwrap()
    );
    table.releases.push(make(4));
    table.finish_append((second_block, 1));
    table.releases.push(make(5));
    table.finish_append((first_block, 0));
    assert_eq!(
        table.keys().copied().collect::<Vec<_>>(),
        vec![(first_block, 0), (first_block, 3), (second_block, 1)]
    );
    assert_eq!(table.get(&(second_block, 1)).unwrap().len(), 2);
    assert_eq!(table.find_position((first_block, 0)), Ok(0));
    assert_eq!(table.find_position((second_block, 0)), Err(2));
    assert_eq!(table.find_position((second_block, 2)), Err(3));

    // Appending in the middle moves subsequent groups intact. Replacing
    // with an empty group keeps the key, while an empty append is a no-op.
    table.releases.extend([make(6), make(7)]);
    table.finish_append((first_block, 3));
    assert_eq!(
        table.get(&(first_block, 3)).unwrap(),
        [make(1), make(6), make(7)]
    );
    // Same-sized, shrinking and growing replacements must return the
    // original order and leave the following group's releases untouched.
    let middle = (first_block, 3);
    let old = table.insert(middle, vec![make(8), make(9), make(10)]);
    assert_eq!(old.unwrap(), [make(1), make(6), make(7)]);
    assert_eq!(table.get(&middle).unwrap(), [make(8), make(9), make(10)]);
    assert_eq!(table.get(&(second_block, 1)).unwrap(), [make(3), make(4)]);
    let old = table.insert(middle, vec![make(11)]);
    assert_eq!(old.unwrap(), [make(8), make(9), make(10)]);
    let old = table.insert(middle, vec![make(1), make(6), make(7)]);
    assert_eq!(old.unwrap(), [make(11)]);
    assert_eq!(table.iter().next_back().unwrap().1, [make(3), make(4)]);
    let old = table.insert(middle, Vec::new());
    assert_eq!(old.unwrap(), [make(1), make(6), make(7)]);
    assert_eq!(table.insert(middle, Vec::new()), Some(Vec::new()));
    table.finish_append((second_block, 2));
    assert_eq!(table.len(), 3);
    assert_eq!(table.get(&(first_block, 3)).unwrap(), []);
    assert_eq!(table.get(&(second_block, 1)).unwrap(), [make(3), make(4)]);
    assert_eq!(table.iter().next_back().unwrap().1, [make(3), make(4)]);
    assert_eq!(
        table.values().map(<[_]>::len).collect::<Vec<_>>(),
        [1, 0, 2]
    );

    let mut groups = table.into_iter();
    assert_eq!(groups.next().unwrap(), ((first_block, 0), vec![make(5)]));
    assert_eq!(
        groups.next_back().unwrap(),
        ((second_block, 1), vec![make(3), make(4)])
    );
    assert_eq!(groups.next().unwrap(), ((first_block, 3), vec![]));
    assert_eq!(groups.len(), 0);
}

#[test]
fn structural_type_table_and_invocation_owner_dedup_handle_dense_and_sparse() {
    let mut type_table: StructuralTypeTable<u64> = StructuralTypeTable::new();
    for raw_id in [1u64, 5, 4095, 4096, 10_000, 99_999] {
        let type_id = semantic_vocabulary::StructuralTypeId::new(raw_id).unwrap();
        assert_eq!(
            *type_table.get_or_insert_with(type_id, || raw_id * 10),
            raw_id * 10
        );
        assert_eq!(
            *type_table
                .get_or_try_insert_with::<()>(type_id, || Ok(999))
                .unwrap(),
            raw_id * 10
        );
    }
    // Trigger overflow growth above 16 sparse structural types.
    for offset in 0..32u64 {
        let raw_id = 50_000 + offset * 3;
        let type_id = semantic_vocabulary::StructuralTypeId::new(raw_id).unwrap();
        assert_eq!(
            *type_table.get_or_insert_with(type_id, || raw_id + 1),
            raw_id + 1
        );
    }
    for offset in 0..32u64 {
        let raw_id = 50_000 + offset * 3;
        let type_id = semantic_vocabulary::StructuralTypeId::new(raw_id).unwrap();
        assert_eq!(*type_table.get_or_insert_with(type_id, || 0), raw_id + 1);
    }

    let mut small_owners = SeenInvocationOwners::for_call_count(4);
    let op1 = crate::descriptor_results::DescriptorInvocationOwner::Operation(
        OperationId::new(1).unwrap(),
    );
    let op2 = crate::descriptor_results::DescriptorInvocationOwner::Operation(
        OperationId::new(2).unwrap(),
    );
    assert!(small_owners.insert(op1));
    assert!(!small_owners.insert(op1));
    assert!(small_owners.insert(op2));

    let mut open_owners = SeenInvocationOwners::for_call_count(20);
    for ordinal in 0..20u32 {
        let owner = crate::descriptor_results::DescriptorInvocationOwner::Cleanup {
            edge: EdgeId::new(7).unwrap(),
            action_ordinal: ordinal,
        };
        assert!(open_owners.insert(owner));
        assert!(!open_owners.insert(owner));
    }

    let mut segments_table = ResolvedSegmentTable::default();
    for field_ordinal in (0..24usize).rev() {
        let key = [
            crate::descriptor_lifetimes::DescriptorPathSegment::FixedIndex(field_ordinal as u64),
        ];
        let expected = [terminal_psi::StructuralPathSegment::FixedIndex(
            field_ordinal as u64,
        )];
        let mut built = 0usize;
        let inserted = segments_table
            .get_or_try_insert_with::<()>(&key, || {
                built += 1;
                Ok(Some(expected.to_vec()))
            })
            .unwrap();
        assert_eq!(built, 1);
        assert_eq!(inserted, Some(expected.as_slice()));
        let reused = segments_table
            .get_or_try_insert_with::<()>(&key, || {
                built += 1;
                Ok(None)
            })
            .unwrap();
        assert_eq!(built, 1);
        assert_eq!(reused, Some(expected.as_slice()));
    }
    assert!(!segments_table.slots.is_empty());
    let missing_key = [crate::descriptor_lifetimes::DescriptorPathSegment::FixedIndex(999)];
    let missing = segments_table
        .get_or_try_insert_with::<()>(&missing_key, || Ok(None))
        .unwrap();
    assert_eq!(missing, None);
}

fn pack_machine_body(
    blocks: &[Block],
) -> (
    terminal_psi::machines::body_slab::WaveBodySlab,
    terminal_psi::machines::body_slab::MachineBodySpan,
) {
    let mut builder = terminal_psi::machines::body_slab::WaveBodyBuilder::new(0);
    let span = builder.push_blocks(blocks);
    (builder.finish(), span)
}

fn assert_error_eq(left: &Error, right: &Error) {
    assert_eq!(left.kind, right.kind);
    assert_eq!(left.machine, right.machine);
    assert_eq!(left.operation, right.operation);
    assert_eq!(left.edge, right.edge);
    assert_eq!(left.block, right.block);
    assert_eq!(left.detail, right.detail);
}

#[test]
fn slab_block_graph_and_dead_tail_cutoff_match_blocks_without_reading_machine_blocks() {
    use crate::descriptor_lifetimes::DescriptorFlowStep;

    // 1. Dense 4-block graph parity (all 4,096 graphs).
    let mut module = cyclic_ancestry_module(false, false);
    let machine = &mut module.machines[0];
    machine.blocks.truncate(4);
    let ids = [1, 2, 3, 4].map(|id| BlockId::new(id).unwrap());
    for (block, id) in machine.blocks.iter_mut().zip(ids) {
        block.id = id;
    }
    let (dense_slab, dense_span) = pack_machine_body(&machine.blocks);
    for mask in (0..(1 << 12)).step_by(17) {
        let mut flow = FlatIdMap::new();
        let mut bit = 1;
        for (source, source_id) in ids.into_iter().enumerate() {
            let mut step = DescriptorFlowStep::default();
            for (target, target_id) in ids.into_iter().enumerate() {
                if source == target {
                    continue;
                }
                if mask & bit != 0 {
                    step.successors.push(block_edge(target_id, 0));
                }
                bit <<= 1;
            }
            flow.insert((source_id, 0), step);
        }
        let expected = analyze_block_graph(machine, &flow);
        let actual = analyze_block_graph_slab(&dense_slab, dense_span, &flow);
        assert_eq!(expected.is_acyclic, actual.is_acyclic);
        assert_eq!(expected.dense, actual.dense);
        assert_eq!(expected.ids, actual.ids);
        assert_eq!(expected.flags, actual.flags);
    }

    // 2. Sparse out-of-order blocks parity.
    let [first, second, third, last] = [10, 20, 30, 40].map(|id| BlockId::new(id).unwrap());
    for (block, id) in machine.blocks.iter_mut().zip([last, third, first, second]) {
        block.id = id;
    }
    let (sparse_slab, sparse_span) = pack_machine_body(&machine.blocks);
    let mut sparse_flow = FlatIdMap::new();
    for (source, ordinal, target, entry) in [
        (second, 0, first, 0),
        (first, 0, first, 1),
        (first, 1, second, 0),
        (first, 2, third, 1),
        (last, 2, last, 1),
    ] {
        let mut step = DescriptorFlowStep::default();
        step.successors.push(block_edge(target, entry));
        sparse_flow.insert((source, ordinal), step);
    }
    let expected_sparse = analyze_block_graph(machine, &sparse_flow);
    let actual_sparse = analyze_block_graph_slab(&sparse_slab, sparse_span, &sparse_flow);
    assert_eq!(expected_sparse.is_acyclic, actual_sparse.is_acyclic);
    assert_eq!(expected_sparse.dense, actual_sparse.dense);
    assert_eq!(expected_sparse.ids, actual_sparse.ids);
    assert_eq!(expected_sparse.flags, actual_sparse.flags);

    // 3. Dead-tail cutoff parity with `machine.blocks` explicitly cleared!
    let full_module = cyclic_ancestry_module(false, false);
    let analyses = crate::ModuleAnalyses::new(&full_module).unwrap();
    let machine_id = full_module.machines[0].id;
    let rows = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [machine_id])
        .unwrap();
    let mut analysis = analyses.analysis(DescriptorSlotKind::BorrowedStorage, &rows);
    let flow = analysis.compact_flow_arc(machine_id).unwrap();
    let predecessors = FlowPredecessors::new(&*flow);
    let (full_slab, full_span) = pack_machine_body(&full_module.machines[0].blocks);

    let mut header_only_machine = full_module.machines[0].clone();
    header_only_machine.blocks = Default::default();

    let expected_cutoff = dead_tail_cutoff(
        &full_module,
        &full_module.machines[0],
        &*flow,
        &predecessors,
    );
    let actual_cutoff = dead_tail_cutoff_slab(
        &full_module,
        &header_only_machine,
        &full_slab,
        full_span,
        &*flow,
        &predecessors,
    );
    let expected_indexed = dead_tail_cutoff_indexed(
        &full_module,
        analyses.types(),
        &full_module.machines[0],
        &*flow,
        &predecessors,
    );
    let actual_indexed = dead_tail_cutoff_indexed_slab(
        &full_module,
        analyses.types(),
        &header_only_machine,
        &full_slab,
        full_span,
        &*flow,
        &predecessors,
    );
    assert_eq!(expected_cutoff.is_acyclic(), actual_cutoff.is_acyclic());
    assert_eq!(expected_indexed.is_acyclic(), actual_indexed.is_acyclic());
    for place in &full_module.machines[0].structural_places {
        assert_eq!(
            expected_cutoff.stop_for(place.id),
            actual_cutoff.stop_for(place.id)
        );
        assert_eq!(
            expected_indexed.stop_for(place.id),
            actual_indexed.stop_for(place.id)
        );
    }
}

#[test]
fn slab_reference_ends_match_blocks_for_acyclic_cyclic_calls_and_empty_machine_blocks() {
    // 1. Acyclic positive parity via CandidateWave::for_machine_slab,
    // candidates_for_machine_slab, AND direct machine_candidates_slab with empty `blocks`.
    let acyclic = cyclic_ancestry_module(false, false);
    let machine_id = acyclic.machines[0].id;
    let analyses = crate::ModuleAnalyses::new(&acyclic).unwrap();
    let (slab, span) = pack_machine_body(&acyclic.machines[0].blocks);

    let wave = CandidateWave::new(&analyses, vec![machine_id])
        .ok()
        .unwrap();
    let (expected_candidates, _) = wave.for_machine(machine_id).ok().unwrap().unwrap();
    let (slab_wave_candidates, _) = wave
        .for_machine_slab(machine_id, &slab, span)
        .ok()
        .unwrap()
        .unwrap();
    let standalone_slab = candidates_for_machine_slab(&analyses, machine_id, &slab, span)
        .ok()
        .unwrap();
    assert_eq!(expected_candidates, slab_wave_candidates);
    assert_eq!(expected_candidates, standalone_slab);

    // Prove machine_candidates_slab never reads `machine.blocks` by clearing them.
    let rows = analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [machine_id])
        .unwrap();
    let prepared = rows.machine(machine_id).unwrap();
    let mut analysis = analyses.analysis(DescriptorSlotKind::BorrowedStorage, &rows);
    let flow = analysis.compact_flow_arc(machine_id).unwrap();
    let mut header_only = acyclic.machines[0].clone();
    header_only.blocks = Default::default();
    let mut scratch = MachineCandidatesScratch::default();
    let direct_slab = machine_candidates_slab(
        &analyses,
        &header_only,
        &slab,
        span,
        prepared,
        &*flow,
        &mut analysis,
        &mut scratch,
    )
    .ok()
    .unwrap();
    assert_eq!(expected_candidates, direct_slab);

    // 2. Negative error parity: cyclic ancestry at terminator AND at operation,
    // verifying exact (kind, machine, operation, edge, block, detail) equality
    // even when `header_only.blocks` is empty!
    for with_exit_operation in [false, true] {
        let cyclic = cyclic_ancestry_module(true, with_exit_operation);
        let cyclic_id = cyclic.machines[0].id;
        let cyclic_analyses = crate::ModuleAnalyses::new(&cyclic).unwrap();
        let (cyclic_slab, cyclic_span) = pack_machine_body(&cyclic.machines[0].blocks);

        let expected_err = candidates_in(&cyclic_analyses).expect_err("cyclic blocks must fail");
        let wave_err =
            candidates_for_machine_slab(&cyclic_analyses, cyclic_id, &cyclic_slab, cyclic_span)
                .expect_err("cyclic slab wave must fail");
        assert_error_eq(&expected_err, &wave_err);

        let cyclic_rows = cyclic_analyses
            .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [cyclic_id])
            .unwrap();
        let cyclic_prepared = cyclic_rows.machine(cyclic_id).unwrap();
        let mut cyclic_analysis =
            cyclic_analyses.analysis(DescriptorSlotKind::BorrowedStorage, &cyclic_rows);
        let cyclic_flow = cyclic_analysis.compact_flow_arc(cyclic_id).unwrap();
        let mut cyclic_header_only = cyclic.machines[0].clone();
        cyclic_header_only.blocks = Default::default();
        let mut cyclic_scratch = MachineCandidatesScratch::default();
        let direct_err = machine_candidates_slab(
            &cyclic_analyses,
            &cyclic_header_only,
            &cyclic_slab,
            cyclic_span,
            cyclic_prepared,
            &*cyclic_flow,
            &mut cyclic_analysis,
            &mut cyclic_scratch,
        )
        .expect_err("cyclic direct slab must fail");
        assert_error_eq(&expected_err, &direct_err);
    }

    // 3. Call-graph parity (caller with CallUnit invoking shared callee).
    let mut call_module = cyclic_ancestry_module(false, false);
    let callee_id = MachineId::new(2).unwrap();
    let mut callee = call_module.machines[0].clone();
    callee.id = callee_id;
    call_module.machines.push(callee);
    call_module.machines[0].blocks[5].operations = vec![Operation::unsuspended(
        OperationId::new(4).unwrap(),
        OperationResult::Unit,
        OperationKind::CallUnit {
            callee: callee_id,
            arguments: vec![ValueId::new(1).unwrap(), ValueId::new(2).unwrap()].into(),
            structural_arguments: vec![StructuralArgument {
                place: PlaceId::new(3).unwrap(),
                path: Default::default(),
                access: StructuralAccess::Owned,
            }]
            .into(),
            erased_arguments: Default::default(),
            erased_proof_arguments: Default::default(),
            claim_transfers: Default::default(),
            requirement_obligations: Default::default(),
            crash_continuations: Default::default(),
        },
    )]
    .into();
    let call_analyses = crate::ModuleAnalyses::new(&call_module).unwrap();
    let caller_id = call_module.machines[0].id;
    let (caller_slab, caller_span) = pack_machine_body(&call_module.machines[0].blocks);
    let expected_call_table = candidates_in(&call_analyses).ok().unwrap();
    let expected_call = expected_call_table.get(caller_id).unwrap();
    let actual_call =
        candidates_for_machine_slab(&call_analyses, caller_id, &caller_slab, caller_span)
            .ok()
            .unwrap();
    assert_eq!(*expected_call, actual_call);

    // 4. Negative call-owner validation parity on mismatched slab body.
    let call_rows = call_analyses
        .descriptor_closure(DescriptorSlotKind::BorrowedStorage, [caller_id])
        .unwrap();
    let call_prepared = call_rows.machine(caller_id).unwrap();
    let mut wrong_blocks = call_module.machines[0].blocks.clone();
    wrong_blocks[5].operations[0].id = OperationId::new(999).unwrap();
    let (wrong_slab, wrong_span) = pack_machine_body(&wrong_blocks);
    let expected_owner_err = validate_call_owners_with(
        call_analyses.types(),
        MachineBodyView::Blocks(&wrong_blocks),
        call_prepared,
    )
    .expect_err("mismatched operation id must fail on blocks");
    let actual_owner_err = validate_call_owners_with(
        call_analyses.types(),
        MachineBodyView::Slab {
            slab: &wrong_slab,
            span: wrong_span,
        },
        call_prepared,
    )
    .expect_err("mismatched operation id must fail on slab");
    assert_eq!(expected_owner_err, actual_owner_err);
}

#[test]
fn reference_ends_op_tag_classifiers_match_operation_kind_helpers() {
    let place = PlaceId::new(1).unwrap();
    let value = ValueId::new(1).unwrap();
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let structural_type = StructuralTypeId::new(1).unwrap();
    let argument = StructuralArgument {
        place,
        path: Vec::new().into(),
        access: StructuralAccess::SharedBorrow,
    };
    let kinds = [
        OperationKind::EstablishReference {
            source: argument.clone(),
            storage: None,
        },
        OperationKind::EstablishAccessReference {
            source: argument.clone(),
            resident: None,
        },
        OperationKind::EstablishElementView {
            destination: place,
            source: argument.clone(),
            element: structural_type,
            region: terminal_psi::ElementViewRegion::WholeCollection,
        },
        OperationKind::EstablishMutableElementView {
            destination: place,
            source: argument.clone(),
            element: structural_type,
            region: terminal_psi::ElementViewRegion::WholeCollection,
        },
        OperationKind::UpgradeMutability {
            source: argument.clone(),
        },
        OperationKind::ByteSequenceSubslice {
            source: argument.clone(),
            start: value,
            end: value,
            length: value,
            obligation,
        },
        OperationKind::ElementViewSubslice {
            source: argument.clone(),
            start: value,
            end: value,
            length: value,
            obligation,
        },
        OperationKind::ElementViewFixedArray {
            source: argument.clone(),
            length: value,
            extent: 4,
            obligation,
        },
        OperationKind::StoreStructuralField {
            streaming: false,
            disposition: terminal_psi::StructuralStoreDisposition::ReplaceDiscardable,
            destination: place,
            path: Vec::new(),
            field: None,
            value: argument.clone(),
        },
        OperationKind::StructuralByteViewFieldStore {
            destination: place,
            path: Vec::new(),
            field: None,
            source: place,
            predicate_obligation: None,
        },
        OperationKind::Call {
            callee: MachineId::new(1).unwrap(),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
        OperationKind::CallMachine {
            callee: value,
            contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            crash_continuations: Vec::new().into(),
        },
        OperationKind::BoundaryCall {
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            completion_receipts: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
        },
        OperationKind::EstablishZeroedStructural {},
        OperationKind::BooleanConstant { value: true },
    ];
    let operations: Vec<Operation> = kinds
        .iter()
        .enumerate()
        .map(|(ordinal, kind)| {
            Operation::unsuspended(
                OperationId::new((ordinal + 1) as u64).unwrap(),
                OperationResult::Unit,
                kind.clone(),
            )
        })
        .collect();
    let mut block = Block::plain(
        BlockId::new(1).unwrap(),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    block.operations = operations.clone().into();
    let (slab, span) = pack_machine_body(std::slice::from_ref(&block));
    for (row, operation) in slab.ops(span).iter().zip(&operations) {
        let tag = row.op_tag().expect("packed op tag");
        assert_eq!(
            is_retained_loan_source_op_tag(tag),
            retained_loan_source(&operation.kind).is_some(),
            "retained_loan_source mismatch for {tag:?}"
        );
        assert_eq!(
            is_invocation_op_tag(tag),
            operation.declared_invocation().is_some()
                || operation.kind.callable_invocation().is_some(),
            "invocation mismatch for {tag:?}"
        );
        assert_eq!(
            is_indexed_store_op_tag(tag),
            matches!(
                operation.kind,
                OperationKind::StoreStructuralField { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
            ),
            "indexed store mismatch for {tag:?}"
        );
    }
}
