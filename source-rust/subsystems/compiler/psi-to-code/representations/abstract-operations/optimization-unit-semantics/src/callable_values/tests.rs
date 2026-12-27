// Tests the production optimized callable-value projection from entry roots without eligible-code rosters.

use super::*;
use abstract_operations::{
    AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractOperation,
    AbstractOperationPlan, AbstractParameter, AbstractResult, AbstractStructuralCallResult,
};
use semantic_vocabulary::{
    BlockId, CallableContractId, ContractId, EdgeId, MachineDescriptorId, MachineId, OperationId,
    ScalarType, ValueId, WorkScheduleIdentity,
};
use terminal_psi::{
    BoundaryMachineResult, MachineContract, SemanticFingerprint, TerminalCallableCatalog,
    TerminalCallableContract, TerminalCallableEnvelope, TerminalCallableTermination,
    TerminalIdentityIndex, TerminalMachineDescriptor, TerminalMachineDescriptorOrigin,
    TerminalMachineResult, TerminalPsiIdentity, VocabularyMarker,
};
use terminal_semantics::callable_values::{ReachedCallableTarget, reachable_callable_invocations};

fn machine(id: u64) -> MachineId {
    MachineId::new(id).unwrap()
}
fn operation(id: u64) -> OperationId {
    OperationId::new(id).unwrap()
}
fn value(id: u64) -> ValueId {
    ValueId::new(id).unwrap()
}
fn contract() -> CallableContractId {
    CallableContractId::new(1).unwrap()
}
fn descriptor(id: u64) -> MachineDescriptorId {
    MachineDescriptorId::new(id).unwrap()
}
fn function(
    id: u64,
    parameters: Vec<AbstractParameter>,
    mut operations: Vec<AbstractOperation>,
) -> AbstractFunction {
    let entry = BlockId::new(1).unwrap();
    operations.push(AbstractOperation::ReturnUnit {
        psi_edge: EdgeId::new(1).unwrap(),
        cleanup_actions: Vec::new(),
    });
    AbstractFunction {
        machine: machine(id),
        attachment: None,
        entry,
        parameters: parameters.into(),
        structural_parameters: std::sync::Arc::from([]),
        result: AbstractFunctionResult::Unit,
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![AbstractBlock {
            block: entry,
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations,
        }],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
    }
}
fn call(id: u64, callee: AbstractCallTarget, arguments: Vec<ValueId>) -> AbstractOperation {
    AbstractOperation::CallStructural {
        psi_operation: operation(id),
        suspension_crossing: None,
        callee,
        arguments,
        structural_arguments: Vec::new(),
        opening: None,
        claim_transfers: Vec::new(),
        result: AbstractStructuralCallResult::Unit,
        requirement_obligations: Vec::new(),
        crash_continuations: Vec::new(),
    }
}
fn catalog() -> TerminalCallableCatalog {
    TerminalCallableCatalog {
        contracts: vec![TerminalCallableContract {
            id: contract(),
            identity: TerminalIdentityIndex(1),
            requirement: None,
            scalar_parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            proof_result: TerminalMachineResult::Unit,
            entry_claim_paths: Vec::new(),
            result_claim_paths: Vec::new(),
            result_reference_regions: Vec::new(),
            proof: MachineContract::empty(ContractId::new(1).unwrap()),
            evidence_contract: Vec::new(),
            envelope: TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::NotGuaranteed,
            },
        }],
        descriptors: [(1, 3), (2, 4), (3, 5)]
            .into_iter()
            .map(|(id, target)| TerminalMachineDescriptor {
                id: descriptor(id),
                contract: contract(),
                machine: machine(target),
                origin: TerminalMachineDescriptorOrigin {
                    application: TerminalIdentityIndex(id as u32 + 1),
                    conformance: None,
                    requirement: None,
                },
                refinement_obligations: Vec::new(),
                refinement_evidence: Vec::new(),
            })
            .collect(),
        machine_envelopes: Vec::new(),
        boundary_envelopes: Vec::new(),
        declaration_envelopes: Vec::new(),
    }
}

#[test]
fn optimized_entry_calls_resolve_formal_actuals_without_eligible_code_rosters() {
    let mut operations = Vec::new();
    for id in 1..=3 {
        operations.push(AbstractOperation::SelectMachine {
            psi_operation: operation(id),
            result: AbstractResult {
                value: value(id),
                scalar_type: ScalarType::Callable(contract()),
            },
            descriptor: descriptor(id),
        });
    }
    operations.push(call(
        4,
        AbstractCallTarget::Machine(machine(2)),
        vec![value(1)],
    ));
    operations.push(call(
        5,
        AbstractCallTarget::Machine(machine(2)),
        vec![value(2)],
    ));
    let plan = AbstractOperationPlan {
        psi: TerminalPsiIdentity {
            vocabulary_marker: VocabularyMarker::CURRENT,
            program_fingerprint: SemanticFingerprint::from_bytes([31; 32]),
        },
        entry: machine(1),
        structural_types: Default::default(),
        boundary_machines: Vec::new(),
        provider_candidates: Vec::new(),
        callables: catalog(),
        identities: Default::default(),
        proved_value_ranges: Default::default(),
        functions: vec![
            function(1, Vec::new(), operations),
            function(
                2,
                vec![AbstractParameter {
                    value: value(1),
                    scalar_type: ScalarType::Callable(contract()),
                }],
                vec![call(
                    1,
                    AbstractCallTarget::Callable {
                        callee: value(1),
                        contract: contract(),
                    },
                    Vec::new(),
                )],
            ),
            function(3, Vec::new(), Vec::new()),
            function(4, Vec::new(), Vec::new()),
            function(5, Vec::new(), Vec::new()),
        ],
    };
    let unit = optimization_unit::reconstruct_psi_optimization_unit_seed(
        &plan,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();
    let projected = optimized_callable_values(&unit).unwrap();
    let reached = reachable_callable_invocations(&projected, [unit.entry]).unwrap();
    let invocation = reached
        .operation(machine(2), operation(1))
        .unwrap()
        .unwrap();
    let ReachedCallableTarget::Callable(target) = &invocation.target else {
        panic!("optimized invocation lost its evaluated callable operand");
    };
    assert_eq!(target.descriptors, vec![descriptor(1), descriptor(2)]);
    assert!(invocation.targets_are_resolved());
    assert_eq!(invocation.selected_machines, vec![machine(3), machine(4)]);
    assert_eq!(
        reached.reached_machines,
        vec![machine(1), machine(2), machine(3), machine(4)]
    );
    assert!(
        reached
            .operation(machine(1), operation(3))
            .unwrap()
            .is_none()
    );
    assert!(!reached.reached_machines.contains(&machine(5)));
}

fn boolean(id: u64) -> AbstractOperation {
    O::BooleanConstant {
        psi_operation: operation(id),
        result: value(id),
        result_type: ScalarType::Boolean,
        value: true,
    }
}

fn seed(function: AbstractFunction) -> PsiOptimizationFunction {
    optimization_unit::reconstruct_psi_optimization_function_seed(&function).unwrap()
}

#[test]
fn static_calls_preserve_actuals_positions_and_dead_blocks_across_flow_reuse() {
    let mut operations = (1..=64).map(boolean).collect::<Vec<_>>();
    operations.push(call(
        65,
        AbstractCallTarget::Machine(machine(2)),
        vec![value(37)],
    ));
    operations.push(boolean(66));
    operations.push(call(
        67,
        AbstractCallTarget::Machine(machine(2)),
        vec![value(37)],
    ));
    let mut caller = function(1, Vec::new(), operations);
    caller.blocks[0].operations.pop();
    caller.blocks[0].operations.push(O::Jump {
        psi_edge: EdgeId::new(1).unwrap(),
        target: BlockId::new(3).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        cleanup_actions: Vec::new(),
    });
    for block in [2, 3] {
        caller.blocks.push(AbstractBlock {
            block: BlockId::new(block).unwrap(),
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: vec![
                call(
                    70 + block,
                    AbstractCallTarget::Machine(machine(block)),
                    if block == 2 {
                        vec![value(37)]
                    } else {
                        Vec::new()
                    },
                ),
                O::ReturnUnit {
                    psi_edge: EdgeId::new(block).unwrap(),
                    cleanup_actions: Vec::new(),
                },
            ],
        });
    }
    let functions = [
        seed(function(3, Vec::new(), Vec::new())),
        seed(caller),
        seed(function(
            2,
            vec![AbstractParameter {
                value: value(1),
                scalar_type: ScalarType::Boolean,
            }],
            Vec::new(),
        )),
    ];
    let catalog = catalog();
    let compact = project(&catalog, &[], &[], &functions, None, &[]).unwrap();
    let reached = reachable_callable_invocations(&compact, [machine(1)]).unwrap();
    assert_eq!(
        reached.reached_machines,
        vec![machine(1), machine(2), machine(3)]
    );
    assert_eq!(reached.invocations.len(), 3);
    assert!(
        compact
            .checked_operation(&reached, machine(1), operation(72))
            .unwrap()
            .is_none()
    );
    assert_eq!(
        reached
            .operation(machine(1), operation(67))
            .unwrap()
            .unwrap()
            .invocation
            .position
            .1,
        66
    );
    assert_eq!(compact.body(machine(1)).unwrap().values.len(), 1);
    assert!(compact.body(machine(2)).unwrap().values.is_empty());
    assert!(compact.graph[0].flow.len() < 10);
    assert!(compact.graph[1].flow.is_empty());

    for invalidated in [&[][..], &[machine(1)][..]] {
        let full = crate::descriptor_results::optimized_reference_catalog_graph_tracked::<
            optimization_unit::function_ranges::SingleRange,
        >(
            &functions,
            [],
            &[],
            &catalog,
            |_, node| Some(std::borrow::Cow::Borrowed(&node.operation)),
            |_, _| false,
            None,
        )
        .unwrap();
        let reused = project(&catalog, &[], &[], &functions, Some(full), invalidated).unwrap();
        assert_eq!(
            reachable_callable_invocations(&reused, [machine(1)]).unwrap(),
            reached
        );
    }
}

#[test]
fn unrelated_scalar_definitions_still_require_unique_ssa_identities() {
    let mut caller = seed(function(1, Vec::new(), vec![boolean(1), boolean(2)]));
    caller.blocks[0].nodes[1].definitions = caller.blocks[0].nodes[0].definitions.clone();
    assert_eq!(
        project(
            &TerminalCallableCatalog::default(),
            &[],
            &[],
            &[caller],
            None,
            &[]
        )
        .err(),
        Some("callable provenance has a missing or ambiguous SSA definition"),
    );
}

#[test]
fn static_invocations_refuse_missing_and_mistyped_scalar_actuals() {
    let catalog = catalog();
    for actual in [value(1), value(2)] {
        let functions = [
            seed(function(
                1,
                Vec::new(),
                vec![
                    boolean(1),
                    call(2, AbstractCallTarget::Machine(machine(2)), vec![actual]),
                ],
            )),
            seed(function(
                2,
                vec![AbstractParameter {
                    value: value(1),
                    scalar_type: ScalarType::Callable(contract()),
                }],
                Vec::new(),
            )),
        ];
        let program = project(&catalog, &[], &[], &functions, None, &[]).unwrap();
        let expected = if actual == value(1) {
            "callable invocation scalar actual has the wrong selected formal type"
        } else {
            "callable invocation no longer matches its exact source occurrence"
        };
        assert_eq!(
            reachable_callable_invocations(&program, [machine(1)]).err(),
            Some(expected)
        );
    }
}

#[test]
fn control_only_projection_preserves_constant_branch_feasibility() {
    let successor = |number| abstract_operations::AbstractSuccessor {
        psi_edge: EdgeId::new(number).unwrap(),
        target: BlockId::new(number).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        cleanup_actions: Vec::new(),
    };
    let mut caller = function(1, Vec::new(), vec![boolean(1), boolean(2)]);
    *caller.blocks[0].operations.last_mut().unwrap() = O::Conditional {
        condition: value(2),
        when_true: successor(2),
        when_false: successor(3),
    };
    for block in [2, 3] {
        caller.blocks.push(AbstractBlock {
            block: BlockId::new(block).unwrap(),
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: vec![
                call(
                    block,
                    AbstractCallTarget::Machine(machine(block)),
                    Vec::new(),
                ),
                O::ReturnUnit {
                    psi_edge: EdgeId::new(block + 2).unwrap(),
                    cleanup_actions: Vec::new(),
                },
            ],
        });
    }
    let functions = [
        seed(caller),
        seed(function(2, Vec::new(), Vec::new())),
        seed(function(3, Vec::new(), Vec::new())),
    ];
    let summary = |catalog: &TerminalCallableCatalog| {
        let program = project(catalog, &[], &[], &functions, None, &[]).unwrap();
        reachable_callable_invocations(&program, [machine(1)]).unwrap()
    };
    let compact = summary(&TerminalCallableCatalog::default());
    assert_eq!(compact, summary(&catalog()));
    assert_eq!(compact.reached_machines, vec![machine(1), machine(2)]);
}
