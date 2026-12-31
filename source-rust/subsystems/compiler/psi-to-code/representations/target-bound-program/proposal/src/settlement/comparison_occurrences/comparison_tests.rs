// Unit tests for IEEE float and integer comparison occurrence roster validation.

use super::{
    TerminalIeeeFloatComparisonOccurrenceProposal as FloatOccurrence,
    TerminalIntegerComparisonOccurrenceProposal as IntegerOccurrence,
};
use build_providers::plans::ProviderPlan;
use native_intrinsics::CompilerPrimitiveIntegerComparisonOperation as Authored;
use native_intrinsics::{CompilerIntrinsicExecutionIdentity, CompilerNumericType};
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, ScalarType,
    ValueId,
};
use terminal_psi::{
    Block, Operation, OperationKind, OperationResult, TerminalMachine, TerminalMachineResult,
    TerminalModule, Terminator, ValueDeclaration,
};

fn comparison_module(operand_type: ScalarType, kind: OperationKind) -> TerminalModule {
    let machine = MachineId::new(1).unwrap();
    let block = BlockId::new(1).unwrap();
    TerminalModule {
        machines: vec![TerminalMachine {
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: machine,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            call_formations: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block,
            blocks: vec![Block {
                assembly_exit: None,
                id: block,
                parameters: Default::default(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: vec![Operation {
                    static_reach_binding: None,
                    required_contract: None,
                    suspension_crossing: None,
                    id: OperationId::new(1).unwrap(),
                    result: OperationResult::Scalar(value(
                        3,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    )),
                    kind,
                }]
                .into(),
                terminator: Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            }]
            .into(),
            contract: terminal_psi::MachineContract {
                selected_application: Default::default(),
                declaration: None,
                parameters: vec![value(1, operand_type), value(2, operand_type)],
                parameter_order: vec![terminal_psi::BoundaryParameterKind::Scalar; 2],
                structural_parameters: Vec::new(),
                result: TerminalMachineResult::Unit,
                entry_claims: Vec::new(),
                declared_service_reach: None,
                closed_reach_application: Default::default(),
                published_synchronous_entries: Vec::new(),
                published_service_ceiling: Vec::new(),
                content_entry_claims: Vec::new(),
                ..terminal_psi::MachineContract::empty(ContractId::new(1).unwrap())
            },
        }],
        ..TerminalModule::for_entry(machine)
    }
}

fn value(identity: u64, scalar_type: ScalarType) -> ValueDeclaration {
    ValueDeclaration {
        id: ValueId::new(identity).unwrap(),
        scalar_type,
        qualifications: Default::default(),
        secrecy: Default::default(),
    }
}

#[test]
fn comparison_scopes_reject_bad_ids_without_requiring_module_order() {
    let integer_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let mut module = comparison_module(
        ScalarType::Integer(integer_type),
        OperationKind::IntegerEqual {
            left: ValueId::new(1).unwrap(),
            right: ValueId::new(2).unwrap(),
        },
    );
    module.machines[0].blocks[0].operations.clear();
    let first = MachineId::new(1).unwrap();
    let second = MachineId::new(2).unwrap();
    let unknown = MachineId::new(3).unwrap();
    let mut other = module.machines[0].clone();
    other.id = second;
    module.machines.insert(0, other);
    let invalid = Err("comparison scope has repeated, unordered or unknown machines");
    for (scope, expected) in [
        (vec![], Ok(())),
        (vec![first, second], Ok(())),
        (vec![first, first], invalid),
        (vec![second, first], invalid),
        (vec![first, unknown], invalid),
    ] {
        assert_eq!(
            FloatOccurrence::validate_roster(&module, &[], &[], &scope),
            expected
        );
        assert_eq!(
            IntegerOccurrence::validate_roster(&module, &[], &[], &scope),
            expected
        );
    }
    // Repeated declarations cannot count twice toward a missing ID.
    module.machines[0].id = first;
    let scope = [first, second];
    assert_eq!(
        FloatOccurrence::validate_roster(&module, &[], &[], &scope),
        invalid
    );
    assert_eq!(
        IntegerOccurrence::validate_roster(&module, &[], &[], &scope),
        invalid
    );
}

#[test]
fn ieee_occurrences_rejoin_the_exact_selected_plan() {
    let plans = [ProviderPlan::default()];
    let format = semantic_vocabulary::IeeeFloatFormat::Binary32;
    let comparison = semantic_vocabulary::IeeeFloatComparisonOperation::Equal;
    let module = comparison_module(
        ScalarType::IeeeFloat(format),
        OperationKind::IeeeFloatCompare {
            comparison,
            left: ValueId::new(1).unwrap(),
            right: ValueId::new(2).unwrap(),
        },
    );
    let machine = module.machines[0].id;
    let occurrence = FloatOccurrence {
        terminal_machine: machine,
        terminal_operation: OperationId::new(1).unwrap(),
        provider_plan_index: 0,
        provider_plan_commitment: plans[0].identity_digest(),
        comparison,
        format,
    };
    assert_eq!(
        FloatOccurrence::validate_roster(&module, &plans, &[occurrence], &[machine]),
        Ok(())
    );
    let changed = FloatOccurrence {
        provider_plan_commitment:
            semantic_vocabulary::provider_identity::ProviderPlanDigest::from_digest([0; 32]),
        ..occurrence
    };
    assert_eq!(
        FloatOccurrence::validate_roster(&module, &plans, &[changed], &[machine]),
        Err("Terminal IEEE comparison changed its selected plan")
    );
}

#[test]
fn integer_rows_preserve_builtin_omission_and_exact_selected_negation() {
    let plans = [ProviderPlan::default()];
    let integer_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let mut module = comparison_module(
        ScalarType::Integer(integer_type),
        OperationKind::IntegerEqual {
            left: ValueId::new(1).unwrap(),
            right: ValueId::new(2).unwrap(),
        },
    );
    let occurrence = IntegerOccurrence {
        terminal_machine: match module.entry {
            Some(terminal_psi::TargetMachineCallable::Machine(machine)) => machine,
            _ => unreachable!("comparison fixture enters a machine"),
        },
        terminal_operation: OperationId::new(1).unwrap(),
        provider_plan_index: 0,
        provider_plan_commitment: plans[0].identity_digest(),
        comparison: Authored::NotEqual,
        integer_type: CompilerNumericType::Integer(
            numerics::integer_carrier::FixedInteger::signed(64),
        ),
    };
    let execution_machines = [module.machines[0].id];
    assert_eq!(
        IntegerOccurrence::validate_roster(&module, &plans, &[], &execution_machines),
        Ok(())
    );
    assert_eq!(
        IntegerOccurrence::validate_roster(&module, &plans, &[occurrence], &execution_machines),
        Err("Terminal integer comparison changed its authored negation")
    );
    module.machines[0].blocks[0].operations.push(Operation {
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        id: OperationId::new(2).unwrap(),
        result: OperationResult::Scalar(value(
            4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )),
        kind: OperationKind::BooleanNot {
            operand: ValueId::new(3).unwrap(),
        },
    });
    assert_eq!(
        IntegerOccurrence::validate_roster(&module, &plans, &[occurrence], &execution_machines),
        Ok(())
    );
    assert_eq!(
        IntegerOccurrence::validate_roster(
            &module,
            &plans,
            &[occurrence, occurrence],
            &execution_machines
        ),
        Err("Terminal proposal repeats an integer comparison occurrence")
    );
    let mut duplicate_declaration = module.clone();
    duplicate_declaration.machines[0].blocks[0]
        .parameters
        .push(value(1, ScalarType::Integer(integer_type)));
    assert_eq!(
        IntegerOccurrence::validate_roster(
            &duplicate_declaration,
            &plans,
            &[occurrence],
            &execution_machines
        ),
        Err("Terminal integer comparison changed operand type or identity")
    );
    let wrong_type = IntegerOccurrence {
        integer_type: CompilerNumericType::Integer(
            numerics::integer_carrier::FixedInteger::unsigned(64),
        ),
        ..occurrence
    };
    assert_eq!(
        IntegerOccurrence::validate_roster(&module, &plans, &[wrong_type], &execution_machines),
        Err("Terminal integer comparison changed operand type or identity")
    );
}

#[test]
fn integer_execution_identity_preserves_selected_meaning() {
    for comparison in Authored::ALL {
        let occurrence = IntegerOccurrence {
            terminal_machine: MachineId::new(1).unwrap(),
            terminal_operation: OperationId::new(1).unwrap(),
            provider_plan_index: 0,
            provider_plan_commitment: ProviderPlan::default().identity_digest(),
            comparison,
            integer_type: CompilerNumericType::Integer(
                numerics::integer_carrier::FixedInteger::signed(64),
            ),
        };
        assert_eq!(
            occurrence.execution_identity(),
            Some(
                CompilerIntrinsicExecutionIdentity::PrimitiveIntegerComparison {
                    operation: comparison,
                    integer_type: CompilerNumericType::Integer(
                        numerics::integer_carrier::FixedInteger::signed(64)
                    ),
                }
            )
        );
        for integer_type in [CompilerNumericType::F32, CompilerNumericType::F64] {
            assert_eq!(
                IntegerOccurrence {
                    integer_type,
                    ..occurrence
                }
                .execution_identity(),
                None
            );
        }
    }
}

#[test]
fn settlement_preserves_builtin_omission_and_first_missing_plan() {
    let identity = terminal_psi::TerminalPsiIdentity {
        vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([7; 32]),
    };
    let demands =
        terminal_psi::TerminalBoundaryApplicationDemands::new(identity, Vec::new()).unwrap();
    let rows =
        boundary_applications::TerminalBoundaryApplicationRealizations::new(&demands, Vec::new())
            .unwrap();
    let coverage =
        boundary_applications::TerminalBoundaryApplicationCoverage::new(demands, rows).unwrap();
    let left = ValueId::new(1).unwrap();
    let right = ValueId::new(2).unwrap();
    let mut module = comparison_module(
        ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap()),
        OperationKind::IntegerEqual { left, right },
    );
    let scope = (1..=80)
        .map(|id| MachineId::new(id).unwrap())
        .collect::<Vec<_>>();
    module.machines = scope
        .iter()
        .map(|&id| {
            let mut body = module.machines[0].clone();
            body.id = id;
            body.blocks[0].operations[0].id = OperationId::new(id.get()).unwrap();
            body
        })
        .collect();
    let run = |workers, module: &TerminalModule| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                super::super::comparison_settlement::settle_comparison_occurrences(
                    module,
                    &Default::default(),
                    &coverage,
                    &scope,
                )
                .map(|result| (result.ieee_float, result.integer))
                .map_err(|errors| format!("{errors:?}"))
            })
    };
    assert_eq!(run(1, &module), Ok((vec![], vec![])));
    assert_eq!(run(1, &module), run(16, &module));
    for index in [7, 55] {
        module.machines[index].blocks[0].operations[0].kind = OperationKind::IeeeFloatCompare {
            comparison: semantic_vocabulary::IeeeFloatComparisonOperation::Equal,
            left,
            right,
        };
    }
    let first = run(1, &module).unwrap_err();
    assert!(first.contains("Terminal comparison 8:"));
    assert_eq!(first, run(16, &module).unwrap_err());
    let mut slab_module = module.clone();
    slab_module.pack_wave_bodies_and_clear_blocks();
    assert!(slab_module.machines.iter().all(|row| row.blocks.is_empty()));
    assert_eq!(first, run(1, &slab_module).unwrap_err());
    assert_eq!(first, run(16, &slab_module).unwrap_err());
}
