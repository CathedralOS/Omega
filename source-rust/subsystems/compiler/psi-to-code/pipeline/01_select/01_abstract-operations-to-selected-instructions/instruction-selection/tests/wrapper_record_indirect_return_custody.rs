// Regression test ensuring a 16-byte fragment-backed record wrapped in a
// single-field record selects cleanly on both indirect-return (`windows_x64`)
// and direct 2-register aggregate-return targets.

use abstract_operations::{AbstractFunction, AbstractFunctionResult, AbstractOperation};
use calling_conventions::{
    CallSignature, CallingPolicy, ValueLocation, ValueShape, evaluate_call_plan,
};
use optimization_unit::reconstruct_psi_optimization_unit_seed;
use selected_instructions::SelectedInstructionKind;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, ScalarType, StructuralFieldId, WorkScheduleIdentity,
};
use target::NativeTarget;
use target_lowering::test_support::*;
use target_operations::{
    TargetControlTerminator, TargetStructuralHomeLayout, TargetStructuralReturnSource,
    TargetUnitOperation,
};
use target_operations_to_selected_instructions::test_support as selection;
use terminal_psi::{
    BindingRelevance, RecordFieldInitializer, RecordFieldValue, StructuralAccess,
    StructuralArgument, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
    StructuralRecordStorage, StructuralResultDeclaration, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityTableBuilder, TerminalModule,
};

fn decl(
    id: u64,
    identity: terminal_psi::TerminalIdentityIndex,
    shape: StructuralTypeShape,
) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id: ty(id),
        identity,
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: Vec::new(),
    }
}

fn scalar_field(
    id: u64,
    identity: terminal_psi::TerminalIdentityIndex,
    scalar: ScalarType,
) -> StructuralFieldDeclaration {
    StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(id).unwrap(),
        identity,
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Scalar(scalar),
        storage: None,
    }
}

fn structural_field(
    id: u64,
    identity: terminal_psi::TerminalIdentityIndex,
    field_type: semantic_vocabulary::StructuralTypeId,
) -> StructuralFieldDeclaration {
    StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(id).unwrap(),
        identity,
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(field_type),
        storage: None,
    }
}

fn build_and_select(target: NativeTarget) -> selected_instructions::SelectedFunction {
    let mut names = TerminalIdentityTableBuilder::default();
    let inner_name = names.intern("InnerPair");
    let first_field = names.intern("first");
    let second_field = names.intern("second");
    let wrapper_name = names.intern("WrappedPair");
    let inner_field = names.intern("inner");

    let u64_int = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_scalar = ScalarType::Integer(u64_int);
    let types = vec![
        decl(
            1,
            inner_name,
            StructuralTypeShape::Record {
                fields: vec![
                    scalar_field(1, first_field, u64_scalar),
                    scalar_field(2, second_field, u64_scalar),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        decl(
            2,
            wrapper_name,
            StructuralTypeShape::Record {
                fields: vec![structural_field(3, inner_field, ty(1))],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];

    let v1 = val(1);
    let v2 = val(2);
    let c1 = IntegerValue::Unsigned(11);
    let c2 = IntegerValue::Unsigned(22);
    let result_declaration = StructuralResultDeclaration {
        place: place(99),
        structural_type: ty(2),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    };

    let inner_result = structural_result(place(2), ty(1));
    let inner_inits = vec![
        RecordFieldInitializer {
            field: StructuralFieldId::new(1).unwrap(),
            value: RecordFieldValue::Scalar {
                value: v1,
                range_obligation: None,
            },
        },
        RecordFieldInitializer {
            field: StructuralFieldId::new(2).unwrap(),
            value: RecordFieldValue::Scalar {
                value: v2,
                range_obligation: None,
            },
        },
    ];
    let wrapper_result = structural_result(place(3), ty(2));
    let wrapper_inits = vec![RecordFieldInitializer {
        field: StructuralFieldId::new(3).unwrap(),
        value: RecordFieldValue::Structural(StructuralArgument {
            place: place(2),
            access: StructuralAccess::Owned,
            path: Vec::new().into(),
        }),
    }];

    let const_1 = AbstractOperation::IntegerConstant {
        observed: None,
        psi_operation: op(1),
        result: v1,
        scalar_type: u64_scalar,
        value: c1,
    };
    let const_2 = AbstractOperation::IntegerConstant {
        observed: None,
        psi_operation: op(2),
        result: v2,
        scalar_type: u64_scalar,
        value: c2,
    };
    let establish_inner = AbstractOperation::EstablishRecord {
        psi_operation: op(3),
        result: inner_result.clone(),
        instantiated: Default::default(),
        fields: inner_inits.clone(),
    };
    let establish_wrapper = AbstractOperation::EstablishRecord {
        psi_operation: op(4),
        result: wrapper_result.clone(),
        instantiated: Default::default(),
        fields: wrapper_inits.clone(),
    };
    let return_op = AbstractOperation::ReturnStructural {
        psi_edge: edge(1),
        source: place(3),
        returned_claims: Vec::new(),
        trivial_affine_locals: Vec::new(),
        cleanup_actions: Vec::new(),
    };
    let function = AbstractFunction {
        machine: machine(),
        attachment: None,
        entry: block_id(1),
        parameters: std::sync::Arc::from([]),
        structural_parameters: std::sync::Arc::from([]),
        result: AbstractFunctionResult::Structural(result_declaration),
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![entry(
            1,
            vec![
                const_1,
                const_2,
                establish_inner,
                establish_wrapper,
                return_op,
            ],
        )],
        place_facts: Default::default(),
        inlined_origins: Default::default(),
        secret_values: Default::default(),
    };
    let abstract_plan = plan(names, types, function);
    let unit = reconstruct_psi_optimization_unit_seed(
        &abstract_plan,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();

    let policy = CallingPolicy::native_for_target(target);
    let record_shape = ValueShape::integer(16, 8);
    let call_plan = evaluate_call_plan(
        policy,
        &CallSignature {
            parameters: Vec::new(),
            result: Some(record_shape),
        },
    )
    .unwrap();
    if target == NativeTarget::windows_x64() {
        assert!(matches!(
            call_plan.result.as_ref().unwrap().locations.as_slice(),
            [ValueLocation::Indirect { .. }]
        ));
    }

    let inner_home = home(
        op(3),
        &inner_result,
        TargetStructuralHomeLayout::Aggregate(record_shape),
    );
    let wrapper_home = home(
        op(4),
        &wrapper_result,
        TargetStructuralHomeLayout::Aggregate(record_shape),
    );
    let mut lowered = target_plan(
        &abstract_plan,
        vec![block(
            1,
            vec![
                TargetUnitOperation::IntegerConstant {
                    psi_operation: op(1),
                    result: v1,
                    scalar_type: u64_int,
                    value: c1,
                },
                TargetUnitOperation::IntegerConstant {
                    psi_operation: op(2),
                    result: v2,
                    scalar_type: u64_int,
                    value: c2,
                },
                TargetUnitOperation::EstablishRecord {
                    psi_operation: op(3),
                    result_home: inner_home,
                    instantiated: Default::default(),
                    fields: inner_inits.into(),
                },
                TargetUnitOperation::EstablishRecord {
                    psi_operation: op(4),
                    result_home: wrapper_home.clone(),
                    instantiated: Default::default(),
                    fields: wrapper_inits.into(),
                },
            ],
            TargetControlTerminator::ReturnStructural {
                psi_edge: edge(1),
                source: TargetStructuralReturnSource::Home(wrapper_home),
                cleanup_actions: std::sync::Arc::from([]),
            },
        )],
    );
    lowered.target = target;
    lowered.functions[0].graph.call_plan = call_plan;

    let module = TerminalModule::for_entry(abstract_plan.entry);
    let interrupts = provider_cohorts::AdmittedInstalledInterruptCohort::empty(abstract_plan.psi);
    let callable_bindings = NativeCallableBindings::default();
    let prepared = prepare_fixture_execution_plan(
        &lowered,
        &unit,
        BoundaryOriginFacts {
            installation: None,
            target_context: None,
            module: &module,
        },
        &callable_bindings,
        &interrupts,
        fixture_types(),
    )
    .unwrap_or_else(|error| panic!("{target:?}: prepare failed: {error:?}"));
    let mut session = selection::PreparedSelectionSession::prepare::<selection::SingleRange>(
        selection::FixtureInput(
            prepared,
            selection::BoundInstallations::empty(interrupts.psi()),
        ),
    )
    .unwrap_or_else(|error| panic!("{target:?}: selection failed: {error:?}"));
    let mut sources = session.take_wave_sources();
    let mut scratch = session.new_worker_scratch().unwrap();
    let mut selected = selected_instructions::SelSlab::default();
    assert_eq!(session.function_count(), 1);
    session
        .select_wave_function(0, sources.take(0), &mut scratch, &mut selected)
        .unwrap()
        .function
}

#[test]
fn wrapper_record_over_fragment_record_selects_on_indirect_and_direct_return_targets() {
    let win64 = build_and_select(NativeTarget::windows_x64());
    let win64_stores = win64
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter())
        .filter(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::Store {
                    byte_offset: 0 | 8,
                    byte_size: 8,
                }
            )
        })
        .count();
    assert_eq!(
        win64_stores, 2,
        "windows_x64 should materialize the two 8-byte fragments directly into the indirect return buffer, got {:?}",
        win64.blocks
    );
    assert!(
        win64.blocks.iter().any(|block| matches!(
            block.terminator,
            selected_instructions::SelectedTerminator::Return {
                instruction: selected_instructions::SelectedInstruction {
                    kind: SelectedInstructionKind::ReturnScalar,
                    ..
                },
                ..
            }
        )),
        "windows_x64 should return the indirect return pointer via ReturnScalar"
    );

    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let plan = build_and_select(target);
        assert!(
            plan.blocks.iter().any(|block| matches!(
                block.terminator,
                selected_instructions::SelectedTerminator::Return {
                    instruction: selected_instructions::SelectedInstruction {
                        kind: SelectedInstructionKind::ReturnAggregate { fragment_count: 2 },
                        ..
                    },
                    ..
                }
            )),
            "{target:?}: expected direct 2-register ReturnAggregate terminator"
        );
    }
}
