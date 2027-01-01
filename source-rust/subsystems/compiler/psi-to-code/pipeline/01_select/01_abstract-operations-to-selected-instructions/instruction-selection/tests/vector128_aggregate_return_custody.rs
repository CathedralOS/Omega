// Regression test ensuring a `Vector128` value (`Lanes<u16, 8>`) wrapped in a
// single-field `Integer` record selects into two 8-byte GPR return fragments
// without triggering `SourceCustodyMismatch` in `aggregate_return.rs`.

use abstract_operations::{AbstractFunction, AbstractFunctionResult, AbstractOperation};
use calling_conventions::{
    CallSignature, CallingPolicy, ValueClass, ValueShape, evaluate_call_plan,
};
use optimization_unit::reconstruct_psi_optimization_unit_seed;
use selected_instructions::SelectedInstructionKind;
use semantic_vocabulary::{
    IntegerSign, IntegerType, ScalarType, StructuralFieldId, WorkScheduleIdentity,
};
use target::NativeTarget;
use target_lowering::test_support::*;
use target_operations::{
    TargetControlTerminator, TargetStructuralHomeLayout, TargetStructuralParameter,
    TargetStructuralReturnSource, TargetUnitOperation,
};
use target_operations_to_selected_instructions::test_support as selection;
use terminal_psi::{
    ArrayExtent, BindingRelevance, RecordFieldInitializer, RecordFieldValue, StructuralAccess,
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
    let u16_name = names.intern("u16");
    let arr_name = names.intern("u16x8");
    let lanes_name = names.intern("Lanes");
    let values_field = names.intern("values");
    let wrapper_name = names.intern("WrappedLanes");
    let lanes_field = names.intern("lanes");

    let u16_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap());
    let types = vec![
        decl(
            1,
            u16_name,
            StructuralTypeShape::PrimitiveScalar(u16_scalar),
        ),
        decl(
            2,
            arr_name,
            StructuralTypeShape::FixedArray {
                element: ty(1),
                length: ArrayExtent::Literal(8),
            },
        ),
        decl(
            3,
            lanes_name,
            StructuralTypeShape::Record {
                fields: vec![structural_field(1, values_field, ty(2))],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        decl(
            4,
            wrapper_name,
            StructuralTypeShape::Record {
                fields: vec![structural_field(2, lanes_field, ty(3))],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];

    let mut parameter_declaration = parameter_at(1, ty(3));
    parameter_declaration.access = StructuralAccess::Owned;
    let result_declaration = StructuralResultDeclaration {
        place: place(99),
        structural_type: ty(4),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    };
    let establish_result = structural_result(place(2), ty(4));
    let field_inits = vec![RecordFieldInitializer {
        field: StructuralFieldId::new(2).unwrap(),
        value: RecordFieldValue::Structural(StructuralArgument {
            place: place(1),
            access: StructuralAccess::Owned,
            path: Vec::new().into(),
        }),
    }];
    let establish_op = AbstractOperation::EstablishRecord {
        psi_operation: op(1),
        result: establish_result.clone(),
        instantiated: Default::default(),
        fields: field_inits.clone(),
    };
    let return_op = AbstractOperation::ReturnStructural {
        psi_edge: edge(1),
        source: place(2),
        returned_claims: Vec::new(),
        trivial_affine_locals: Vec::new(),
        cleanup_actions: Vec::new(),
    };
    let function = AbstractFunction {
        machine: machine(),
        attachment: None,
        entry: block_id(1),
        parameters: std::sync::Arc::from([]),
        structural_parameters: std::sync::Arc::from([parameter_declaration.clone()]),
        result: AbstractFunctionResult::Structural(result_declaration),
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
        blocks: vec![entry(1, vec![establish_op, return_op])],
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
    let parameter_shape = ValueShape::vector128(2);
    let return_shape = ValueShape::integer(16, 2);
    let call_plan = evaluate_call_plan(
        policy,
        &CallSignature {
            parameters: vec![parameter_shape],
            result: Some(return_shape),
        },
    )
    .unwrap();
    assert_eq!(call_plan.parameters[0].shape.class, ValueClass::Vector128);
    assert_eq!(
        call_plan.result.as_ref().unwrap().shape.class,
        ValueClass::Integer
    );
    assert_eq!(call_plan.result.as_ref().unwrap().locations.len(), 2);

    let result_home = home(
        op(1),
        &establish_result,
        TargetStructuralHomeLayout::Aggregate(return_shape),
    );
    let mut lowered = target_plan(
        &abstract_plan,
        vec![block(
            1,
            vec![TargetUnitOperation::EstablishRecord {
                psi_operation: op(1),
                result_home: result_home.clone(),
                instantiated: Default::default(),
                fields: field_inits.into(),
            }],
            TargetControlTerminator::ReturnStructural {
                psi_edge: edge(1),
                source: TargetStructuralReturnSource::Home(result_home),
                cleanup_actions: std::sync::Arc::from([]),
            },
        )],
    );
    lowered.target = target;
    lowered.functions[0].graph.call_plan = call_plan.clone();
    lowered.functions[0].graph.parameters = vec![TargetStructuralParameter {
        place: parameter_declaration.place,
        structural_type: ty(3),
        multiplicity: parameter_declaration.multiplicity,
        access: parameter_declaration.access,
        projected_qualifications: Vec::new().into(),
        shape: parameter_shape,
        placement: call_plan.parameters[0].clone(),
    }]
    .into();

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
fn vector128_wrapped_in_integer_aggregate_selects_without_custody_mismatch() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let plan = build_and_select(target);
        let instructions: Vec<_> = plan
            .blocks
            .iter()
            .flat_map(|block| block.instructions.iter())
            .collect();
        assert!(
            instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::PackedStore128 { .. })),
            "{target:?}: expected PackedStore128 into wrapper local home, got {instructions:?}"
        );
        let load64_count = instructions
            .iter()
            .filter(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::Load64 { byte_offset: 0 | 8 }
                )
            })
            .count();
        assert_eq!(
            load64_count, 2,
            "{target:?}: expected two 64-bit loads for Integer(16) aggregate return, blocks={:?}",
            plan.blocks
        );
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
            "{target:?}: expected ReturnAggregate terminator"
        );
    }
}
