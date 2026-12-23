// Retained-row projection and custody-audit tests for direct byte access, view inputs, reference selectors, and qualified numeric executions.

use super::*;

#[test]
fn retained_direct_byte_access_projects_and_audits_exact_operands() {
    use crate::preparation::legalization::source::scalar_graph::instruction::storage_instructions::project_byte_access;
    use legalized_operations::LegalizedScalarInstructionKind as Kind;
    use semantic_vocabulary::ObligationId;
    use target_operations::TargetIntegerExpression as Expression;
    use target_operations::{TargetScalarExpression, TargetUnitScalarHomeRequirement};

    let mut names = TerminalIdentityTableBuilder::default();
    let mut bytes = reference_type(1, names.intern("Bytes"), ty(1));
    bytes.shape =
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::MutableBorrow),
        });
    let mut receiver = parameter(ty(1));
    receiver.access = StructuralAccess::MutableBorrow;
    let place = receiver.place;
    let bound = ObligationId::new(1).unwrap();
    let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let result = AbstractResult {
        value: val(3),
        scalar_type: ScalarType::Integer(byte),
    };
    let read_source = terminal_psi::StructuralArgument {
        place,
        path: Vec::new(),
        access: StructuralAccess::SharedBorrow,
    };
    let write_destination = terminal_psi::StructuralArgument {
        place,
        path: Vec::new(),
        access: StructuralAccess::MutableBorrow,
    };
    let read = AbstractOperation::ByteSequenceRead {
        psi_operation: op(3),
        result,
        source: read_source.clone(),
        index: val(1),
        length: val(2),
        obligation: bound,
    };
    let write = AbstractOperation::ByteSequenceWrite {
        psi_operation: op(4),
        destination: write_destination.clone(),
        index: val(1),
        value: result.value,
        length: val(2),
        obligation: bound,
    };
    let function = function_with_body(
        vec![receiver],
        vec![entry(
            1,
            vec![
                AbstractOperation::IntegerConstant {
                    observed: None,
                    psi_operation: op(1),
                    result: val(1),
                    scalar_type: ScalarType::Integer(u64_type()),
                    value: IntegerValue::Unsigned(1),
                },
                AbstractOperation::ByteSequenceLength {
                    psi_operation: op(2),
                    result: AbstractResult {
                        value: val(2),
                        scalar_type: ScalarType::Integer(u64_type()),
                    },
                    source: write_destination.clone(),
                },
                read.clone(),
                write.clone(),
                AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let plan = plan(names, vec![bytes], function);
    let _target = target_plan(&plan, vec![block(1, Vec::new(), return_unit(1))]);
    let home = TargetUnitScalarHomeRequirement {
        defining_operation: op(3),
        source_value: result.value,
        scalar_type: result.scalar_type,
        shape: calling_conventions::ValueShape::integer(1, 1),
    };
    let read_row = |index, length| TargetUnitOperation::ScalarDefinition {
        result_home: home,
        expression: TargetScalarExpression::Integer {
            scalar_type: byte,
            expression: Expression::ByteSequenceRead {
                psi_operation: op(3),
                source_value: result.value,
                source: read_source.clone(),
                indices: Vec::new(),
                index: Box::new(index),
                length,
                obligation: bound,
            },
        },
    };
    let store_index = TargetUnitScalarArgumentSource::IntegerImmediate {
        defining_operation: op(1),
        source_value: val(1),
        scalar_type: u64_type(),
        value: IntegerValue::Unsigned(1),
    };
    let write_row = |value| TargetUnitOperation::ByteSequenceWrite {
        psi_operation: op(4),
        destination: write_destination.clone(),
        indices: Vec::new(),
        index: store_index,
        value,
        length: val(2),
        obligation: bound,
    };
    let read_index = Expression::Immediate {
        source_value: val(1),
        value: IntegerValue::Unsigned(1),
    };
    let retained_read = read_row(read_index.clone(), val(2));
    let retained_write = write_row(TargetUnitScalarArgumentSource::Home(home));

    let facts = [op(3), op(4)].map(|operation| {
        optimization_unit::AcceptedObligationFact::new(
            plan.psi,
            [7; 32],
            machine(),
            optimization_unit::PsiProvenance::Operation(operation),
            bound,
            vec![2],
        )
    });
    assert_eq!(
        project_byte_access(machine(), &facts, op(3), &retained_read).unwrap(),
        Kind::ByteSequenceRead {
            source: read_source,
            indices: Vec::new(),
            index: val(1),
            length: val(2),
            obligation: bound,
            accepted_fact: facts[0].identity,
        }
    );
    assert_eq!(
        project_byte_access(machine(), &facts, op(4), &retained_write).unwrap(),
        Kind::ByteSequenceWrite {
            destination: write_destination,
            indices: Vec::new(),
            index: val(1),
            value: result.value,
            length: val(2),
            obligation: bound,
            accepted_fact: facts[1].identity,
        }
    );
    assert!(project_byte_access(machine(), &facts[1..], op(3), &retained_read).is_err());
    assert!(project_byte_access(machine(), &facts[..1], op(4), &retained_write).is_err());
    assert!(project_byte_access(machine(), &facts, op(3), &retained_write).is_err());
}

#[test]
fn retained_byte_field_read_preserves_both_bounds_and_audits_the_field() {
    use crate::preparation::legalization::source::scalar_graph::instruction::storage_instructions::project_structural_byte_sequence_field_read;
    use legalized_operations::LegalizedScalarInstructionKind;
    use semantic_vocabulary::ObligationId;

    let mut names = TerminalIdentityTableBuilder::default();
    let mut field = scalar_field(1, names.intern("path"), u64_type());
    field.field_type =
        StructuralFieldType::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        });
    let selected_field = field.id;
    let parameter = parameter(ty(2));
    let selector_bound = ObligationId::new(2).unwrap();
    let byte_bound = ObligationId::new(3).unwrap();
    let source = terminal_psi::StructuralArgument {
        place: parameter.place,
        access: parameter.access,
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: val(1),
            obligation: selector_bound,
        }],
    };
    let result = AbstractResult {
        value: val(4),
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap()),
    };

    let integer_source = |ordinal, value| TargetUnitScalarArgumentSource::IntegerImmediate {
        defining_operation: op(ordinal),
        source_value: val(ordinal),
        scalar_type: u64_type(),
        value: IntegerValue::Unsigned(value),
    };
    let selector = integer_source(1, 1);
    let index = integer_source(2, 0);
    let row = TargetUnitOperation::StructuralByteSequenceFieldRead {
        psi_operation: op(4),
        result,
        source: source.clone(),
        field: selected_field,
        indices: vec![target_operations::TargetStructuralRuntimeIndex {
            operand: selector,
            stride: 32,
            extent: Some(4),
            obligation: selector_bound,
        }],
        index,
        length: val(3),
        obligation: byte_bound,
    };
    let facts = [selector_bound, byte_bound].map(|obligation| {
        optimization_unit::AcceptedObligationFact::new(
            psi(),
            [7; 32],
            machine(),
            optimization_unit::PsiProvenance::Operation(op(4)),
            obligation,
            vec![2],
        )
    });
    let project = |facts: &[optimization_unit::AcceptedObligationFact]| {
        project_structural_byte_sequence_field_read(machine(), facts, &row)
    };
    let LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead {
        source: projected_source,
        field,
        indices,
        index: projected_index,
        length,
        obligation,
        accepted_fact,
    } = project(&facts).unwrap()
    else {
        panic!("byte field read");
    };
    assert_eq!(projected_source, source);
    assert_eq!(
        (field, projected_index, length, obligation),
        (selected_field, val(2), val(3), byte_bound)
    );
    assert_eq!(accepted_fact, facts[1].identity);
    assert_eq!(indices.len(), 1);
    assert_eq!(
        (
            indices[0].operand.value,
            indices[0].stride,
            indices[0].extent,
            indices[0].accepted_fact
        ),
        (val(1), 32, Some(4), facts[0].identity)
    );
    assert!(
        project(&facts[..1]).is_err(),
        "each byte owes its own bound"
    );
    assert!(
        project(&facts[1..]).is_err(),
        "the enclosing array owes a separate bound"
    );
}

#[test]
fn retained_view_inputs_project_without_bodies_and_keep_independent_custody() {
    use target_operations::{
        TargetByteView, TargetElementView, TargetElementViewRegion, TargetIntegerExpression,
    };
    let mut names = TerminalIdentityTableBuilder::default();
    let mut scalar = reference_type(1, names.intern("Word"), ty(1));
    scalar.shape = StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(u64_type()));
    let mut array = scalar.clone();
    array.id = ty(2);
    array.identity = names.intern("Words");
    array.shape = StructuralTypeShape::FixedArray {
        element: ty(1),
        length: terminal_psi::ArrayExtent::Literal(4),
    };
    let mut view_type = scalar.clone();
    view_type.id = ty(3);
    view_type.identity = names.intern("WordsView");
    view_type.shape = StructuralTypeShape::ElementView {
        element: ty(1),
        access: Some(StructuralAccess::SharedBorrow),
    };
    let source = terminal_psi::StructuralArgument {
        place: place(1),
        access: StructuralAccess::SharedBorrow,
        path: Vec::new(),
    };
    let result = structural_result(place(2), ty(3));
    let operation = AbstractOperation::EstablishElementView {
        psi_operation: op(1),
        result: result.clone(),
        destination: result.place,
        source: source.clone(),
        element: ty(1),
        region: terminal_psi::ElementViewRegion::WholeCollection,
    };
    let function = function_with_body(
        vec![parameter(ty(2))],
        vec![entry(
            1,
            vec![
                operation.clone(),
                AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let plan = plan(names, vec![scalar, array, view_type], function);
    let mut target = target_plan(&plan, vec![block(1, Vec::new(), return_unit(1))]);
    let row = TargetUnitOperation::EstablishElementView {
        result: result.clone(),
        view: TargetElementView::Established {
            psi_operation: op(1),
            place: result.place,
            structural_type: result.structural_type,
            element: ty(1),
            root_structural_type: ty(2),
            source_byte_offset: 0,
            indices: Vec::new(),
            extent: target_operations::TargetViewExtent::Fixed(4),
            region: TargetElementViewRegion::WholeCollection,
            element_stride: 8,
            source: target_operations::TargetStructuralArgumentSource::Placement(
                target.functions[0].graph.parameters[0].placement.clone(),
            ),
            source_argument: source.clone(),
        },
    };
    target.functions[0].graph.blocks[0]
        .operations
        .push(target_operations::TargetInstruction {
            source: None,
            kind: row.clone(),
        });
    let project_view = |row: &TargetUnitOperation| {
        crate::preparation::legalization::source::scalar_graph::instruction::storage_instructions::project_established_view(machine(), &[], row)
    };
    let lowered = project_view(&row).unwrap();
    let legalized_operations::LegalizedScalarInstructionKind::EstablishElementView {
        source: actual_source,
        result: actual_result,
        ..
    } = lowered
    else {
        panic!("view");
    };
    assert_eq!(
        (actual_source, actual_result),
        (source.clone(), result.clone())
    );

    let start = ValueId::new(7).unwrap();
    let end = ValueId::new(8).unwrap();
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let fact = optimization_unit::AcceptedObligationFact::new(
        plan.psi,
        [6; 32],
        machine(),
        optimization_unit::PsiProvenance::Operation(op(1)),
        obligation,
        vec![7],
    );
    let immediate = || {
        Box::new(TargetIntegerExpression::Immediate {
            source_value: start,
            value: IntegerValue::Unsigned(0),
        })
    };
    let home = || {
        Box::new(TargetIntegerExpression::ScalarHome(
            target_operations::TargetUnitScalarHomeRequirement {
                defining_operation: op(2),
                source_value: end,
                scalar_type: ScalarType::Integer(u64_type()),
                shape: calling_conventions::ValueShape::integer(8, 8),
            },
        ))
    };
    for byte in [false, true] {
        let row = if byte {
            TargetUnitOperation::ByteSequenceSubslice {
                result: result.clone(),
                view: TargetByteView::Subslice {
                    psi_operation: op(1),
                    place: result.place,
                    source: source.clone(),
                    indices: Vec::new(),
                    start: immediate(),
                    end: home(),
                    length: ValueId::new(9).unwrap(),
                    obligation,
                },
            }
        } else {
            TargetUnitOperation::ElementViewSubslice {
                result: result.clone(),
                view: TargetElementView::Subslice {
                    psi_operation: op(1),
                    place: result.place,
                    source: source.clone(),
                    indices: Vec::new(),
                    start: Box::new(TargetIntegerExpression::Parameter {
                        source_value: start,
                        parameter_index: 0,
                        location: target_operations::ScalarParameterLocation::Register(
                            calling_conventions::MachineRegister::X86Rdi,
                        ),
                    }),
                    end: Box::new(TargetIntegerExpression::BlockParameter(
                        target_operations::TargetScalarBlockValue {
                            block: block_id(1),
                            value: end,
                            scalar_type: ScalarType::Integer(u64_type()),
                        },
                    )),
                    length: ValueId::new(9).unwrap(),
                    obligation,
                },
            }
        };
        let project = |machine,
                       facts: &[optimization_unit::AcceptedObligationFact],
                       row: &TargetUnitOperation| {
            crate::preparation::legalization::source::scalar_graph::instruction::storage_instructions::project_subslice(machine, facts, row)
        };
        let lowered = project(machine(), std::slice::from_ref(&fact), &row).unwrap();
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        match lowered {
            legalized_operations::LegalizedScalarInstructionKind::ByteSequenceSubslice {
                start: actual_start,
                end: actual_end,
                accepted_fact,
                ..
            } if byte => assert_eq!(
                (actual_start, actual_end, accepted_fact),
                (start, end, fact.identity)
            ),
            legalized_operations::LegalizedScalarInstructionKind::ElementViewSubslice {
                start: actual_start,
                end: actual_end,
                accepted_fact,
                ..
            } if !byte => assert_eq!(
                (actual_start, actual_end, accepted_fact),
                (start, end, fact.identity)
            ),
            _ => panic!("subslice kind changed"),
        }
        assert!(project(machine(), &[], &row).is_err());
        assert!(
            project(
                MachineId::new(2).unwrap(),
                std::slice::from_ref(&fact),
                &row
            )
            .is_err()
        );
        let mut unsupported = row;
        let (TargetUnitOperation::ByteSequenceSubslice {
            view: TargetByteView::Subslice { start, .. },
            ..
        }
        | TargetUnitOperation::ElementViewSubslice {
            view: TargetElementView::Subslice { start, .. },
            ..
        }) = &mut unsupported
        else {
            panic!("subslice");
        };
        **start = TargetIntegerExpression::BitwiseNot {
            psi_operation: op(3),
            operand: immediate(),
        };
        assert!(
            project(machine(), std::slice::from_ref(&fact), &unsupported).is_err(),
            "a recipe is not a materialized endpoint"
        );
    }
    let mut bytes = row;
    let TargetUnitOperation::EstablishElementView {
        view: TargetElementView::Established { region, .. },
        ..
    } = &mut bytes
    else {
        panic!("view");
    };
    *region = TargetElementViewRegion::RepresentationBytes {
        start: immediate(),
        end: home(),
        obligation,
    };
    let lowered = crate::preparation::legalization::source::scalar_graph::instruction::storage_instructions::project_established_view(machine(), std::slice::from_ref(&fact), &bytes).unwrap();
    assert!(
        matches!(lowered, legalized_operations::LegalizedScalarInstructionKind::EstablishElementView { region: terminal_psi::ElementViewRegion::RepresentationBytes { start: actual_start, end: actual_end, .. }, accepted_fact: Some(identity), .. } if actual_start == start && actual_end == end && identity == fact.identity)
    );
    assert!(project_view(&bytes).is_err());
}

#[test]
fn retained_reference_selectors_project_without_bodies_and_audit_exact_geometry() {
    let mut names = TerminalIdentityTableBuilder::default();
    let mut cell = reference_type(1, names.intern("Cell"), ty(1));
    cell.shape = StructuralTypeShape::Record {
        storage: StructuralRecordStorage::Packed,
        fields: vec![scalar_field(1, names.intern("value"), u64_type())],
    };
    let mut array = cell.clone();
    array.id = ty(2);
    array.identity = names.intern("Cells");
    array.shape = StructuralTypeShape::FixedArray {
        element: ty(1),
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    let reference = reference_type(3, names.intern("CellRef"), ty(1));
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let index = TargetUnitScalarArgumentSource::IntegerImmediate {
        defining_operation: op(1),
        source_value: ValueId::new(1).unwrap(),
        scalar_type: u64_type(),
        value: IntegerValue::Unsigned(1),
    };
    let source = terminal_psi::StructuralArgument {
        place: place(1),
        access: StructuralAccess::SharedBorrow,
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: index.source_value(),
            obligation,
        }],
    };
    let mut result = structural_result(place(2), ty(3));
    result.multiplicity = StructuralMultiplicity::Affine;
    let operation = AbstractOperation::EstablishReference {
        psi_operation: op(2),
        result: result.clone(),
        source: source.clone(),
        storage: None,
    };
    let function = function_with_body(
        vec![parameter(ty(2))],
        vec![entry(
            1,
            vec![
                AbstractOperation::IntegerConstant {
                    observed: None,
                    psi_operation: op(1),
                    result: index.source_value(),
                    scalar_type: ScalarType::Integer(u64_type()),
                    value: IntegerValue::Unsigned(1),
                },
                operation.clone(),
                AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let plan = plan(names, vec![cell, array, reference], function);
    let mut target = target_plan(&plan, vec![block(1, Vec::new(), return_unit(1))]);
    let row = TargetUnitOperation::EstablishReference {
        psi_operation: op(2),
        result_home: TargetStructuralHomeRequirement {
            origin: TargetStructuralHomeOrigin::OperationResult {
                operation: op(2),
                result: result.clone(),
            },
            layout: TargetStructuralHomeLayout::Aggregate(
                calling_conventions::ValueShape::integer(8, 8),
            ),
        },
        source: source.clone(),
        storage: None,
        indices: vec![target_operations::TargetStructuralRuntimeIndex {
            operand: index,
            stride: 8,
            extent: Some(2),
            obligation,
        }],
    };
    target.functions[0].graph.blocks[0]
        .operations
        .push(target_operations::TargetInstruction {
            source: None,
            kind: row.clone(),
        });
    let fact = optimization_unit::AcceptedObligationFact::new(
        plan.psi,
        [6; 32],
        machine(),
        optimization_unit::PsiProvenance::Operation(op(2)),
        obligation,
        vec![7],
    );
    // No source function or geometry catalog is available to construction.
    let lowered =
        crate::preparation::legalization::source::scalar_graph::instruction::project_reference(
            machine(),
            std::slice::from_ref(&fact),
            &row,
        )
        .unwrap();
    let legalized_operations::LegalizedScalarInstructionKind::EstablishReference {
        result: actual,
        source: actual_source,
        indices,
        shape,
        ..
    } = lowered
    else {
        panic!("reference");
    };
    assert_eq!((actual, actual_source), (result, source));
    assert_eq!(shape, calling_conventions::ValueShape::integer(8, 8));
    assert_eq!(
        (
            indices[0].operand.value,
            indices[0].stride,
            indices[0].extent,
            indices[0].accepted_fact
        ),
        (index.source_value(), 8, Some(2), fact.identity)
    );
    assert!(
        crate::preparation::legalization::source::scalar_graph::instruction::project_reference(
            machine(),
            &[],
            &row
        )
        .is_err()
    );
    assert!(
        crate::preparation::legalization::source::scalar_graph::instruction::project_reference(
            MachineId::new(2).unwrap(),
            &[fact],
            &row,
        )
        .is_err()
    );
}

// Exercise the metadata boundary without asserting program acceptance.
#[test]
fn qualified_numeric_replay_needs_the_module_and_actual_numeric_meaning() {
    use semantic_vocabulary::{BoundaryMachineId, QualifiedScalarType, ScalarQualificationSetId};
    use target_operations::{
        BoundaryExecutionBinding, CompilerBuiltinExecution, IeeeFloatArithmeticOperation,
        IeeeFloatIntegerCarrier, IeeeFloatToIntegerDomain, NearestIeeeFloatArithmeticRealization,
        TargetUnitScalarHomeRequirement,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        NominalDeclarationIdentity,
    };
    let mut names = TerminalIdentityTableBuilder::default();
    let identity = names.intern("untrusted qualified numeric declaration");
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let boundary = BoundaryMachineId::new(1).unwrap();
    let declaration = BoundaryMachineDeclaration {
        id: boundary,
        declaration: None,
        numeric_intrinsic: None,
        role: BoundaryDeclarationRole::Callable,
        kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
        completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
        unconditional_termination: true,
        identity,
        owner: NominalDeclarationIdentity::new(identity),
        attachment: None,
        parameter_order: vec![],
        scalar_parameters: vec![],
        crash_routes: vec![],
        structural_parameters: vec![],
        result: BoundaryMachineResult::Scalar(QualifiedScalarType {
            scalar_type: scalar,
            qualifications: ScalarQualificationSetId::new(1),
        }),
        result_reference_regions: vec![],
        result_lifetimes: Some(vec![]),
        requires: vec![],
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        normal_qualifications: vec![],
        scalar_domain_requirements: vec![],
        scalar_requires: vec![],
        scalar_ensures: vec![],
        reference_outputs: vec![],
        program_local_root_introductions: vec![],
        content_guarantees: vec![],
        fixed_service_reach: vec![],
        service_reach_is_installation_bound: false,
        owning_service: None,
        published_service_ceiling: vec![],
        published_synchronous_entries: vec![],
    };
    let plan = plan(
        names,
        vec![],
        function_with_body(
            vec![],
            vec![entry(
                1,
                vec![AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: vec![],
                }],
            )],
        ),
    );
    let mut target = target_plan(&plan, vec![block(1, vec![], return_unit(1))]);
    // An unrelated qualified foreign declaration is not a numeric demand.
    crate::preparation::legalization::scalar_graph::call_origin::validate_qualified_numeric_executions(
        &target,
        std::slice::from_ref(&declaration),
        None,
    )
    .unwrap();
    let realization = NearestIeeeFloatArithmeticRealization {
        operation: IeeeFloatArithmeticOperation::TruncateToInteger {
            target: IeeeFloatIntegerCarrier::I32,
            domain: IeeeFloatToIntegerDomain::Saturating,
        },
        format: semantic_vocabulary::IeeeFloatFormat::Binary32,
        x86_scalar_fma: None,
    };
    target.functions[0].graph.blocks[0]
        .operations
        .push(target_operations::TargetInstruction {
            source: None,
            kind: TargetUnitOperation::NearestIeeeFloatArithmetic {
                psi_operation: op(1),
                boundary,
                execution: BoundaryExecutionBinding::CompilerBuiltin(
                    CompilerBuiltinExecution::NearestIeeeFloatArithmetic {
                        operation: realization.operation,
                        format: realization.format,
                    },
                ),
                realization,
                result_home: TargetUnitScalarHomeRequirement {
                    defining_operation: op(1),
                    source_value: ValueId::new(1).unwrap(),
                    scalar_type: scalar,
                    shape: crate::preparation::legalization::scalar_graph::scalar_shape(scalar)
                        .unwrap(),
                },
                arguments: vec![],
            },
        });
    assert!(
        crate::preparation::legalization::scalar_graph::call_origin::validate_qualified_numeric_executions(
            &target,
            std::slice::from_ref(&declaration),
            None
        )
        .is_err()
    );
    let mut module = TerminalModule::declarations();
    module
        .interfaces
        .boundary_machines
        .push(declaration.clone());
    assert!(
        crate::preparation::legalization::scalar_graph::call_origin::validate_qualified_numeric_executions(
            &target,
            std::slice::from_ref(&declaration),
            Some(&module)
        )
        .is_err()
    );
}
