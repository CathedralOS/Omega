// Retained-row projection and custody-audit tests for byte-view stores, structural copies, tag tests, sequence lengths, element-view reads, and primitive stores.

use super::*;

#[test]
fn retained_byte_view_store_projects_and_audits_exact_operands() {
    use crate::preparation::legalization::source::scalar_graph::instruction::storage_instructions::project_byte_view_store;
    use legalized_operations::LegalizedScalarInstructionKind;
    use terminal_psi::ByteSequenceCarrier;

    let carrier = ByteSequenceCarrier::BorrowedView {
        access: Some(StructuralAccess::SharedBorrow),
    };
    let mut names = TerminalIdentityTableBuilder::default();
    let mut field = scalar_field(1, names.intern("bytes"), u64_type());
    field.field_type = StructuralFieldType::ByteSequence(carrier);
    let selected_field = field.id;
    let mut stored = parameter(ty(1));
    stored.access = StructuralAccess::MutableBorrow;
    let obligation = semantic_vocabulary::ObligationId::new(3).unwrap();
    let destination = terminal_psi::StructuralArgument {
        place: stored.place,
        access: stored.access,
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: val(4),
            obligation,
        }]
        .into(),
    };
    let index_source = TargetUnitScalarArgumentSource::IntegerImmediate {
        defining_operation: op(1),
        source_value: val(4),
        scalar_type: u64_type(),
        value: IntegerValue::Unsigned(1),
    };
    let row = TargetUnitOperation::StructuralByteViewFieldStore {
        psi_operation: op(2),
        destination: destination.clone(),
        field: Some(selected_field),
        source: place(2),
        indices: vec![target_operations::TargetStructuralRuntimeIndex {
            operand: index_source,
            stride: 16,
            extent: Some(4),
            obligation,
        }]
        .into(),
    };
    let fact = optimization_unit::AcceptedObligationFact::new(
        psi(),
        [7; 32],
        machine(),
        optimization_unit::PsiProvenance::Operation(op(2)),
        obligation,
        vec![2],
    );
    let facts = std::slice::from_ref(&fact);
    let LegalizedScalarInstructionKind::StructuralByteViewFieldStore {
        destination: projected,
        field,
        source,
        indices,
    } = project_byte_view_store(machine(), facts, &row).unwrap()
    else {
        panic!("byte descriptor store");
    };
    assert_eq!(projected, destination);
    assert_eq!((source, field), (place(2), Some(selected_field)));
    assert_eq!(indices.len(), 1);
    assert_eq!(
        (
            indices[0].stride,
            indices[0].extent,
            indices[0].accepted_fact
        ),
        (16, Some(4), fact.identity)
    );
    assert!(project_byte_view_store(machine(), &[], &row).is_err());
}

#[test]
fn retained_storage_copies_stores_and_tag_tests_project_without_bodies() {
    use crate::preparation::legalization::source::scalar_graph::instruction::storage_instructions::{
        project_structural_case_membership, project_structural_field_store,
        project_structural_leaf_copy,
    };
    use legalized_operations::LegalizedScalarInstructionKind as Kind;
    use target_operations::TargetStructuralRuntimeIndex;
    // Selection must build these three rows from the target row, the shared
    // type catalog and the admitted fact list alone; no earlier body is passed.
    let mut names = TerminalIdentityTableBuilder::default();
    let field_name = names.intern("value");
    let mut cell = reference_type(1, names.intern("Cell"), ty(1));
    cell.shape = StructuralTypeShape::Record {
        storage: StructuralRecordStorage::Packed,
        fields: vec![scalar_field(1, field_name, u64_type())],
    };
    let types = vec![cell];
    let geometry =
        crate::preparation::native_geometry::NativeGeometry::new(&types, HOST()).unwrap();
    let obligation = semantic_vocabulary::ObligationId::new(3).unwrap();
    let index = TargetStructuralRuntimeIndex {
        operand: TargetUnitScalarArgumentSource::Parameter {
            parameter_index: 0,
            source_value: val(4),
            scalar_type: target_operations::selector_carrier_type(),
        },
        stride: 8,
        extent: Some(5),
        obligation,
    };
    let fact = optimization_unit::AcceptedObligationFact::new(
        psi(),
        [6; 32],
        machine(),
        optimization_unit::PsiProvenance::Operation(op(2)),
        obligation,
        vec![7],
    );
    let facts = std::slice::from_ref(&fact);
    let path = vec![StructuralPathSegment::RuntimeIndex {
        index: val(4),
        obligation,
    }];

    let membership = TargetUnitOperation::StructuralCaseMembership {
        psi_operation: op(2),
        result: boolean_result(),
        source: place(1),
        path: path.clone().into(),
        tag_byte_offset: 8,
        tag_byte_size: 4,
        discriminant: calling_conventions::SumDiscriminantEncoding::Tagged,
        case: case_id(1),
        case_tag: 0,
        indices: vec![index.clone()].into(),
        pointer_slots: vec![TargetCasePointerSlot {
            byte_offset: 0,
            index_start: 0,
            index_end: 1,
            scalar_descriptor: false,
        }]
        .into(),
    };
    let Kind::StructuralCaseMembership {
        indices,
        tag_byte_offset,
        ..
    } = project_structural_case_membership(machine(), facts, &membership).unwrap()
    else {
        panic!("membership");
    };
    assert_eq!(tag_byte_offset, 8);
    assert_eq!(
        (indices[0].extent, indices[0].accepted_fact),
        (Some(5), fact.identity)
    );
    assert!(project_structural_case_membership(machine(), &[], &membership).is_err());
    let mut overlong = membership.clone();
    let TargetUnitOperation::StructuralCaseMembership { pointer_slots, .. } = &mut overlong else {
        panic!("membership");
    };
    let mut slots = pointer_slots.to_vec();
    slots[0].index_end = 2;
    *pointer_slots = slots.into();
    assert!(project_structural_case_membership(machine(), facts, &overlong).is_err());

    let result = structural_result(place(2), ty(1));
    let layout = TargetStructuralHomeLayout::Aggregate(geometry.shape(ty(1)).unwrap());
    let copy = TargetUnitOperation::StructuralLeafCopy {
        psi_operation: op(2),
        result_home: home(op(2), &result, layout.clone()),
        source: place(1),
        path: abstract_operations::StructuralCopyPath::Ordinary(path.clone()),
        byte_offset: 0,
        indices: vec![index.clone()].into(),
    };
    let Kind::StructuralLeafCopy {
        result: copied,
        shape,
        indices,
        ..
    } = project_structural_leaf_copy(machine(), facts, &copy).unwrap()
    else {
        panic!("leaf copy");
    };
    assert_eq!(copied, result);
    assert_eq!(shape, layout.shape());
    assert_eq!(indices[0].accepted_fact, fact.identity);
    assert!(project_structural_leaf_copy(machine(), &[], &copy).is_err());
    let mut foreign = copy.clone();
    let TargetUnitOperation::StructuralLeafCopy { result_home, .. } = &mut foreign else {
        panic!("leaf copy");
    };
    *result_home = home(op(9), &result, layout);
    assert!(project_structural_leaf_copy(machine(), facts, &foreign).is_err());

    let store = TargetUnitOperation::StoreStructuralField {
        streaming: false,
        psi_operation: op(2),
        destination: abstract_operations::StructuralScalarStoreDestination::Parameter(parameter(
            ty(1),
        )),
        path: path.into(),
        field: None,
        value: place(3),
        value_type: ty(1),
        byte_offset: 0,
        indices: vec![index].into(),
    };
    let Kind::StoreStructuralField { shape, indices, .. } =
        project_structural_field_store(machine(), facts, &geometry, &store).unwrap()
    else {
        panic!("store");
    };
    assert_eq!(shape, geometry.shape(ty(1)).unwrap());
    assert_eq!(indices[0].extent, Some(5));
    assert!(project_structural_field_store(machine(), &[], &geometry, &store).is_err());
    let mut unknown = store;
    let TargetUnitOperation::StoreStructuralField { value_type, .. } = &mut unknown else {
        panic!("store");
    };
    *value_type = ty(9);
    assert!(project_structural_field_store(machine(), facts, &geometry, &unknown).is_err());
}

#[test]
fn retained_sequence_lengths_project_with_only_their_rows_and_facts() {
    use crate::preparation::legalization::source::scalar_graph::instruction::storage_instructions::project_sequence_length;
    use legalized_operations::LegalizedScalarInstructionKind as Kind;
    use target_operations::{TargetIntegerExpression as Expression, TargetStructuralRuntimeIndex};

    let operation = op(3);
    let obligation = semantic_vocabulary::ObligationId::new(2).unwrap();
    let source = terminal_psi::StructuralArgument {
        place: place(1),
        path: vec![StructuralPathSegment::RuntimeIndex {
            index: val(1),
            obligation,
        }]
        .into(),
        access: StructuralAccess::SharedBorrow,
    };
    let index = TargetStructuralRuntimeIndex {
        operand: TargetUnitScalarArgumentSource::Parameter {
            parameter_index: 0,
            source_value: val(1),
            scalar_type: target_operations::selector_carrier_type(),
        },
        stride: 16,
        extent: Some(6),
        obligation,
    };
    let fact = optimization_unit::AcceptedObligationFact::new(
        psi(),
        [4; 32],
        machine(),
        optimization_unit::PsiProvenance::Operation(operation),
        obligation,
        vec![2],
    );
    let facts = std::slice::from_ref(&fact);
    let result = AbstractResult {
        value: val(2),
        scalar_type: ScalarType::Integer(u64_type()),
    };
    let definition = |expression| TargetUnitOperation::ScalarDefinition {
        result_home: target_operations::TargetUnitScalarHomeRequirement {
            defining_operation: operation,
            source_value: result.value,
            scalar_type: result.scalar_type,
            shape: crate::preparation::legalization::scalar_graph::scalar_shape(result.scalar_type)
                .unwrap(),
        },
        expression: target_operations::TargetScalarExpression::Integer {
            scalar_type: u64_type(),
            expression,
        },
    };
    let byte = definition(Expression::ByteSequenceLength {
        psi_operation: operation,
        source_value: result.value,
        source: source.clone(),
        indices: vec![index.clone()].into(),
        length_byte_offset: 0,
    });
    let element = definition(Expression::ElementViewLength {
        psi_operation: operation,
        source_value: result.value,
        source: source.clone(),
        indices: vec![index.clone()].into(),
        length_byte_offset: 8,
    });
    let field = TargetUnitOperation::StructuralByteSequenceFieldLength {
        psi_operation: operation,
        result,
        source: source.clone(),
        field: StructuralFieldId::new(1).unwrap(),
        indices: vec![index].into(),
    };
    for (row, expected_offset) in [(&byte, Some(0)), (&element, Some(8)), (&field, None)] {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        let (projected_source, indices, observed_offset) =
            match project_sequence_length(machine(), facts, operation, row).unwrap() {
                Kind::ByteSequenceLength {
                    source,
                    indices,
                    length_byte_offset,
                } => (source, indices, Some(length_byte_offset)),
                Kind::ElementViewLength {
                    source,
                    indices,
                    length_byte_offset,
                } => (source, indices, Some(length_byte_offset)),
                Kind::StructuralByteSequenceFieldLength {
                    source,
                    indices,
                    field,
                } => {
                    assert_eq!(field, StructuralFieldId::new(1).unwrap());
                    (source, indices, None)
                }
                actual => panic!("expected length, got {actual:?}"),
            };
        assert_eq!(projected_source, source);
        assert_eq!(observed_offset, expected_offset);
        assert_eq!(indices.len(), 1);
        assert_eq!(
            (
                indices[0].stride,
                indices[0].extent,
                indices[0].accepted_fact
            ),
            (16, Some(6), fact.identity)
        );
        assert!(project_sequence_length(machine(), &[], operation, row).is_err());
        assert!(project_sequence_length(machine(), facts, op(4), row).is_err());
    }
    let folded = definition(Expression::Immediate {
        source_value: result.value,
        value: IntegerValue::Unsigned(33),
    });
    assert!(matches!(
        project_sequence_length(machine(), &[], operation, &folded),
        Ok(Kind::Constant(IntegerValue::Unsigned(33)))
    ));
}

#[test]
fn retained_element_view_reads_use_the_exact_descriptor_index_and_leaf() {
    use crate::preparation::legalization::source::scalar_graph::instruction::storage_instructions::project_element_view_read;
    use legalized_operations::LegalizedScalarInstructionKind;
    use semantic_vocabulary::{IeeeFloatFormat, ObligationId};
    use target_operations::{
        TargetBooleanExpression, TargetIntegerExpression, TargetScalarExpression,
        TargetUnitScalarHomeRequirement,
    };

    use terminal_psi::StructuralArgument;

    for scalar in [
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ScalarType::boolean_storage_type(16).unwrap(),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
    ] {
        let mut names = TerminalIdentityTableBuilder::default();
        let sibling = scalar_field(1, names.intern("sibling"), u64_type());
        let mut field = scalar_field(2, names.intern("selected"), u64_type());
        field.field_type = StructuralFieldType::Scalar(scalar);
        let path = vec![StructuralPathSegment::Field(field.identity)];
        let mut element = reference_type(1, names.intern("Element"), ty(1));
        element.multiplicity = terminal_psi::StructuralMultiplicity::Unrestricted;
        element.shape = StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Packed,
            fields: vec![sibling, field],
        };
        let mut view_type = reference_type(2, names.intern("View"), ty(2));
        view_type.shape = StructuralTypeShape::ElementView {
            element: ty(1),
            access: Some(StructuralAccess::SharedBorrow),
        };
        let source = parameter(ty(2));
        let mut peer = parameter_at(2, ty(2));
        peer.position = 1;
        let bound = ObligationId::new(1).unwrap();
        let result = AbstractResult {
            value: val(3),
            scalar_type: scalar,
        };
        let read = AbstractOperation::ElementViewRead {
            psi_operation: op(3),
            result,
            source: StructuralArgument::whole(source.place, source.access),
            index: val(1),
            length: val(2),
            obligation: bound,
            path: path.clone(),
        };
        let function = function_with_body(
            vec![source.clone(), peer],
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
                    AbstractOperation::ElementViewLength {
                        psi_operation: op(2),
                        result: AbstractResult {
                            value: val(2),
                            scalar_type: ScalarType::Integer(u64_type()),
                        },
                        source: terminal_psi::StructuralArgument::whole(
                            source.place,
                            source.access,
                        ),
                    },
                    read.clone(),
                    AbstractOperation::ReturnUnit {
                        psi_edge: edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        );
        let plan = plan(names, vec![element, view_type], function);
        let target = target_plan(&plan, vec![block(1, Vec::new(), return_unit(1))]);
        let row =
            |position: usize, literal, element_byte_offset, path: Vec<StructuralPathSegment>| {
                let parameter = &target.functions[0].graph.parameters[position];
                let source = StructuralArgument::whole(parameter.place, source.access);
                let indices = std::sync::Arc::from([]);
                let path: std::sync::Arc<[StructuralPathSegment]> = path.into();
                let index = target_operations::TargetIntegerOperand::Immediate {
                    source_value: val(1),
                    value: IntegerValue::Unsigned(literal),
                };
                let source_value = result.value;
                let psi_operation = op(3);
                let length = val(2);
                let obligation = bound;
                macro_rules! read {
                ($module:ident :: $variant:ident $(, $format:ident)?) => {
                    $module::$variant {
                        $($format,)?
                        psi_operation, source_value, source, indices, index, length, obligation,
                        path, element_byte_offset,
                    }
                };
            }
                let expression = match scalar {
                    ScalarType::Integer(scalar_type) => TargetScalarExpression::Integer {
                        scalar_type,
                        expression: read!(TargetIntegerExpression::ElementViewRead),
                    },
                    ScalarType::BooleanBits(width) => TargetScalarExpression::Boolean(read!(
                        TargetBooleanExpression::ElementViewRead,
                        width
                    )),
                    ScalarType::IeeeFloat(format) => {
                        read!(TargetScalarExpression::IeeeFloatElementViewRead, format)
                    }
                    ScalarType::UnsizedBoolean | ScalarType::Callable(_) => {
                        unreachable!("the test inputs contain only sized numbers and booleans")
                    }
                };
                TargetUnitOperation::ScalarDefinition {
                    result_home: TargetUnitScalarHomeRequirement {
                        defining_operation: op(3),
                        source_value: result.value,
                        scalar_type: scalar,
                        shape: crate::preparation::legalization::scalar_graph::scalar_shape(scalar)
                            .unwrap(),
                    },
                    expression,
                }
            };
        let retained = row(0, 1, 8, path.clone());
        let fact = optimization_unit::AcceptedObligationFact::new(
            plan.psi,
            [7; 32],
            machine(),
            optimization_unit::PsiProvenance::Operation(op(3)),
            bound,
            vec![2],
        );
        let facts = std::slice::from_ref(&fact);
        assert_eq!(
            project_element_view_read(machine(), facts, op(3), &retained).unwrap(),
            Some(LegalizedScalarInstructionKind::ElementViewRead {
                source: StructuralArgument::whole(source.place, source.access),
                index: val(1),
                length: val(2),
                obligation: bound,
                accepted_fact: fact.identity,
                path: path.clone().into(),
                indices: Vec::new().into(),
            }),
        );
        assert!(project_element_view_read(machine(), &[], op(3), &retained).is_err());
        assert!(project_element_view_read(machine(), facts, op(4), &retained).is_err());
        if matches!(scalar, ScalarType::BooleanBits(_)) {
            let mut mismatched = retained.clone();
            let TargetUnitOperation::ScalarDefinition { result_home, .. } = &mut mismatched else {
                unreachable!()
            };
            result_home.scalar_type = ScalarType::boolean_storage_type(32).unwrap();
            assert!(project_element_view_read(machine(), facts, op(3), &mismatched).is_err());
        }
        let dynamic_path = vec![StructuralPathSegment::RuntimeIndex {
            index: val(1),
            obligation: bound,
        }];
        assert!(
            project_element_view_read(machine(), facts, op(3), &row(0, 1, 8, dynamic_path))
                .is_err()
        );
    }
}

#[test]
fn retained_primitive_store_projects_indexed_leaf_and_audits_exact_geometry() {
    use crate::preparation::legalization::source::scalar_graph::instruction::storage_instructions::project_write_only_primitive_store;
    use abstract_operations::StructuralScalarStoreDestination;
    use legalized_operations::LegalizedScalarInstructionKind;
    use semantic_vocabulary::ObligationId;

    let mut names = TerminalIdentityTableBuilder::default();
    let scalar = ScalarType::Integer(u64_type());
    let mut leaf = reference_type(1, names.intern("Scalar"), ty(1));
    leaf.shape = StructuralTypeShape::PrimitiveScalar(scalar);
    let array = |id, identity, element| {
        let mut array = reference_type(id, identity, ty(id));
        array.shape = StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(2),
        };
        array
    };
    let inner = array(2, names.intern("Row"), ty(1));
    let outer = array(3, names.intern("Matrix"), ty(2));
    let mut parameter = parameter(ty(3));
    parameter.access = StructuralAccess::WriteOnlyBorrow;
    let destination = StructuralScalarStoreDestination::Parameter(parameter.clone());
    let bound = ObligationId::new(1).unwrap();
    let path = vec![
        StructuralPathSegment::FixedIndex(1),
        StructuralPathSegment::RuntimeIndex {
            index: val(1),
            obligation: bound,
        },
    ];
    let value = AbstractResult {
        value: val(2),
        scalar_type: scalar,
    };
    let store = AbstractOperation::WriteOnlyPrimitiveStore {
        psi_operation: op(3),
        destination: destination.clone(),
        path: path.clone(),
        value,
        range_obligation: None,
    };
    let constant = |ordinal, value| AbstractOperation::IntegerConstant {
        observed: None,
        psi_operation: op(ordinal),
        result: val(ordinal),
        scalar_type: scalar,
        value: IntegerValue::Unsigned(value),
    };
    let function = function_with_body(
        vec![parameter],
        vec![entry(
            1,
            vec![
                constant(1, 1),
                constant(2, 93),
                store.clone(),
                AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let plan = plan(names, vec![leaf, inner, outer], function);
    let target = target_plan(&plan, vec![block(1, Vec::new(), return_unit(1))]);
    let parameter = &target.functions[0].graph.parameters[0];
    let immediate = |ordinal, value| TargetUnitScalarArgumentSource::IntegerImmediate {
        defining_operation: op(ordinal),
        source_value: val(ordinal),
        scalar_type: u64_type(),
        value: IntegerValue::Unsigned(value),
    };
    let selector = immediate(1, 1);
    let store_value = immediate(2, 93);
    let row = |byte_offset, byte_size, stride| TargetUnitOperation::WriteOnlyPrimitiveStore {
        psi_operation: op(3),
        destination: destination.clone(),
        path: path.clone().into(),
        destination_type: plan.structural_types[2].clone(),
        destination_storage: target_operations::TargetStructuralArgumentSource::Placement(
            parameter.placement.clone(),
        ),
        source: store_value,
        byte_offset,
        byte_size,
        indices: vec![target_operations::TargetStructuralRuntimeIndex {
            operand: selector,
            stride,
            extent: Some(2),
            obligation: bound,
        }]
        .into(),
    };
    let retained = row(16, 8, 8);
    let fact = optimization_unit::AcceptedObligationFact::new(
        plan.psi,
        [7; 32],
        machine(),
        optimization_unit::PsiProvenance::Operation(op(3)),
        bound,
        vec![2],
    );
    let LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore {
        destination: projected_destination,
        path: projected_path,
        value: projected_value,
        byte_offset,
        byte_size,
        indices,
    } = project_write_only_primitive_store(machine(), std::slice::from_ref(&fact), &retained)
        .unwrap()
    else {
        panic!("primitive store");
    };
    assert_eq!(projected_destination, destination);
    assert_eq!(projected_path.as_ref(), path.as_slice());
    assert_eq!(projected_value, value);
    assert_eq!((byte_offset, byte_size), (16, 8));
    assert_eq!(indices.len(), 1);
    assert_eq!(
        (
            indices[0].operand.value,
            indices[0].stride,
            indices[0].extent,
            indices[0].accepted_fact
        ),
        (val(1), 8, Some(2), fact.identity)
    );
    assert!(project_write_only_primitive_store(machine(), &[], &retained).is_err());
    // The retained target row still must fit the instruction's byte-width
    // field. Preserve the conversion's cause instead of a bare custody error.
    let oversized = row(16, 256, 8);
    let error =
        project_write_only_primitive_store(machine(), std::slice::from_ref(&fact), &oversized)
            .unwrap_err()
            .attributed(machine(), Some(op(3)));
    let diagnostic = error.to_string();
    assert!(diagnostic.contains("TryFromIntError"), "{diagnostic}");
    assert!(matches!(
        error,
        crate::preparation::LegalizationError::SourceCustodyMismatch {
            machine: Some(owner),
            operation: Some(operation),
            ..
        } if owner == machine() && operation == op(3)
    ));
}
