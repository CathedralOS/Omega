// Tests for `scalar_observations`: catalog read equations, readable-crossing extent checks, alignment bounds on live vs. erased storage, and symbolic layout detection.

use super::*;
use terminal_psi::TerminalIdentityIndex;

#[test]
fn scalar_application_reads_keep_the_exact_catalog_identity_and_carrier() {
    use semantic_vocabulary::{OperationId, ScalarQualificationSetId, ValueId};
    use terminal_psi::{LayoutMeasurement, OperationResult, ScalarApplication, ValueDeclaration};
    let carrier = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let mut applications = ScalarApplications::default();
    let declare = |measurement| ScalarApplication::LayoutObservation {
        subject: StructuralTypeId::new(1).unwrap(),
        measurement,
        semantics_version: LayoutMeasurement::SEMANTICS_VERSION,
        scalar_type: carrier,
    };
    let size = applications
        .insert(declare(LayoutMeasurement::Size))
        .unwrap();
    let alignment = applications
        .insert(declare(LayoutMeasurement::Alignment))
        .unwrap();
    let result = ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: carrier,
        qualifications: ScalarQualificationSetId::ZERO,
        secrecy: Default::default(),
    };
    let read = |application, result| {
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(result),
            OperationKind::ReadScalarApplication { application },
        )
    };
    let equation = scalar_application_read_equation(&applications, &read(size, result));
    assert_eq!(
        equation,
        Ok(Some(Proposition::Equal(
            ScalarTerm::value(result.id, carrier),
            ScalarTerm::Application {
                application: size,
                scalar_type: carrier
            },
        )))
    );
    assert_ne!(
        equation,
        scalar_application_read_equation(&applications, &read(alignment, result)),
        "one observation cannot supply another observation's result"
    );
    assert_eq!(
        scalar_application_read_equation(&ScalarApplications::default(), &read(size, result)),
        Err("scalar application read has no catalog declaration")
    );
    let wrong = ValueDeclaration {
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ..result
    };
    assert_eq!(
        scalar_application_read_equation(&applications, &read(size, wrong)),
        Err("scalar application read result differs from its declared carrier")
    );
}

fn declaration(id: StructuralTypeId, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    }
}

#[test]
fn descriptor_extents_require_exact_readable_crossings() {
    let bytes = StructuralTypeId::new(1).unwrap();
    let array = StructuralTypeId::new(2).unwrap();
    let reference = StructuralTypeId::new(3).unwrap();
    let mut types = [
        declaration(
            bytes,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        ),
        declaration(
            array,
            StructuralTypeShape::FixedArray {
                element: bytes,
                length: 1.into(),
            },
        ),
        declaration(
            reference,
            StructuralTypeShape::Reference {
                referent: array,
                access: StructuralAccess::MutableBorrow,
            },
        ),
    ];
    let path = vec![
        ScalarReadProjection::Referent,
        ScalarReadProjection::Static(Static::FixedIndex(0)),
        ScalarReadProjection::Extent,
    ];
    let count = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    assert_eq!(
        structural_read_scalar_type(types.iter(), reference, &path),
        Some(count)
    );
    assert_eq!(
        structural_read_scalar_type(types.iter(), reference, &path[1..]),
        None
    );
    assert_eq!(
        structural_read_scalar_type(types.iter(), array, &[ScalarReadProjection::Extent]),
        None
    );
    let mut outside = path.clone();
    outside[1] = ScalarReadProjection::Static(Static::FixedIndex(1));
    assert_eq!(
        structural_read_scalar_type(types.iter(), reference, &outside),
        None
    );
    let mut continued = path.clone();
    continued.push(ScalarReadProjection::Extent);
    assert_eq!(
        structural_read_scalar_type(types.iter(), reference, &continued),
        None
    );
    types[2].shape = StructuralTypeShape::Reference {
        referent: array,
        access: StructuralAccess::WriteOnlyBorrow,
    };
    assert_eq!(
        structural_read_scalar_type(types.iter(), reference, &path),
        None
    );
    types[2].shape = StructuralTypeShape::Reference {
        referent: array,
        access: StructuralAccess::MutableBorrow,
    };
    types[0].shape = StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
        access: Some(StructuralAccess::WriteOnlyBorrow),
    });
    assert_eq!(
        structural_read_scalar_type(types.iter(), reference, &path),
        None
    );
}

#[test]
fn alignment_selects_only_live_storage_and_uses_the_original_index_bound() {
    let record = StructuralTypeId::new(1).unwrap();
    let array = StructuralTypeId::new(2).unwrap();
    let count = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let erased = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
    let types = [
        declaration(
            record,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: erased,
                    identity: TerminalIdentityIndex(2),
                    relevance: terminal_psi::BindingRelevance::Erased,
                    field_type: StructuralFieldType::Erased {
                        type_identity: TerminalIdentityIndex(3),
                        scalar: Some(count),
                    },
                    storage: None,
                }],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        ),
        declaration(
            array,
            StructuralTypeShape::FixedArray {
                element: record,
                length: 1.into(),
            },
        ),
    ];
    let observed =
        |path: &[ScalarReadProjection]| structural_read_scalar_type(types.iter(), array, path);
    let first = ScalarReadProjection::from(Static::FixedIndex(0));
    assert_eq!(
        observed(&[first.clone(), ScalarReadProjection::Alignment]),
        Some(count)
    );
    assert_eq!(
        observed(&[
            Static::FixedIndex(1).into(),
            ScalarReadProjection::Alignment
        ]),
        None
    );
    assert_eq!(
        observed(&[
            first,
            Static::Field(erased).into(),
            ScalarReadProjection::Alignment
        ]),
        None
    );
}

#[test]
fn layout_observation_bound_applies_only_to_alignment_queries() {
    use terminal_psi::{LayoutMeasurement, ScalarApplication};

    let carrier = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let mut applications = ScalarApplications::default();
    let size = applications
        .insert(ScalarApplication::LayoutObservation {
            subject: StructuralTypeId::new(1).unwrap(),
            measurement: LayoutMeasurement::Size,
            semantics_version: LayoutMeasurement::SEMANTICS_VERSION,
            scalar_type: carrier,
        })
        .unwrap();
    let alignment = applications
        .insert(ScalarApplication::LayoutObservation {
            subject: StructuralTypeId::new(1).unwrap(),
            measurement: LayoutMeasurement::Alignment,
            semantics_version: LayoutMeasurement::SEMANTICS_VERSION,
            scalar_type: carrier,
        })
        .unwrap();
    let size_term = ScalarTerm::Application {
        application: size,
        scalar_type: carrier,
    };
    let align_term = ScalarTerm::Application {
        application: alignment,
        scalar_type: carrier,
    };
    assert_eq!(layout_observation_bound(&applications, &size_term), None);
    assert_eq!(
        layout_observation_bound(&applications, &align_term),
        Some(Proposition::LessOrEqual(
            ScalarTerm::Integer {
                scalar_type: carrier.as_integer().unwrap(),
                value: semantic_vocabulary::IntegerValue::Unsigned(1),
            },
            align_term,
        ))
    );
}

#[test]
fn symbolic_layout_detection_distinguishes_type_parameters_from_descriptors() {
    let parameter = StructuralTypeId::new(1).unwrap();
    let u64_ty = StructuralTypeId::new(2).unwrap();
    let reference_to_parameter = StructuralTypeId::new(3).unwrap();
    let view_of_parameter = StructuralTypeId::new(4).unwrap();
    let array_of_parameter = StructuralTypeId::new(5).unwrap();
    let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let types = [
        declaration(parameter, StructuralTypeShape::TypeParameter),
        declaration(u64_ty, StructuralTypeShape::PrimitiveScalar(u64_scalar)),
        declaration(
            reference_to_parameter,
            StructuralTypeShape::Reference {
                referent: parameter,
                access: StructuralAccess::SharedBorrow,
            },
        ),
        declaration(
            view_of_parameter,
            StructuralTypeShape::ElementView {
                element: parameter,
                access: Some(StructuralAccess::SharedBorrow),
            },
        ),
        declaration(
            array_of_parameter,
            StructuralTypeShape::FixedArray {
                element: parameter,
                length: 4.into(),
            },
        ),
    ];
    assert!(crate::layout_is_symbolic(&types, parameter));
    assert!(crate::layout_is_symbolic(&types, array_of_parameter));
    assert!(!crate::layout_is_symbolic(&types, u64_ty));
    assert!(!crate::layout_is_symbolic(&types, reference_to_parameter));
    assert!(!crate::layout_is_symbolic(&types, view_of_parameter));
}
#[test]
fn a_runtime_borrow_selects_the_array_elements_declared_scalar() {
    let array = StructuralTypeId::new(1).unwrap();
    let first = StructuralTypeId::new(2).unwrap();
    let second = StructuralTypeId::new(3).unwrap();
    let int = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let scalar = ScalarType::Integer(int);
    let mut types = [
        declaration(
            array,
            StructuralTypeShape::FixedArray {
                element: first,
                length: terminal_psi::ArrayExtent::Literal(2),
            },
        ),
        declaration(first, StructuralTypeShape::PrimitiveScalar(scalar)),
        declaration(second, StructuralTypeShape::PrimitiveScalar(scalar)),
    ];
    let index = ScalarReadProjection::Index(Box::new(ScalarTerm::value(
        semantic_vocabulary::ValueId::new(1).unwrap(),
        scalar,
    )));
    let path = [index];
    assert_eq!(
        indexed_borrowed_scalar_declaration(types.iter(), array, &path),
        Some(first)
    );
    types[0].shape = StructuralTypeShape::FixedArray {
        element: second,
        length: terminal_psi::ArrayExtent::Literal(2),
    };
    assert_eq!(
        indexed_borrowed_scalar_declaration(types.iter(), array, &path),
        Some(second)
    );
    assert_eq!(
        indexed_borrowed_scalar_declaration(
            types.iter(),
            array,
            &[ScalarReadProjection::Alignment]
        ),
        None
    );
}

#[test]
fn inline_alignment_follows_all_forwarding_places_and_stops_on_cycles() {
    use semantic_vocabulary::StructuralPlaceKind;
    use terminal_psi::{
        Block, MachineContract, OperationResult, RegisterTargetApplicability, StructuralArgument,
        StructuralOperationResult, StructuralPlaceDeclaration, TerminalMachine, Terminator,
    };

    fn id<T: arena::NumericId>(raw: u64) -> T {
        T::new(raw).unwrap()
    }

    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let ty = declaration(id(1), StructuralTypeShape::PrimitiveScalar(scalar));
    let mut block = Block::plain(
        id(1),
        vec![],
        Terminator::ReturnUnit {
            edge: id(1),
            cleanup_actions: vec![].into(),
        },
    );
    let forward = |source| OperationKind::MoveStructuralValue {
        source: StructuralArgument {
            place: id(source),
            path: vec![].into(),
            access: StructuralAccess::Owned,
        },
    };
    let mut structural_places = Vec::new();
    for n in 1..=40 {
        structural_places.push(StructuralPlaceDeclaration {
            id: id(n),
            kind: StructuralPlaceKind::OperationResult {
                producer: id(n),
                structural_type: ty.id,
            },
        });
        block.operations.push(Operation::unsuspended(
            id(n),
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: id(n),
                structural_type: ty.id,
                multiplicity: ty.multiplicity,
                qualifications: vec![].into(),
                projected_qualifications: vec![].into(),
                additional_input_qualifications: vec![].into(),
                qualification_establishments: vec![].into(),
                claims: vec![].into(),
            })),
            if n == 1 {
                OperationKind::EstablishStructuralLocal {}
            } else {
                forward(n - 1)
            },
        ));
    }
    let mut machine = TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: id(1),
        attachment: None,
        ranked_scc: None,
        structural_places: structural_places.into(),
        call_formations: vec![].into(),
        block_entry_claims: vec![].into(),
        loan_completions: vec![].into(),
        content_identity_reshuffles: vec![].into(),
        content_partition_compositions: vec![].into(),
        entry: id(1),
        blocks: vec![block].into(),
        contract: MachineContract::empty(id(1)),
    };
    let types = [ty];
    assert_eq!(
        known_storage_alignment(&types, &machine, id(40), &[]),
        Some(8)
    );
    assert_eq!(
        storage_alignment_bounds(&types, &machine, id(40), &[]),
        (8, Some(8))
    );
    machine.blocks[0].operations[0].kind = forward(40);
    assert_eq!(known_storage_alignment(&types, &machine, id(40), &[]), None);
    assert_eq!(
        storage_alignment_bounds(&types, &machine, id(40), &[]),
        (1, Some(8))
    );
}
