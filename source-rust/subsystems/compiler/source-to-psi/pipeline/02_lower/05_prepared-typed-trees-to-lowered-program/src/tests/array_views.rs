use super::*;
use crate::body::{Borrowed, BorrowedReferent, Regions};
use language_core::ReferenceAccess;
use terminal_psi::{ArrayExtent, ByteSequenceCarrier, ElementViewRegion};

pub(super) fn array_types(access: StructuralAccess) -> IdTable<StructuralTypeId, RecordType> {
    let mut records = IdTable::default();
    let mut add = |identity: &str, copyable, shape| {
        records.push(RecordType {
            multiplicity: if copyable {
                terminal_psi::StructuralMultiplicity::Unrestricted
            } else {
                terminal_psi::StructuralMultiplicity::Affine
            },
            cleanup: None,
            identity: identity.to_owned(),
            shape,
            requires: Vec::new(),
            authored_layout: None,
            has_erased_lifetimes: false,
            erased: Vec::new(),
        });
    };
    add(
        "u8",
        true,
        crate::StorageShape::PrimitiveScalar {
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap()),
            qualification: Qualification::NONE,
        },
    );
    add(
        "[u8;3]",
        true,
        crate::StorageShape::FixedArray {
            element: id(1),
            qualification: Qualification::NONE,
            length: ArrayExtent::Literal(3),
        },
    );
    add(
        "byte view",
        access == StructuralAccess::SharedBorrow,
        crate::StorageShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
            access: Some(access),
        }),
    );
    records
}

#[test]
fn explicit_array_views_retain_backing_and_a_separate_loan() {
    for (access, structural) in [
        (ReferenceAccess::Shared, StructuralAccess::SharedBorrow),
        (ReferenceAccess::Mutable, StructuralAccess::MutableBorrow),
    ] {
        let array = ValueType::record(id(2));
        let view = ValueType::record(id(3));
        let formation = of_type(
            ExpressionKind::CollectionView {
                base: Box::new(of_type(ExpressionKind::Slot(0), array)),
                access,
                element: id(1),
                contract: None,
            },
            view,
        );
        // Shared formation is bound to a local; exclusive formation is a
        // fresh call actual. Both retain the original array operand.
        let (slots, statements, actual) = if access == ReferenceAccess::Shared {
            (
                vec![array, view],
                vec![bind(1, formation)],
                of_type(ExpressionKind::Slot(1), view),
            )
        } else {
            (vec![array], Vec::new(), formation)
        };
        let argument = of_type(
            ExpressionKind::Borrow {
                access,
                place: Box::new(actual),
                home: None,
                window: None,
            },
            view,
        );
        let mut statements = statements;
        statements.push(Statement::discard(call(2, vec![argument], None)));
        statements.push(Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Unit,
            source: nowhere(),
        });
        let mut signatures = IdTable::default();
        signatures.push(shaped(vec![array], None));
        let mut callee = shaped(vec![view], None);
        callee.borrowed.push(Borrowed {
            proof_fields: Vec::new(),
            position: 0,
            access,
            referent: BorrowedReferent::Slice,
            regions: Regions::NONE,
            home: None,
        });
        signatures.push(callee);
        let mut outcomes = IdTable::default();
        outcomes.push(returns_normally());
        outcomes.push(returns_normally());
        let lowered = lower_records(
            Body {
                assembly_target_requirement: Default::default(),
                slots,
                statements,
            },
            &signatures,
            &outcomes,
            &array_types(structural),
        )
        .unwrap();
        assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
        let operation = lowered
            .machine
            .blocks
            .iter()
            .flat_map(|block| &block.operations)
            .find(|operation| {
                matches!(
                    operation.kind,
                    OperationKind::EstablishElementView { .. }
                        | OperationKind::EstablishMutableElementView { .. }
                )
            })
            .unwrap();
        let (destination, source, element, region) = match &operation.kind {
            OperationKind::EstablishElementView {
                destination,
                source,
                element,
                region,
            } => {
                assert_eq!(access, ReferenceAccess::Shared);
                (*destination, source, *element, *region)
            }
            OperationKind::EstablishMutableElementView {
                destination,
                source,
                element,
                region,
            } => {
                assert_eq!(access, ReferenceAccess::Mutable);
                (*destination, source, *element, *region)
            }
            _ => unreachable!(),
        };
        assert_eq!(destination, produced(operation));
        assert_eq!(source.access, structural);
        assert!(source.path.is_empty());
        assert_eq!(element, id(1));
        assert_eq!(region, ElementViewRegion::WholeCollection);
        let captured = *lowered.tables.roots.get(source.place).unwrap();
        assert!(obligations(&lowered.tables).iter().any(|obligation|
            matches!(obligation, ObligationKind::Loan { captured: exact, access: loan_access, .. }
                if *exact == captured && *loan_access == access)));
    }
}

// `@items[1..3]` over a fixed `[u8; 3]` is the window of the whole-array
// loan: the subslice measures that exact loan and carries its own endpoint
// obligation, rather than trusting the authored endpoints.
#[test]
fn direct_array_windows_check_endpoints_against_the_whole_loan() {
    let array = ValueType::record(id(2));
    let view = ValueType::record(id(3));
    let count = ValueType::plain(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
    ));
    let endpoint = |value| {
        Box::new(of_type(
            ExpressionKind::Integer(IntegerValue::Unsigned(value)),
            count,
        ))
    };
    let whole = of_type(
        ExpressionKind::CollectionView {
            base: Box::new(of_type(ExpressionKind::Slot(0), array)),
            access: ReferenceAccess::Shared,
            element: id(1),
            contract: None,
        },
        view,
    );
    let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let u64_scalar = ScalarType::Integer(u64_ty);
    let range_contract = crate::body::CollectionContract {
        primitive: language_core::sealed_intrinsics::CollectionPrimitive::Range,
        requires: vec![Proposition::Conjunction(vec![
            Proposition::LessOrEqual(
                ScalarTerm::value(ValueId::new(1).unwrap(), u64_scalar),
                ScalarTerm::value(ValueId::new(2).unwrap(), u64_scalar),
            ),
            Proposition::LessOrEqual(
                ScalarTerm::value(ValueId::new(2).unwrap(), u64_scalar),
                ScalarTerm::ViewExtent {
                    root: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    path: Vec::new(),
                    scalar_type: u64_ty,
                },
            ),
        ])],
        ensures: Vec::new(),
        extent: None,
    };
    let window = of_type(
        ExpressionKind::CollectionSubslice {
            base: Box::new(whole),
            start: Some(endpoint(1)),
            end: Some(endpoint(3)),
            contract: Box::new(range_contract),
        },
        view,
    );
    let statements = vec![
        bind(1, window),
        Statement::Arm {
            guard: ArmGuard::Always,
            target: Target::Unit,
            source: nowhere(),
        },
    ];
    let mut signatures = IdTable::default();
    signatures.push(shaped(vec![array], None));
    let mut outcomes = IdTable::default();
    outcomes.push(returns_normally());
    let lowered = lower_records(
        Body {
            assembly_target_requirement: Default::default(),
            slots: vec![array, view],
            statements,
        },
        &signatures,
        &outcomes,
        &array_types(StructuralAccess::SharedBorrow),
    )
    .unwrap();
    assert_module_and_tables_agree(&lowered.machine, &lowered.tables);
    let operations: Vec<_> = lowered
        .machine
        .blocks
        .iter()
        .flat_map(|block| &block.operations)
        .collect();
    let loan = operations
        .iter()
        .find(|operation| {
            matches!(
                operation.kind,
                OperationKind::EstablishElementView {
                    region: ElementViewRegion::WholeCollection,
                    ..
                }
            )
        })
        .expect("the window borrows the whole array");
    let loaned = produced(loan);
    let measured = operations
        .iter()
        .find_map(|operation| match &operation.kind {
            OperationKind::ByteSequenceLength { source } => Some(source.place),
            _ => None,
        })
        .expect("the window measures its loan");
    let (source, obligation) = operations
        .iter()
        .find_map(|operation| match &operation.kind {
            OperationKind::ByteSequenceSubslice {
                source, obligation, ..
            } => Some((source.place, *obligation)),
            _ => None,
        })
        .expect("the window is a checked subslice");
    assert_eq!(measured, loaned);
    assert_eq!(source, loaned);
    assert!(matches!(
        lowered
            .tables
            .obligations
            .get(obligation)
            .map(|row| row.kind),
        Some(ObligationKind::CollectionRequirement { .. })
    ));
}
