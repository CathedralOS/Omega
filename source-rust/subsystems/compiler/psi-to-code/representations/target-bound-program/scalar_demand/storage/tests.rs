// Unit tests for checked-borrow projection trimming and non-inline borrow transport in `storage`.

use super::*;
use semantic_vocabulary::StructuralTypeId;

#[test]
fn only_the_checked_borrow_stops_at_its_stored_reference() {
    use terminal_psi::{OperationProjection, StructuralArgument, StructuralPathSegment};

    fn projected<'a>(
        projection: OperationProjection<'a>,
        argument: &StructuralArgument,
        has_receipt: bool,
    ) -> OperationProjection<'a> {
        let terminal_psi::StructuralStorageUse::Projection(actual) =
            call_argument_storage(projection.into(), std::slice::from_ref(argument), |index| {
                index == 0 && has_receipt
            })
        else {
            panic!("a call argument must retain its reference carrier");
        };
        actual
    }

    let place = semantic_vocabulary::PlaceId::new(1).unwrap();
    let path = [
        StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(0)),
        StructuralPathSegment::Referent,
    ];
    let projection = OperationProjection {
        root: place,
        path: &path,
        field: None,
    };
    let stored = OperationProjection {
        path: &path[..1],
        ..projection
    };
    let argument = StructuralArgument {
        place,
        path: path.to_vec().into(),
        access: StructuralAccess::MutableBorrow,
    };
    assert_eq!(projected(projection, &argument, true), stored);
    assert_eq!(projected(projection, &argument, false), projection);

    let field = OperationProjection {
        field: semantic_vocabulary::StructuralFieldId::new(2),
        ..projection
    };
    assert_eq!(projected(field, &argument, true), field);
    let owned = StructuralArgument {
        access: StructuralAccess::Owned,
        ..argument
    };
    assert_eq!(projected(projection, &owned, true), projection);
}

#[test]
fn opaque_and_slice_borrows_leave_pointee_storage_out_of_formal_demand() {
    let slice = StructuralTypeShape::ElementView {
        element: StructuralTypeId::new(1).unwrap(),
        access: None,
    };
    for shape in [StructuralTypeShape::Opaque, slice] {
        for access in [
            StructuralAccess::SharedBorrow,
            StructuralAccess::MutableBorrow,
            StructuralAccess::WriteOnlyBorrow,
        ] {
            assert!(transports_borrow_without_inline_storage(&shape, access));
        }
        assert!(!transports_borrow_without_inline_storage(
            &shape,
            StructuralAccess::Owned
        ));
    }
}

#[test]
fn oversized_storage_identifies_the_declared_type_or_its_generated_name() {
    use terminal_psi::{StructuralMultiplicity, StructuralTypeDeclaration, TerminalIdentityIndex};

    let identities = terminal_psi::TerminalIdentityTable::from(vec![
        String::new(),
        "generated".into(),
        "source/compile.omg::Workspace".into(),
    ]);
    let id = StructuralTypeId::new(2426).unwrap();
    let mut row = StructuralTypeDeclaration {
        id,
        identity: TerminalIdentityIndex(1),
        declaration_identity: TerminalIdentityIndex(2),
        quotient_carrier: None,
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::Opaque,
        scalar_restriction: None,
        requires: Vec::new(),
    };
    let error = TerminalLayoutError::StructuralTypeTooLarge(id);
    let plain = format!("native storage extent demand: {error:?}");
    let describe = |row: &StructuralTypeDeclaration| {
        storage_extent_error(error, &identities, std::slice::from_ref(row))
    };
    assert_eq!(
        describe(&row),
        format!("{plain} for \"source/compile.omg::Workspace\"")
    );
    row.declaration_identity = TerminalIdentityIndex::ABSENT;
    assert_eq!(describe(&row), format!("{plain} for \"generated\""));
    row.identity = TerminalIdentityIndex(u32::MAX);
    assert_eq!(describe(&row), plain);
    assert_eq!(storage_extent_error(error, &identities, &[]), plain);
}
