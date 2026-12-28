// We test `call_source` borrow/projection behavior and `AbstractCallTarget`
// canonical byte distinctness across direct and callable targets.

use super::AbstractCallTarget;
use semantic_vocabulary::{CallableContractId, MachineId, ValueId};

#[test]
fn call_source_borrows_only_unchanged_arguments_and_requires_a_declared_formal() {
    use super::call_source;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use std::borrow::Cow;
    use terminal_psi::{
        StructuralAccess, StructuralArgument, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralPathSegment,
    };

    let place = |id| PlaceId::new(id).unwrap();
    let parameters = [StructuralParameterDeclaration {
        place: place(10),
        position: 0,
        structural_type: StructuralTypeId::new(1).unwrap(),
        access: StructuralAccess::SharedBorrow,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }];
    let arguments = [StructuralArgument {
        place: place(100),
        path: vec![StructuralPathSegment::Referent].into(),
        access: StructuralAccess::MutableBorrow,
    }];
    let mut formal = StructuralArgument {
        place: place(10),
        path: Vec::new().into(),
        access: StructuralAccess::MutableBorrow,
    };
    assert!(call_source(&[], &arguments, &formal).is_none());
    assert!(call_source(&parameters, &[], &formal).is_none());
    let Some(Cow::Borrowed(source)) = call_source(&parameters, &arguments, &formal) else {
        panic!("unchanged argument should stay borrowed")
    };
    assert!(std::ptr::eq(source, &arguments[0]));

    formal.access = StructuralAccess::SharedBorrow;
    let shared = call_source(&parameters, &arguments, &formal).unwrap();
    assert_eq!(shared.access, StructuralAccess::SharedBorrow);
    assert_eq!(shared.path, arguments[0].path);
    assert_eq!(arguments[0].access, StructuralAccess::MutableBorrow);

    formal.path.push(StructuralPathSegment::FixedIndex(7));
    let projected = call_source(&parameters, &arguments, &formal).unwrap();
    assert_eq!(projected.place, place(100));
    assert_eq!(projected.access, formal.access);
    assert_eq!(
        projected.path,
        [
            StructuralPathSegment::Referent,
            StructuralPathSegment::FixedIndex(7)
        ]
    );
}

#[test]
fn callable_target_identity_keeps_code_and_contract() {
    let callee = ValueId::new(1).unwrap();
    let contract = CallableContractId::new(1).unwrap();
    let callable = AbstractCallTarget::Callable { callee, contract };
    let direct = AbstractCallTarget::Machine(MachineId::new(1).unwrap());
    assert_ne!(callable.canonical_bytes(), direct.canonical_bytes());
    assert_ne!(
        callable.canonical_bytes(),
        AbstractCallTarget::Callable {
            callee: ValueId::new(2).unwrap(),
            contract,
        }
        .canonical_bytes()
    );
    assert_ne!(
        callable.canonical_bytes(),
        AbstractCallTarget::Callable {
            callee,
            contract: CallableContractId::new(2).unwrap(),
        }
        .canonical_bytes()
    );
}
