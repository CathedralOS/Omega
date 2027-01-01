use super::*;
use terminal_psi::{BindingRelevance, StructuralFieldDeclaration, StructuralFieldType};

#[test]
fn partition_return_requires_the_exact_sparse_field() {
    let origin = PlaceId::new(1).unwrap();
    let child_type = StructuralTypeId::new(2).unwrap();
    let field = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(100_000).unwrap(),
        identity: Default::default(),
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(child_type),
        storage: None,
    };
    let child = Slot::Record(Record {
        ty: child_type,
        fields: Fields::Stored(origin, Vec::new()),
    });
    let mut initialized = Rows::default();
    initialized.initialize(field.id, child.clone()).unwrap();
    assert_eq!(initialized.len(), 1);
    let returned = Record {
        ty: StructuralTypeId::new(1).unwrap(),
        fields: Fields::Built(PlaceId::new(2).unwrap(), Rc::new(initialized.clone())),
    };
    assert!(
        matches!(returned.field_slot(&field), Ok(Slot::Record(record)) if record.key() == Some((origin, Vec::new())))
    );
    let absent = StructuralFieldDeclaration {
        id: StructuralFieldId::new(1).unwrap(),
        ..field
    };
    assert!(returned.field_slot(&absent).is_err());
    assert_eq!(
        initialized.initialize(field.id, child),
        Err("partition field is initialized twice")
    );
    assert_eq!(initialized.len(), 1);
}
