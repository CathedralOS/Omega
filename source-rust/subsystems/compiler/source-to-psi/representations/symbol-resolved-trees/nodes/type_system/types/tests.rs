use super::{
    FixedArrayLength, FixedArrayTypeReference, FixedArrayTypeReferenceStorage,
    GenericTypeReference, GenericTypeReferenceStorage, ReceivingApplication, TypeConstraint,
    TypeReference, TypeReferenceArena, TypeReferenceNode, TypeReferenceTable,
};
use crate::source_resolved::expression::ExpressionTable;
use crate::source_resolved::name::DiagnosticName;
use arena::Arena;
use symbols::SymbolHandle;

#[test]
fn type_reference_table_stores_nested_typed_references_as_handles() {
    let mut source_arguments = Arena::<TypeReference>::new();
    let fixed_array_element = source_arguments.append(TypeReference::Named {
        supplied_operand_owner: Default::default(),
        symbol: SymbolHandle::invalid(),
        name: DiagnosticName::generated("u8"),
    });
    let arguments = source_arguments.insert_many([
        TypeReference::Named {
            supplied_operand_owner: Default::default(),
            symbol: SymbolHandle::invalid(),
            name: DiagnosticName::generated("usize"),
        },
        TypeReference::FixedArray(FixedArrayTypeReference {
            storage: FixedArrayTypeReferenceStorage {
                supplied_operand_owner: Default::default(),
                element_type: fixed_array_element,
                length: FixedArrayLength::Literal(16),
            },
        }),
    ]);
    let type_reference = TypeReference::Generic(GenericTypeReference {
        storage: GenericTypeReferenceStorage {
            supplied_operand_owner: Default::default(),
            base_symbol: SymbolHandle::invalid(),
            base_name: DiagnosticName::generated("Result"),
            lifetime_arguments: Vec::new(),
            arguments,
            ..Default::default()
        },
    });

    let source_constraints = Arena::<TypeConstraint>::new();
    let source_expressions = ExpressionTable::new();
    let mut expressions = ExpressionTable::new();
    let mut types = TypeReferenceTable::new();
    let root = types.insert_tree(
        &type_reference,
        &mut expressions,
        &source_arguments,
        &source_constraints,
        &source_expressions,
    );

    assert_eq!(types.type_reference_count(), 4);
    let TypeReferenceNode::Generic { arguments, .. } = types.type_reference(root) else {
        panic!("root type reference should be generic");
    };

    assert_eq!(arguments.count(), 2);
}

#[test]
fn type_storage_clone_and_record_keep_receiving_records_and_lifetime_arguments() {
    let mut storage = TypeReferenceArena::default();
    let arguments = storage.insert_many([TypeReference::Unit]);
    let selected = SymbolHandle::from_arena_index(3);
    let receiving = storage.receiving_applications.insert(ReceivingApplication {
        selected,
        name: DiagnosticName::generated("Indexed"),
        arguments,
        ..Default::default()
    });
    let root = storage.insert(TypeReference::Generic(GenericTypeReference {
        storage: GenericTypeReferenceStorage {
            base_symbol: selected,
            base_name: DiagnosticName::generated("Indexed"),
            lifetime_arguments: vec![DiagnosticName::generated("'buffer")],
            arguments,
            receiving_application: receiving,
            ..Default::default()
        },
    }));
    let cloned = storage.clone();
    let mut other_occurrence = storage.get(root).clone();
    let other_receiving = storage
        .receiving_applications
        .insert(storage.receiving_applications.get(receiving).clone());
    if let TypeReference::Generic(application) = &mut other_occurrence {
        application.receiving_application = other_receiving;
    }
    assert_ne!(&other_occurrence, storage.get(root));
    let semantic_graph = |reference: &TypeReference| {
        let mut types = TypeReferenceTable::new();
        let expressions = ExpressionTable::new();
        let root = types.insert_tree(
            reference,
            &mut ExpressionTable::new(),
            &storage,
            &Arena::new(),
            &expressions,
        );
        record_storage::encode(&(types, root), record_storage::RecordLimits::default()).unwrap()
    };
    assert_eq!(
        semantic_graph(storage.get(root)),
        semantic_graph(&other_occurrence)
    );
    let bytes = record_storage::encode(
        &(storage.clone(), root),
        record_storage::RecordLimits::default(),
    )
    .unwrap();
    let (restored, restored_root): (TypeReferenceArena, arena::Handle<TypeReference>) =
        record_storage::decode(&bytes, record_storage::RecordLimits::default()).unwrap();
    for (owner, root) in [(&cloned, root), (&restored, restored_root)] {
        let TypeReference::Generic(application) = owner.get(root) else {
            panic!("generic application survives storage transport");
        };
        let receipt = owner
            .receiving_applications
            .get(application.receiving_application);
        assert_eq!(receipt.selected, selected);
        assert_eq!(receipt.arguments, application.arguments);
        assert_eq!(
            owner.span(receipt.arguments).unwrap(),
            &[TypeReference::Unit]
        );
        assert_eq!(
            application.lifetime_arguments,
            vec![DiagnosticName::generated("'buffer")]
        );
    }
    storage.receiving_applications.free(receiving);
    assert!(cloned.receiving_applications.is_valid(receiving));
}
