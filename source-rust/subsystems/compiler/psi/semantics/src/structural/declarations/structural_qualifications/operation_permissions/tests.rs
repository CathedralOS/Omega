// Unit tests for operation permissions flat maps, atomic checks, and governed scalar discovery.

use super::FlatMap;

#[test]
fn permission_answers_keep_their_keys_when_the_index_takes_over() {
    let mut answers = FlatMap::default();
    for key in 0..16 {
        answers.insert(key * 2, Some(key));
    }
    assert!(!answers.rows.is_promoted());
    for key in 16..128 {
        answers.insert(key * 2, Some(key));
    }
    assert!(answers.rows.is_promoted());
    // Insert into every gap in reverse order. None is a pending
    // judgment, distinct from an absent key or a completed answer.
    for key in (0..128).rev() {
        answers.insert(key * 2 + 1, None);
    }
    assert_eq!(answers.rows.len(), 256);
    for key in 0..128 {
        assert_eq!(answers.get(&(key * 2)), Some(&Some(key)));
        assert_eq!(answers.get(&(key * 2 + 1)), Some(&None));
        answers.insert(key * 2 + 1, Some(key + 128));
    }
    for key in 0..128 {
        assert_eq!(answers.get(&(key * 2 + 1)), Some(&Some(key + 128)));
    }
    assert_eq!(answers.get(&256), None);
    answers.clear();
    assert_eq!(answers.get(&1), None);
    answers.insert(1, None);
    assert_eq!(answers.get(&1), Some(&None));
}

#[test]
fn flat_map_preserves_sorted_lookup_overwrite_and_clear() {
    let mut map: FlatMap<u32, Option<bool>> = FlatMap::default();
    assert_eq!(map.get(&5), None);

    // Tail-push fast path (strictly ascending) + out-of-order insert + overwrite.
    map.insert(2, None);
    map.insert(7, Some(false));
    map.insert(4, Some(true));
    map.insert(2, Some(true));
    map.insert(1, None);

    assert_eq!(map.get(&1), Some(&None));
    assert_eq!(map.get(&2), Some(&Some(true)));
    assert_eq!(map.get(&4), Some(&Some(true)));
    assert_eq!(map.get(&7), Some(&Some(false)));
    assert_eq!(map.get(&3), None);

    map.clear();
    assert_eq!(map.get(&2), None);
}

#[test]
fn atomic_permissions_permit_matches_each_operation() {
    use access_vocabulary::{AtomicAccessOperation, AtomicPermissions};
    use language_core::atomic::MemoryOrdering;

    let empty = AtomicPermissions::default();
    assert!(!super::atomic_permissions_permit(
        empty,
        AtomicAccessOperation::Load(MemoryOrdering::NoOrdering)
    ));
    assert!(!super::atomic_permissions_permit(
        empty,
        AtomicAccessOperation::Store(MemoryOrdering::Publish)
    ));

    let load_and_compare_exchange = AtomicPermissions {
        load: true,
        compare_exchange: true,
        ..Default::default()
    };
    assert!(super::atomic_permissions_permit(
        load_and_compare_exchange,
        AtomicAccessOperation::Load(MemoryOrdering::Receive)
    ));
    assert!(super::atomic_permissions_permit(
        load_and_compare_exchange,
        AtomicAccessOperation::CompareExchange {
            success: MemoryOrdering::ReceivePublish,
            failure: MemoryOrdering::Receive,
        }
    ));
    assert!(!super::atomic_permissions_permit(
        load_and_compare_exchange,
        AtomicAccessOperation::Store(MemoryOrdering::Publish)
    ));
    assert!(!super::atomic_permissions_permit(
        load_and_compare_exchange,
        AtomicAccessOperation::FetchAdd(MemoryOrdering::NoOrdering)
    ));
}

#[test]
fn governed_scalar_discovery_walks_target_sums_and_atomic_cells() {
    use language_core::BindingRelevance;
    use semantic_vocabulary::{
        DomainSemanticId, MachineId, QualifiedScalarType, ScalarDomainId, ScalarQualificationSetId,
        ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        LayoutApplicationId, ScalarDomainDeclaration, ScalarFieldQualification,
        ScalarPrimitiveQualification, ScalarQualificationSet, StructuralCaseDeclaration,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralSumStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex, TerminalModule,
    };

    let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
    let governed_domain = ScalarDomainId::new(1).unwrap();
    let ungoverned_domain = ScalarDomainId::new(2).unwrap();
    let governed_set = ScalarQualificationSetId::new(1);
    let ungoverned_set = ScalarQualificationSetId::new(2);
    let policy = super::qualification_benchmark::scalar_policy();
    module.types.scalar_qualifications.domains.extend([
        ScalarDomainDeclaration {
            id: governed_domain,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            carrier: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            predicate: None,
            establishment_routes: None,
            required_memberships: None,
            access_policy: Some(policy),
        },
        ScalarDomainDeclaration {
            id: ungoverned_domain,
            semantic_domain: DomainSemanticId::new(2).unwrap(),
            identity: TerminalIdentityIndex(2),
            carrier: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            predicate: None,
            establishment_routes: None,
            required_memberships: None,
            access_policy: None,
        },
    ]);
    module.types.scalar_qualifications.sets.extend([
        ScalarQualificationSet {
            id: governed_set,
            domains: vec![governed_domain],
        },
        ScalarQualificationSet {
            id: ungoverned_set,
            domains: vec![ungoverned_domain],
        },
    ]);

    let atomic_id = StructuralTypeId::new(1).unwrap();
    let shared_field_sum_id = StructuralTypeId::new(2).unwrap();
    let case_field_sum_id = StructuralTypeId::new(3).unwrap();
    let nested_atomic_sum_id = StructuralTypeId::new(4).unwrap();
    let erased_and_ungoverned_sum_id = StructuralTypeId::new(5).unwrap();

    let shared_field_id = StructuralFieldId::new(10).unwrap();
    let case_field_id = StructuralFieldId::new(11).unwrap();
    let erased_field_id = StructuralFieldId::new(12).unwrap();
    let ungoverned_field_id = StructuralFieldId::new(13).unwrap();
    let nested_field_id = StructuralFieldId::new(14).unwrap();

    let make_field = |id, relevance, field_type| StructuralFieldDeclaration {
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        declaration_identity: Default::default(),
        inline_carrier: None,
        relevance,
        storage: None,
        field_type,
    };
    let make_type = |id: StructuralTypeId, shape| StructuralTypeDeclaration {
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape,
    };

    module.types.structural_types.extend([
        make_type(
            atomic_id,
            StructuralTypeShape::AtomicCell(
                StructuralFieldType::Atomic(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ))
                .atomic_cell_type()
                .unwrap(),
            ),
        ),
        make_type(
            shared_field_sum_id,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: vec![make_field(
                    shared_field_id,
                    BindingRelevance::Relevant,
                    StructuralFieldType::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                )],
                cases: Vec::new(),
            },
        ),
        make_type(
            case_field_sum_id,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: Vec::new(),
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(100),
                    fields: vec![make_field(
                        case_field_id,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        )),
                    )],
                }],
            },
        ),
        make_type(
            nested_atomic_sum_id,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: Vec::new(),
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(2).unwrap(),
                    identity: TerminalIdentityIndex(101),
                    fields: vec![make_field(
                        nested_field_id,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Structural(atomic_id),
                    )],
                }],
            },
        ),
        make_type(
            erased_and_ungoverned_sum_id,
            StructuralTypeShape::TargetSum {
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                fields: vec![make_field(
                    erased_field_id,
                    BindingRelevance::Erased,
                    StructuralFieldType::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                )],
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(3).unwrap(),
                    identity: TerminalIdentityIndex(102),
                    fields: vec![make_field(
                        ungoverned_field_id,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        )),
                    )],
                }],
            },
        ),
    ]);
    module
        .types
        .scalar_qualifications
        .primitives
        .push(ScalarPrimitiveQualification {
            structural_type: atomic_id,
            value_type: QualifiedScalarType {
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                qualifications: governed_set,
                secrecy: Default::default(),
            },
        });
    for (field, qualifications) in [
        (shared_field_id, governed_set),
        (case_field_id, governed_set),
        (erased_field_id, governed_set),
        (ungoverned_field_id, ungoverned_set),
    ] {
        module
            .types
            .scalar_qualifications
            .fields
            .push(ScalarFieldQualification {
                field,
                value_type: QualifiedScalarType {
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    qualifications,
                    secrecy: Default::default(),
                },
            });
    }

    let types =
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types);
    let governed = super::GovernedScalars::new(&module);
    for governed_type in [
        atomic_id,
        shared_field_sum_id,
        case_field_sum_id,
        nested_atomic_sum_id,
    ] {
        assert!(governed.contains(governed_type));
        let mut requirements = Vec::new();
        super::collect_governed_scalar_requirements(
            &module,
            &types,
            governed_type,
            &mut requirements,
        );
        assert!(requirements == [super::PolicyRequirement::Scalar(governed_domain)]);
    }

    assert!(!governed.contains(erased_and_ungoverned_sum_id));
    let mut requirements = Vec::new();
    super::collect_governed_scalar_requirements(
        &module,
        &types,
        erased_and_ungoverned_sum_id,
        &mut requirements,
    );
    assert!(requirements.is_empty());

    // A cycle with a scalar exit is governed from either entry.
    // An isolated cycle and an absent declaration supply no scalar rule.
    let record = StructuralTypeId::new(91).unwrap();
    let reference = StructuralTypeId::new(123).unwrap();
    let isolated = StructuralTypeId::new(200).unwrap();
    let borrow = |referent| StructuralTypeShape::Reference {
        referent,
        access: terminal_psi::StructuralAccess::SharedBorrow,
    };
    module.types.structural_types.extend([
        make_type(
            record,
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::Packed,
                fields: [reference, atomic_id]
                    .into_iter()
                    .enumerate()
                    .map(|(index, nested)| {
                        make_field(
                            StructuralFieldId::new(20 + index as u64).unwrap(),
                            BindingRelevance::Relevant,
                            StructuralFieldType::Structural(nested),
                        )
                    })
                    .collect(),
            },
        ),
        make_type(reference, borrow(record)),
        make_type(isolated, borrow(isolated)),
    ]);
    let governed = super::GovernedScalars::new(&module);
    assert!(governed.contains(reference));
    assert!(governed.contains(record));
    assert!(!governed.contains(isolated));
    assert!(!governed.contains(StructuralTypeId::new(99).unwrap()));

    module.types.scalar_qualifications.primitives.clear();
    let governed = super::GovernedScalars::new(&module);
    assert!(!governed.contains(record));
    assert!(!governed.contains(reference));
}
