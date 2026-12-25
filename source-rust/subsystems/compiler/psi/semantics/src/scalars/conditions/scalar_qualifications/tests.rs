use super::*;
use semantic_vocabulary::{
    DomainSemanticId, IntegerSign, IntegerType, ObligationId, OperationId, PlaceId,
    ScalarQualificationSetId, ScalarType, StructuralTypeId, ValueId,
};
use terminal_psi::{
    Operation, OperationKind, OperationResult, ScalarDomainDeclaration,
    ScalarPrimitiveQualification, ScalarQualificationSet, StructuralAccess, StructuralArgument,
    StructuralMultiplicity, StructuralParameterDeclaration, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityIndex, ValueDeclaration,
};

fn element_view_write_module(written_qualifications: ScalarQualificationSetId) -> TerminalModule {
    let domain = ScalarDomainId::new(1).unwrap();
    let set = ScalarQualificationSetId::new(1);
    let elem_type = StructuralTypeId::new(1).unwrap();
    let view_type = StructuralTypeId::new(2).unwrap();
    let view_place = PlaceId::new(1).unwrap();
    let value_id = ValueId::new(1).unwrap();
    let index_id = ValueId::new(2).unwrap();
    let length_id = ValueId::new(3).unwrap();
    let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let operations = vec![Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::ElementViewWrite {
            destination: StructuralArgument::whole(view_place, StructuralAccess::MutableBorrow),
            path: Vec::new(),
            index: index_id,
            value: value_id,
            length: length_id,
            obligation: ObligationId::new(1).unwrap(),
        },
    )];
    let mut machine = crate::module_analyses::tests::machine(1, operations);
    let entry = machine.id;
    machine.contract.parameters.extend([
        ValueDeclaration {
            id: value_id,
            scalar_type: u64_type,
            qualifications: written_qualifications,
        },
        ValueDeclaration {
            id: index_id,
            scalar_type: u64_type,
            qualifications: ScalarQualificationSetId::ZERO,
        },
        ValueDeclaration {
            id: length_id,
            scalar_type: u64_type,
            qualifications: ScalarQualificationSetId::ZERO,
        },
    ]);
    machine
        .contract
        .structural_parameters
        .push(StructuralParameterDeclaration {
            position: 0,
            place: view_place,
            structural_type: view_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::MutableBorrow,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        });

    let mut module = TerminalModule::for_entry(entry);
    module.machines.push(machine);
    module.types.structural_types.extend([
        StructuralTypeDeclaration {
            id: elem_type,
            identity: TerminalIdentityIndex::ABSENT,
            declaration_identity: TerminalIdentityIndex::ABSENT,
            shape: StructuralTypeShape::PrimitiveScalar(u64_type),
            multiplicity: StructuralMultiplicity::Unrestricted,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            id: view_type,
            identity: TerminalIdentityIndex::ABSENT,
            declaration_identity: TerminalIdentityIndex::ABSENT,
            shape: StructuralTypeShape::ElementView {
                element: elem_type,
                access: Some(StructuralAccess::MutableBorrow),
            },
            multiplicity: StructuralMultiplicity::Unrestricted,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ]);
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let identity = identities.intern("test::Positive");
    module.identities = identities.build();
    let catalog = &mut module.types.scalar_qualifications;
    catalog.domains.push(ScalarDomainDeclaration {
        id: domain,
        semantic_domain: DomainSemanticId::new(1).unwrap(),
        identity,
        carrier: u64_type,
        predicate: None,
        establishment_routes: None,
        required_memberships: None,
        access_policy: None,
    });
    catalog.sets.push(ScalarQualificationSet {
        id: set,
        domains: vec![domain],
    });
    catalog.primitives.push(ScalarPrimitiveQualification {
        structural_type: elem_type,
        value_type: semantic_vocabulary::QualifiedScalarType {
            scalar_type: u64_type,
            qualifications: set,
        },
    });
    module
}

#[test]
fn element_view_write_requires_matching_scalar_domain() {
    let valid = element_view_write_module(ScalarQualificationSetId::new(1));
    validate(&valid).expect("qualified scalar write into qualified element view");

    let invalid = element_view_write_module(ScalarQualificationSetId::ZERO);
    let err = validate(&invalid)
        .expect_err("unqualified scalar write into qualified element view must reject");
    assert!(
        matches!(
            err,
            ScalarQualificationError::MalformedMachine {
                machine,
                detail: "scalar element view write does not preserve its complete declared type",
            } if machine == valid.machines[0].id
        ),
        "unexpected error: {err:?}"
    );
}

#[test]
fn validate_field_types_handles_target_sum_fields_and_rejects_mismatched_carriers() {
    use semantic_vocabulary::{
        DomainSemanticId, IntegerSign, IntegerType, ScalarDomainId, ScalarQualificationSetId,
        ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, LayoutApplicationId, ScalarDomainDeclaration, ScalarFieldQualification,
        ScalarQualificationSet, StructuralCaseDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralMultiplicity, StructuralSumStorage,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex, TerminalModule,
    };

    let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let domain = ScalarDomainId::new(1).unwrap();
    let set = ScalarQualificationSetId::new(1);
    let direct_field = StructuralFieldId::new(1).unwrap();
    let case_field = StructuralFieldId::new(2).unwrap();

    let make_module = |direct_scalar: ScalarType, case_scalar: ScalarType| {
        let mut module = TerminalModule::declarations();
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let domain_name = identities.intern("test::Qualified");
        module.identities = identities.build();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: StructuralTypeId::new(1).unwrap(),
                identity: TerminalIdentityIndex(1),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::TargetSum {
                    storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: direct_field,
                        identity: TerminalIdentityIndex(2),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(direct_scalar),
                        storage: None,
                    }],
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(3),
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: case_field,
                            identity: TerminalIdentityIndex(4),
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Scalar(case_scalar),
                            storage: None,
                        }],
                    }],
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        let catalog = &mut module.types.scalar_qualifications;
        catalog.domains.push(ScalarDomainDeclaration {
            id: domain,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: domain_name,
            carrier: u64_ty,
            predicate: None,
            establishment_routes: None,
            required_memberships: None,
            access_policy: None,
        });
        catalog.sets.push(ScalarQualificationSet {
            id: set,
            domains: vec![domain],
        });
        for field in [direct_field, case_field] {
            catalog.fields.push(ScalarFieldQualification {
                field,
                value_type: semantic_vocabulary::QualifiedScalarType {
                    scalar_type: u64_ty,
                    qualifications: set,
                },
            });
        }
        module
    };

    validate_field_types(&make_module(u64_ty, u64_ty))
        .expect("matching TargetSum direct and case scalar qualifications pass");
    assert!(validate_field_types(&make_module(u32_ty, u64_ty)).is_err());
    assert!(validate_field_types(&make_module(u64_ty, u32_ty)).is_err());
}
