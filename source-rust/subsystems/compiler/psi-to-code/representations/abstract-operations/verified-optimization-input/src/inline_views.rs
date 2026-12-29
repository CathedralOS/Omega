//! Classify views stored in the returned value itself.
use terminal_semantics::descriptor_results::DescriptorSlotKind;
pub(super) fn has_inline_views(
    types: &abstract_operations::StructuralTypeCatalog,
    index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    result: &terminal_psi::StructuralOperationResult,
) -> Option<bool> {
    use terminal_semantics::descriptor_lifetimes::DescriptorPathSegment;
    use terminal_semantics::descriptor_results::UnknownContentsKind;

    let inventory = DescriptorSlotKind::Views.owned_inventory_indexed(
        index,
        result.place,
        result.structural_type,
    )?;
    // A checked execution owner carries its stack address. Any views retained
    // inside that stack stay there when the caller copies its result record.
    let owners = types.storage_inputs().execution_owners;
    for contents in inventory.unknown_contents {
        let path = contents
            .location
            .path
            .strip_suffix(&[DescriptorPathSegment::UnknownContents])?;
        let value_type = index.descriptor_location_type(result.structural_type, path)?;
        if contents.kind != UnknownContentsKind::Value
            || !owners.iter().any(|home| home.ty() == value_type)
        {
            return None;
        }
    }
    Some(!inventory.slots.is_empty())
}

#[cfg(test)]
#[test]
fn only_a_checked_worker_home_can_hide_views_outside_the_result() {
    use semantic_vocabulary::{PlaceId, StructuralCaseId, StructuralTypeId};
    use terminal_psi::{StructuralCaseDeclaration, StructuralOperationResult};
    fn structural_result(
        place: PlaceId,
        structural_type: StructuralTypeId,
    ) -> StructuralOperationResult {
        StructuralOperationResult {
            place,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        }
    }

    fn sum_type(
        id: u64,
        identity: TerminalIdentityIndex,
        names: &mut TerminalIdentityTableBuilder,
        payload: &[StructuralFieldDeclaration],
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: ty(id),
            identity,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Sum {
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: case_id(1),
                        identity: names.intern("Left"),
                        fields: payload.to_vec(),
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: case_id(2),
                        identity: names.intern("Right"),
                        fields: Vec::new(),
                    },
                ],
            },
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }
    fn place(value: u64) -> PlaceId {
        PlaceId::new(value).unwrap()
    }
    fn ty(value: u64) -> StructuralTypeId {
        StructuralTypeId::new(value).unwrap()
    }

    fn case_id(value: u64) -> StructuralCaseId {
        StructuralCaseId::new(value).unwrap()
    }

    use terminal_psi::{
        ByteSequenceCarrier, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex, TerminalIdentityTableBuilder,
    };
    let owner = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: ty(1),
        identity: TerminalIdentityIndex::ABSENT,
        owns_linear_claim: true,
        multiplicity: StructuralMultiplicity::Linear,
        no_code_affine_cleanup: false,
        nominal_cleanup: None,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        shape: StructuralTypeShape::BorrowingOpaque {
            lifetime_count: std::num::NonZeroU32::MIN,
        },
        scalar_restriction: None,
    };
    let home =
        runtime_abi::ExecutionOwnerHome::for_target(owner.id, target::NativeTarget::linux_x64())
            .unwrap();
    let mut result = structural_result(place(1), ty(2));
    result.multiplicity = StructuralMultiplicity::Affine;
    let mut names = TerminalIdentityTableBuilder::default();
    let view_name = names.intern("backing");
    let mut fields = vec![StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
        identity: names.intern("owner"),
        relevance: language_core::BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(owner.id),
        storage: None,
    }];
    let mut classify = |fields: &[StructuralFieldDeclaration], homes| {
        let identity = names.intern("Result");
        let mut outcome = sum_type(2, identity, &mut names, fields);
        outcome.multiplicity = StructuralMultiplicity::Affine;
        outcome.owns_linear_claim = true;
        let types = abstract_operations::StructuralTypeCatalog::from(vec![owner.clone(), outcome])
            .with_execution_owners(homes);
        let index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(&types);
        has_inline_views(&types, &index, &result)
    };
    assert_eq!(classify(&fields, vec![]), None);
    assert_eq!(classify(&fields, vec![home]), Some(false));
    let mut sibling = fields[0].clone();
    sibling.id = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
    sibling.identity = view_name;
    sibling.field_type =
        StructuralFieldType::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None });
    fields.push(sibling);
    assert_eq!(classify(&fields, vec![home]), Some(true));
}
