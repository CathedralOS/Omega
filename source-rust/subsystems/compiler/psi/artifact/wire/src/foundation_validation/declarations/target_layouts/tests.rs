// Unit tests for receiving tagged-sum target layout validation in `target_layouts`.

use super::*;
use crate::semantic_module::entry_tests::identity_table;
use semantic_vocabulary::{AuthoredRecordStorage, StructuralCaseId};
use terminal_psi::{
    LayoutApplicationId, StructuralCaseDeclaration, StructuralMultiplicity, StructuralSumStorage,
    StructuralTypeDeclaration, TargetLayoutApplication, TargetLayoutInput,
    TargetLayoutSchemaArgument, TargetSumCase, TargetTaggedLayout,
};

// Number order (#3, #9) differs from declaration order (#9, #3). The
// represented and semantic declarations also have separate case coordinates.
fn tagged_module() -> TerminalModule {
    let cases = |first| {
        (0..2)
            .map(|index| StructuralCaseDeclaration {
                declaration_identity: TerminalIdentityIndex(index + 5),
                id: StructuralCaseId::new(first + u64::from(index)).unwrap(),
                identity: TerminalIdentityIndex(index + 5),
                fields: vec![],
            })
            .collect::<Vec<_>>()
    };
    let id = LayoutApplicationId(1);
    let represented = cases(1);
    let semantic = cases(3);
    let case = |ordinal: usize, number, tag| TargetSumCase {
        record_case: represented[ordinal].id,
        schema_case: semantic[ordinal].id,
        key: number + 10,
        identity: Some(number),
        ordinal: ordinal as u32,
        tag,
        fields: vec![],
        retired_payload_identities: vec![],
    };
    let tagged = TargetTaggedLayout {
        tag_byte_offset: 0,
        tag_byte_size: 1,
        cases: vec![case(1, 3, 7), case(0, 9, 42)],
    };
    let input = TargetLayoutInput {
        target: "linux_x86_64".into(),
        little_endian: true,
        pointer_size: 8,
        pointer_alignment: 8,
        case_tag_size: 4,
        case_tag_alignment: 4,
    };
    let realization = TargetLayoutRealization {
        target: input.target.clone(),
        little_endian: input.little_endian,
        pointer_size: input.pointer_size,
        pointer_alignment: input.pointer_alignment,
        case_tag_size: input.case_tag_size,
        case_tag_alignment: input.case_tag_alignment,
        storage: AuthoredRecordStorage {
            byte_size: 1,
            byte_alignment: 1,
        },
        schema_argument: TargetLayoutSchemaArgument {
            abi_version: 5,
            fields: vec![],
            retired_field_identities: vec![12],
        },
        fields: vec![],
        tagged: Some(tagged),
        overlay_members: Vec::new(),
    };
    let mut module = TerminalModule::declarations();
    module.identities = identity_table(6);
    for (index, shape) in [
        StructuralTypeShape::TargetSum {
            fields: vec![],
            cases: represented,
            storage: StructuralSumStorage::Target(id),
        },
        StructuralTypeShape::Sum { cases: semantic },
    ]
    .into_iter()
    .enumerate()
    {
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                id: StructuralTypeId::new(index as u64 + 1).unwrap(),
                identity: TerminalIdentityIndex(index as u32 + 1),
                declaration_identity: Default::default(),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                requires: vec![],
                shape,
            });
    }
    module
        .layouts
        .target_layout_applications
        .push(TargetLayoutApplication {
            id,
            record: module.types.structural_types[0].id,
            schema: module.types.structural_types[1].id,
            policy_identity: TerminalIdentityIndex(3),
            plan_identity: TerminalIdentityIndex(4),
            target_inputs: vec![input],
            realizations: vec![realization],
        });
    module
}

#[test]
fn received_tags_keep_the_case_owner_and_independent_number_order() {
    let module = tagged_module();
    let bytes = crate::encode_module(&module).unwrap();
    assert_eq!(crate::decode_module(&bytes).unwrap(), module);

    let refuses = |change: fn(&mut TargetTaggedLayout), reason| {
        let mut changed = module.clone();
        let realization = &mut changed.layouts.target_layout_applications[0].realizations[0];
        change(realization.tagged.as_mut().unwrap());
        let wire = crate::module_wire::encode_raw(&changed).unwrap();
        assert_eq!(crate::decode_module(&wire), malformed(reason));
    };
    refuses(
        |layout| layout.cases[0].tag = layout.cases[1].tag,
        "layout cases share a tag value",
    );
    refuses(
        |layout| layout.cases[0].schema_case = layout.cases[1].schema_case,
        "tagged layout case differs from its semantic declaration",
    );
    refuses(
        |layout| layout.cases[0].ordinal = 0,
        "tagged layout case differs from its semantic declaration",
    );
    refuses(
        |layout| layout.cases[1].identity = Some(12),
        "tagged layout case differs from its semantic declaration",
    );
    refuses(
        |layout| layout.cases.swap(0, 1),
        "layout cases are not in stable number order",
    );
}
