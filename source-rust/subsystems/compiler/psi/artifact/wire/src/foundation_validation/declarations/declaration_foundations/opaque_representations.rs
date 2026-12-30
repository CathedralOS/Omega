// Validates opaque-representation relations against their carrier storage shapes, native layout
// provenance, and inert/copyable lifecycle reachability.

use crate::codec_error::{CodecError, malformed};
use application_identity::opaque_representations::OpaqueRepresentationCopyDisposition;
use terminal_psi::{
    LayoutApplicationId, StructuralCaseDeclaration, StructuralFieldDeclaration,
    StructuralRecordStorage, StructuralSumStorage, StructuralTypeShape, TerminalModule,
};

pub(crate) fn validate(module: &TerminalModule) -> Result<(), CodecError> {
    if module.types.opaque_representations.is_empty() {
        return Ok(());
    }
    super::super::super::super::wire::require_increasing(
        module
            .types
            .opaque_representations
            .iter()
            .map(|row| row.opaque),
        "opaque representation storage applications",
    )?;
    for relation in &module.types.opaque_representations {
        let opaque = module.structural_type(relation.opaque).ok_or(
            CodecError::MalformedStructuralFoundation(
                "opaque representation lost its opaque storage",
            ),
        )?;
        let carrier = module.structural_type(relation.carrier).ok_or(
            CodecError::MalformedStructuralFoundation(
                "opaque representation lost its carrier storage",
            ),
        )?;
        if opaque.id == carrier.id
            || opaque.identity != relation.opaque_storage_identity
            || carrier.identity != relation.carrier_storage_identity
            || [opaque.identity, carrier.identity].iter().any(|identity| {
                !module
                    .identities
                    .text(*identity)
                    .is_some_and(|text| !text.is_empty())
            })
        {
            return malformed("opaque representation substituted its exact storage identity");
        }
        relation
            .application
            .validate_identity_encoding()
            .map_err(|error| CodecError::NativeLayout(error.into()))?;
        let checked_copy = relation.application.copy_disposition
            == OpaqueRepresentationCopyDisposition::CheckedSemanticCopy;
        if checked_copy
            != (opaque.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted)
        {
            return malformed(
                "opaque representation copy disposition differs from nominal multiplicity",
            );
        }
        if opaque.scalar_restriction != carrier.scalar_restriction
            || !same_shape(module, &opaque.shape, &carrier.shape)
        {
            return malformed(
                "opaque representation changed its selected carrier storage contract",
            );
        }
        let opaque_native = module
            .layouts
            .native_layouts
            .records()
            .find(|row| row.record == opaque.id);
        let carrier_native = module
            .layouts
            .native_layouts
            .records()
            .find(|row| row.record == carrier.id);
        match (opaque_native, carrier_native) {
            (None, None) => {}
            (Some(left), Some(right)) => {
                let left_fields = module
                    .layouts
                    .native_layouts
                    .fields(left)
                    .map_err(|error| CodecError::NativeLayout(error.into()))?;
                let right_fields = module
                    .layouts
                    .native_layouts
                    .fields(right)
                    .map_err(|error| CodecError::NativeLayout(error.into()))?;
                if left.data_identity != right.data_identity
                    || left.policy_identity != right.policy_identity
                    || left.semantic_identity != right.semantic_identity
                    || left_fields.len() != right_fields.len()
                    || left_fields.iter().zip(right_fields).any(|(left, right)| {
                        left.declaration_identity != right.declaration_identity
                    })
                    || module
                        .layouts
                        .native_layouts
                        .realizations(left)
                        .map_err(|error| CodecError::NativeLayout(error.into()))?
                        != module
                            .layouts
                            .native_layouts
                            .realizations(right)
                            .map_err(|error| CodecError::NativeLayout(error.into()))?
                {
                    return malformed(
                        "opaque representation changed its selected native layout provenance",
                    );
                }
            }
            _ => {
                return malformed(
                    "opaque representation lost its selected native layout provenance",
                );
            }
        }
    }
    Ok(())
}

/// Every carrier promises inert placement, including the inactive cases.
/// A copyable nominal type additionally promises every owned child can be copied.
pub(crate) fn validate_lifecycle(
    module: &TerminalModule,
    graph: &terminal_semantics::storage::type_graph::StorageTypeGraph<'_>,
) -> Result<(), CodecError> {
    if module.types.opaque_representations.is_empty() {
        return Ok(());
    }
    use terminal_psi::{StructuralMultiplicity, StructuralTypeDeclaration};
    for disposition in [
        OpaqueRepresentationCopyDisposition::PlacementOnly,
        OpaqueRepresentationCopyDisposition::CheckedSemanticCopy,
    ] {
        let mut roots = module
            .types
            .opaque_representations
            .iter()
            .filter(|row| row.application.copy_disposition == disposition)
            .map(|row| row.carrier)
            .peekable();
        if roots.peek().is_none() {
            continue;
        }
        let inert = |declaration: &StructuralTypeDeclaration| {
            !declaration.owns_linear_claim
                && declaration.multiplicity != StructuralMultiplicity::Linear
                && declaration.nominal_cleanup.is_none()
                && declaration.no_code_affine_cleanup
                && (disposition != OpaqueRepresentationCopyDisposition::CheckedSemanticCopy
                    || declaration.multiplicity == StructuralMultiplicity::Unrestricted)
                && !matches!(declaration.shape, StructuralTypeShape::FixedArray { length, .. } if length.literal().is_none())
                && !matches!(
                    declaration.shape,
                    StructuralTypeShape::Opaque
                        | StructuralTypeShape::BorrowingOpaque { .. }
                        | StructuralTypeShape::TypeParameter
                        | StructuralTypeShape::Reference { .. }
                        | StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                                | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                        )
                )
                && !has_opaque_representation(&module.types.opaque_representations, declaration.id)
        };
        let mut valid = true;
        graph
            .reachability()
            .visit(roots, |declaration| {
                if !valid {
                    return;
                }
                valid = inert(declaration)
                    && declaration
                        .shape
                        .fields()
                        .filter_map(|field| field.inline_carrier)
                        .all(|child| module.structural_type(child).is_some_and(inert));
            })
            .map_err(super::super::super::storage_graph_error)?;
        if !valid {
            return malformed(
                "opaque representation carrier cannot supply its inert lifecycle or copy disposition",
            );
        }
    }
    Ok(())
}

fn has_opaque_representation(
    representations: &[terminal_psi::TerminalOpaqueRepresentation],
    target: semantic_vocabulary::StructuralTypeId,
) -> bool {
    crate::sorted_lookup::find_index_by_key(representations, &target, |row| row.opaque).is_some()
}

fn same_slice<T>(left: &[T], right: &[T], matches: impl Fn(&T, &T) -> bool) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(a, b)| matches(a, b))
}

fn same_fields(left: &[StructuralFieldDeclaration], right: &[StructuralFieldDeclaration]) -> bool {
    same_slice(left, right, |left_field, right_field| {
        left_field.declaration_identity == right_field.declaration_identity
            && left_field.identity == right_field.identity
            && left_field.relevance == right_field.relevance
            && left_field.field_type == right_field.field_type
            && left_field.storage == right_field.storage
            && left_field.inline_carrier == right_field.inline_carrier
    })
}

fn same_cases(left: &[StructuralCaseDeclaration], right: &[StructuralCaseDeclaration]) -> bool {
    same_slice(left, right, |left_case, right_case| {
        left_case.declaration_identity == right_case.declaration_identity
            && left_case.identity == right_case.identity
            && same_fields(&left_case.fields, &right_case.fields)
    })
}

fn same_shape(
    module: &TerminalModule,
    left: &StructuralTypeShape,
    right: &StructuralTypeShape,
) -> bool {
    match (left, right) {
        (
            StructuralTypeShape::Record {
                fields: left,
                storage: left_storage,
            },
            StructuralTypeShape::Record {
                fields: right,
                storage: right_storage,
            },
        ) => {
            same_fields(left, right)
                && same_record_storage(module, left, *left_storage, right, *right_storage)
        }
        (StructuralTypeShape::Sum { cases: left }, StructuralTypeShape::Sum { cases: right }) => {
            same_cases(left, right)
        }
        (
            StructuralTypeShape::Mixed {
                fields: left,
                cases: left_cases,
            },
            StructuralTypeShape::Mixed {
                fields: right,
                cases: right_cases,
            },
        ) => same_fields(left, right) && same_cases(left_cases, right_cases),
        (
            StructuralTypeShape::TargetSum {
                fields: left,
                cases: left_cases,
                storage: left_storage,
            },
            StructuralTypeShape::TargetSum {
                fields: right,
                cases: right_cases,
                storage: right_storage,
            },
        ) => {
            same_fields(left, right)
                && same_cases(left_cases, right_cases)
                && same_sum_storage(
                    module,
                    left,
                    left_cases,
                    left_storage,
                    right,
                    right_cases,
                    right_storage,
                )
        }
        _ => left == right,
    }
}

fn same_record_storage(
    module: &TerminalModule,
    left_fields: &[StructuralFieldDeclaration],
    left: StructuralRecordStorage,
    right_fields: &[StructuralFieldDeclaration],
    right: StructuralRecordStorage,
) -> bool {
    let (StructuralRecordStorage::TargetLayout(left), StructuralRecordStorage::TargetLayout(right)) =
        (left, right)
    else {
        return left == right;
    };
    same_target_layout_application(module, left_fields, &[], left, right_fields, &[], right)
}

fn same_sum_storage(
    module: &TerminalModule,
    left_fields: &[StructuralFieldDeclaration],
    left_cases: &[StructuralCaseDeclaration],
    left: &StructuralSumStorage,
    right_fields: &[StructuralFieldDeclaration],
    right_cases: &[StructuralCaseDeclaration],
    right: &StructuralSumStorage,
) -> bool {
    let (StructuralSumStorage::Target(left), StructuralSumStorage::Target(right)) = (left, right)
    else {
        return left == right;
    };
    same_target_layout_application(
        module,
        left_fields,
        left_cases,
        *left,
        right_fields,
        right_cases,
        *right,
    )
}

fn same_target_layout_application(
    module: &TerminalModule,
    left_fields: &[StructuralFieldDeclaration],
    left_cases: &[StructuralCaseDeclaration],
    left: LayoutApplicationId,
    right_fields: &[StructuralFieldDeclaration],
    right_cases: &[StructuralCaseDeclaration],
    right: LayoutApplicationId,
) -> bool {
    use terminal_psi::{
        TargetLayoutFieldStorage, TargetLayoutRealization, TargetLayoutSchemaField,
        TargetOverlayMember, TargetSumCase, TargetTaggedLayout,
    };

    let applications = &module.layouts.target_layout_applications;
    let Some(left_application) = applications.iter().find(|row| row.id == left) else {
        return false;
    };
    let Some(right_application) = applications.iter().find(|row| row.id == right) else {
        return false;
    };
    if left_application.schema != right_application.schema
        || left_application.policy_identity != right_application.policy_identity
        || left_application.plan_identity != right_application.plan_identity
        || left_application.target_inputs != right_application.target_inputs
    {
        return false;
    }
    // Opaque and carrier declarations assign distinct local `StructuralFieldId` and
    // `StructuralCaseId` values, so rebase left IDs onto right IDs by declaration ordinal
    // before comparing schema fields, placements, overlay members, and tagged sum cases.
    let map_field_id = |identity| {
        let ordinal = left_fields
            .iter()
            .chain(left_cases.iter().flat_map(|case| &case.fields))
            .position(|field| field.id == identity)?;
        right_fields
            .iter()
            .chain(right_cases.iter().flat_map(|case| &case.fields))
            .nth(ordinal)
            .map(|field| field.id)
    };
    let map_case_id = |identity| {
        let ordinal = left_cases.iter().position(|case| case.id == identity)?;
        right_cases.get(ordinal).map(|case| case.id)
    };
    let same_schema_field = |left_field: &TargetLayoutSchemaField,
                             right_field: &TargetLayoutSchemaField| {
        map_field_id(left_field.record_field) == Some(right_field.record_field)
            && left_field.schema_field == right_field.schema_field
            && left_field.key == right_field.key
            && left_field.identity == right_field.identity
            && left_field.byte_size == right_field.byte_size
            && left_field.byte_alignment == right_field.byte_alignment
            && left_field.kind == right_field.kind
            && left_field.layout_source == right_field.layout_source
    };
    let same_sum_case = |left_case: &TargetSumCase, right_case: &TargetSumCase| {
        map_case_id(left_case.record_case) == Some(right_case.record_case)
            && left_case.schema_case == right_case.schema_case
            && left_case.key == right_case.key
            && left_case.identity == right_case.identity
            && left_case.ordinal == right_case.ordinal
            && left_case.tag == right_case.tag
            && left_case.retired_payload_identities == right_case.retired_payload_identities
            && same_slice(&left_case.fields, &right_case.fields, same_schema_field)
    };
    same_slice(
        &left_application.realizations,
        &right_application.realizations,
        |left_realization: &TargetLayoutRealization,
         right_realization: &TargetLayoutRealization| {
            let tagged_matches = match (&left_realization.tagged, &right_realization.tagged) {
                (None, None) => true,
                (
                    Some(TargetTaggedLayout {
                        tag_byte_offset: left_offset,
                        tag_byte_size: left_size,
                        cases: left_tagged_cases,
                    }),
                    Some(TargetTaggedLayout {
                        tag_byte_offset: right_offset,
                        tag_byte_size: right_size,
                        cases: right_tagged_cases,
                    }),
                ) => {
                    left_offset == right_offset
                        && left_size == right_size
                        && same_slice(left_tagged_cases, right_tagged_cases, same_sum_case)
                }
                (Some(_), None) | (None, Some(_)) => false,
            };
            left_realization.schema_argument.abi_version
                == right_realization.schema_argument.abi_version
                && left_realization.schema_argument.retired_field_identities
                    == right_realization.schema_argument.retired_field_identities
                && left_realization.target == right_realization.target
                && left_realization.pointer_size == right_realization.pointer_size
                && left_realization.pointer_alignment == right_realization.pointer_alignment
                && left_realization.case_tag_size == right_realization.case_tag_size
                && left_realization.case_tag_alignment == right_realization.case_tag_alignment
                && left_realization.little_endian == right_realization.little_endian
                && left_realization.storage == right_realization.storage
                && tagged_matches
                && same_slice(
                    &left_realization.overlay_members,
                    &right_realization.overlay_members,
                    |left_member: &TargetOverlayMember, right_member: &TargetOverlayMember| {
                        map_field_id(left_member.field) == Some(right_member.field)
                            && left_member.group == right_member.group
                    },
                )
                && same_slice(
                    &left_realization.schema_argument.fields,
                    &right_realization.schema_argument.fields,
                    same_schema_field,
                )
                && same_slice(
                    &left_realization.fields,
                    &right_realization.fields,
                    |left_placement: &TargetLayoutFieldStorage,
                     right_placement: &TargetLayoutFieldStorage| {
                        map_field_id(left_placement.field) == Some(right_placement.field)
                            && left_placement.storage == right_placement.storage
                    },
                )
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::semantic_module::entry_tests::{plain_structural_case, plain_structural_field};
    use semantic_vocabulary::{
        AuthoredFieldStorage, AuthoredRecordStorage, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        LayoutApplicationId, StructuralFieldType, TargetLayoutApplication,
        TargetLayoutFieldStorage, TargetLayoutInput, TargetLayoutRealization,
        TargetLayoutSchemaArgument, TargetLayoutSchemaField, TargetLayoutSchemaFieldKind,
        TargetOverlayMember, TargetSumCase, TargetTaggedLayout, TerminalIdentityIndex,
    };

    fn bool_field(raw_id: u64, name: u32) -> StructuralFieldDeclaration {
        plain_structural_field(
            raw_id,
            name,
            StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        )
    }

    fn schema_field(
        record_field: StructuralFieldId,
        schema_raw: u64,
        key: u64,
        size: u64,
    ) -> TargetLayoutSchemaField {
        TargetLayoutSchemaField {
            record_field,
            schema_field: StructuralFieldId::new(schema_raw).unwrap(),
            key,
            identity: None,
            layout_source: terminal_psi::TargetLayoutFieldLayoutSource::Scalar,
            byte_size: size,
            byte_alignment: size,
            kind: TargetLayoutSchemaFieldKind::Scalar,
        }
    }

    fn linux_application(
        raw: u32,
        schema_fields: Vec<TargetLayoutSchemaField>,
        field_placements: Vec<TargetLayoutFieldStorage>,
        tagged: Option<TargetTaggedLayout>,
        overlay_members: Vec<TargetOverlayMember>,
    ) -> TargetLayoutApplication {
        let input = TargetLayoutInput {
            target: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        TargetLayoutApplication {
            id: LayoutApplicationId(raw),
            record: StructuralTypeId::new(u64::from(raw)).unwrap(),
            schema: StructuralTypeId::new(99).unwrap(),
            policy_identity: TerminalIdentityIndex(1),
            plan_identity: TerminalIdentityIndex(2),
            realizations: vec![TargetLayoutRealization {
                target: input.target.clone(),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 4,
                case_tag_alignment: 4,
                little_endian: true,
                storage: AuthoredRecordStorage {
                    byte_size: 16,
                    byte_alignment: 8,
                },
                schema_argument: TargetLayoutSchemaArgument {
                    abi_version: 3,
                    retired_field_identities: vec![],
                    fields: schema_fields,
                },
                fields: field_placements,
                tagged,
                overlay_members,
            }],
            target_inputs: vec![input],
        }
    }

    #[test]
    fn opaque_target_storage_compares_full_placements_after_coordinate_rebase() {
        let left = [bool_field(1, 1), bool_field(2, 2)];
        let right = [bool_field(3, 3), bool_field(4, 4)];
        let application = |raw, fields: &[StructuralFieldDeclaration]| {
            linux_application(
                raw,
                fields
                    .iter()
                    .enumerate()
                    .map(|(ordinal, field)| {
                        schema_field(field.id, ordinal as u64 + 5, ordinal as u64 + 1, 8)
                    })
                    .collect(),
                fields
                    .iter()
                    .enumerate()
                    .map(|(ordinal, field)| TargetLayoutFieldStorage {
                        field: field.id,
                        storage: AuthoredFieldStorage::Direct {
                            byte_offset: ordinal as u64 * 8,
                        },
                    })
                    .collect(),
                None,
                Vec::new(),
            )
        };
        let mut original = TerminalModule::declarations();
        original.layouts.target_layout_applications =
            vec![application(1, &left), application(2, &right)];
        let matches = |module: &TerminalModule| {
            same_record_storage(
                module,
                &left,
                StructuralRecordStorage::TargetLayout(LayoutApplicationId(1)),
                &right,
                StructuralRecordStorage::TargetLayout(LayoutApplicationId(2)),
            )
        };
        assert!(matches(&original));
        for (reason, mutate) in [
            (
                "equal size/alignment cannot justify swapped fields",
                (|module: &mut TerminalModule| {
                    let placements =
                        &mut module.layouts.target_layout_applications[1].realizations[0].fields;
                    placements[0].storage = AuthoredFieldStorage::Direct { byte_offset: 8 };
                    placements[1].storage = AuthoredFieldStorage::Direct { byte_offset: 0 };
                }) as fn(&mut TerminalModule),
            ),
            ("unknown local coordinates cannot be rebased", |module| {
                module.layouts.target_layout_applications[0].realizations[0].fields[0].field =
                    StructuralFieldId::new(99).unwrap();
            }),
            (
                "sum-tag geometry belongs to the exact representation",
                |module| {
                    module.layouts.target_layout_applications[1].realizations[0].case_tag_size = 8;
                },
            ),
            (
                "issuer tag alignment cannot change behind equal storage",
                |module| {
                    module.layouts.target_layout_applications[1].target_inputs[0]
                        .case_tag_alignment = 8;
                },
            ),
            ("all independent target facts remain exact", |module| {
                module.layouts.target_layout_applications[1].target_inputs[0].little_endian = false;
            }),
        ] {
            let mut module = original.clone();
            mutate(&mut module);
            assert!(!matches(&module), "{reason}");
        }
    }

    #[test]
    fn opaque_target_sum_and_overlays_compare_after_coordinate_rebase() {
        use semantic_vocabulary::StructuralCaseId;

        let make_case = |raw_case, raw_payload_field| {
            plain_structural_case(raw_case, 100, vec![bool_field(raw_payload_field, 102)])
        };
        let left_direct = vec![bool_field(1, 101)];
        let left_cases = vec![make_case(1, 2)];
        let right_direct = vec![bool_field(10, 101)];
        let right_cases = vec![make_case(5, 11)];
        let make_app = |app_id: u32,
                        direct: &[StructuralFieldDeclaration],
                        cases: &[StructuralCaseDeclaration]| {
            linux_application(
                app_id,
                vec![schema_field(direct[0].id, 5, 1, 1)],
                vec![
                    TargetLayoutFieldStorage {
                        field: direct[0].id,
                        storage: AuthoredFieldStorage::Direct { byte_offset: 0 },
                    },
                    TargetLayoutFieldStorage {
                        field: cases[0].fields[0].id,
                        storage: AuthoredFieldStorage::Direct { byte_offset: 8 },
                    },
                ],
                Some(TargetTaggedLayout {
                    tag_byte_offset: 4,
                    tag_byte_size: 4,
                    cases: vec![TargetSumCase {
                        record_case: cases[0].id,
                        schema_case: StructuralCaseId::new(1).unwrap(),
                        key: 1,
                        identity: None,
                        ordinal: 0,
                        tag: 0,
                        fields: vec![schema_field(cases[0].fields[0].id, 6, 2, 1)],
                        retired_payload_identities: vec![],
                    }],
                }),
                vec![TargetOverlayMember {
                    field: direct[0].id,
                    group: 7,
                }],
            )
        };

        let left_shape = StructuralTypeShape::TargetSum {
            fields: left_direct.clone(),
            cases: left_cases.clone(),
            storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
        };
        let right_shape = StructuralTypeShape::TargetSum {
            fields: right_direct.clone(),
            cases: right_cases.clone(),
            storage: StructuralSumStorage::Target(LayoutApplicationId(2)),
        };
        let mut original = TerminalModule::declarations();
        original.layouts.target_layout_applications = vec![
            make_app(1, &left_direct, &left_cases),
            make_app(2, &right_direct, &right_cases),
        ];
        assert!(same_shape(&original, &left_shape, &right_shape));

        let payload_field = right_cases[0].fields[0].id;
        for mutate in [
            Box::new(|module: &mut TerminalModule| {
                module.layouts.target_layout_applications[1].realizations[0].overlay_members[0]
                    .group = 8;
            }) as Box<dyn Fn(&mut TerminalModule)>,
            Box::new(move |module| {
                module.layouts.target_layout_applications[1].realizations[0].overlay_members[0]
                    .field = payload_field;
            }),
            Box::new(|module| {
                module.layouts.target_layout_applications[1].realizations[0]
                    .tagged
                    .as_mut()
                    .unwrap()
                    .cases[0]
                    .tag = 1;
            }),
            Box::new(|module| {
                module.layouts.target_layout_applications[0].realizations[0]
                    .tagged
                    .as_mut()
                    .unwrap()
                    .cases[0]
                    .record_case = StructuralCaseId::new(99).unwrap();
            }),
            Box::new(|module| {
                module.layouts.target_layout_applications[1].realizations[0].fields[1].storage =
                    AuthoredFieldStorage::Direct { byte_offset: 12 };
            }),
        ] {
            let mut module = original.clone();
            mutate(&mut module);
            assert!(!same_shape(&module, &left_shape, &right_shape));
        }
    }
}
