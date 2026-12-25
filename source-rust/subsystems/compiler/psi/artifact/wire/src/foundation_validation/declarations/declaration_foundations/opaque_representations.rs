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
    let Some(first) = representations.first() else {
        return false;
    };
    if target < first.opaque {
        return false;
    }
    if target == first.opaque {
        return true;
    }
    let last_index = representations.len() - 1;
    let last = &representations[last_index];
    if target > last.opaque {
        return false;
    }
    if target == last.opaque {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    representations[1..last_index]
        .binary_search_by_key(&target, |row| row.opaque)
        .is_ok()
}

fn same_fields(left: &[StructuralFieldDeclaration], right: &[StructuralFieldDeclaration]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|(left, right)| {
            left.declaration_identity == right.declaration_identity
                && left.identity == right.identity
                && left.relevance == right.relevance
                && left.field_type == right.field_type
                && left.storage == right.storage
                && left.inline_carrier == right.inline_carrier
        })
}

fn same_cases(left: &[StructuralCaseDeclaration], right: &[StructuralCaseDeclaration]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|(left, right)| {
            left.declaration_identity == right.declaration_identity
                && left.identity == right.identity
                && same_fields(&left.fields, &right.fields)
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
        TargetLayoutApplication, TargetLayoutFieldStorage, TargetLayoutRealization,
        TargetLayoutSchemaArgument, TargetLayoutSchemaField, TargetOverlayMember, TargetSumCase,
        TargetTaggedLayout,
    };

    let Some(left_app) = module
        .layouts
        .target_layout_applications
        .iter()
        .find(|row| row.id == left)
    else {
        return false;
    };
    let Some(expected) = module
        .layouts
        .target_layout_applications
        .iter()
        .find(|row| row.id == right)
    else {
        return false;
    };
    let TargetLayoutApplication {
        id: _,
        record: _,
        schema: left_schema,
        policy_identity: left_policy,
        plan_identity: left_plan,
        target_inputs: left_inputs,
        realizations: left_realizations,
    } = left_app;
    let TargetLayoutApplication {
        id: _,
        record: _,
        schema: right_schema,
        policy_identity: right_policy,
        plan_identity: right_plan,
        target_inputs: right_inputs,
        realizations: right_realizations,
    } = expected;
    if left_schema != right_schema
        || left_policy != right_policy
        || left_plan != right_plan
        || left_inputs != right_inputs
        || left_realizations.len() != right_realizations.len()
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
    let same_schema_field = |lf: &TargetLayoutSchemaField, rf: &TargetLayoutSchemaField| {
        let TargetLayoutSchemaField {
            record_field: lr,
            schema_field: ls,
            key: lk,
            identity: li,
            byte_size: lbs,
            byte_alignment: lba,
            kind: lkind,
            layout_source: lsrc,
        } = lf;
        let TargetLayoutSchemaField {
            record_field: rr,
            schema_field: rs,
            key: rk,
            identity: ri,
            byte_size: rbs,
            byte_alignment: rba,
            kind: rkind,
            layout_source: rsrc,
        } = rf;
        map_field_id(*lr) == Some(*rr)
            && ls == rs
            && lk == rk
            && li == ri
            && lbs == rbs
            && lba == rba
            && lkind == rkind
            && lsrc == rsrc
    };
    left_realizations
        .iter()
        .zip(right_realizations)
        .all(|(left_r, right_r)| {
            let TargetLayoutRealization {
                schema_argument:
                    TargetLayoutSchemaArgument {
                        abi_version: left_abi,
                        fields: left_schema_fields,
                        retired_field_identities: left_retired,
                    },
                target: left_target,
                pointer_size: left_ptr_size,
                pointer_alignment: left_ptr_align,
                case_tag_size: left_tag_size,
                case_tag_alignment: left_tag_align,
                little_endian: left_le,
                storage: left_storage,
                fields: left_placements,
                tagged: left_tagged,
                overlay_members: left_overlays,
            } = left_r;
            let TargetLayoutRealization {
                schema_argument:
                    TargetLayoutSchemaArgument {
                        abi_version: right_abi,
                        fields: right_schema_fields,
                        retired_field_identities: right_retired,
                    },
                target: right_target,
                pointer_size: right_ptr_size,
                pointer_alignment: right_ptr_align,
                case_tag_size: right_tag_size,
                case_tag_alignment: right_tag_align,
                little_endian: right_le,
                storage: right_storage,
                fields: right_placements,
                tagged: right_tagged,
                overlay_members: right_overlays,
            } = right_r;
            let tagged_matches = match (left_tagged, right_tagged) {
                (None, None) => true,
                (
                    Some(TargetTaggedLayout {
                        tag_byte_offset: loff,
                        tag_byte_size: lsize,
                        cases: lcases,
                    }),
                    Some(TargetTaggedLayout {
                        tag_byte_offset: roff,
                        tag_byte_size: rsize,
                        cases: rcases,
                    }),
                ) => {
                    loff == roff
                        && lsize == rsize
                        && lcases.len() == rcases.len()
                        && lcases.iter().zip(rcases).all(|(lc, rc)| {
                            let TargetSumCase {
                                record_case: lrc,
                                schema_case: lsc,
                                key: lkey,
                                identity: lid,
                                ordinal: lord,
                                tag: ltag,
                                fields: lcfields,
                                retired_payload_identities: lret,
                            } = lc;
                            let TargetSumCase {
                                record_case: rrc,
                                schema_case: rsc,
                                key: rkey,
                                identity: rid,
                                ordinal: rord,
                                tag: rtag,
                                fields: rcfields,
                                retired_payload_identities: rret,
                            } = rc;
                            map_case_id(*lrc) == Some(*rrc)
                                && lsc == rsc
                                && lkey == rkey
                                && lid == rid
                                && lord == rord
                                && ltag == rtag
                                && lret == rret
                                && lcfields.len() == rcfields.len()
                                && lcfields
                                    .iter()
                                    .zip(rcfields)
                                    .all(|(lf, rf)| same_schema_field(lf, rf))
                        })
                }
                _ => false,
            };
            left_abi == right_abi
                && left_retired == right_retired
                && left_target == right_target
                && left_ptr_size == right_ptr_size
                && left_ptr_align == right_ptr_align
                && left_tag_size == right_tag_size
                && left_tag_align == right_tag_align
                && left_le == right_le
                && left_storage == right_storage
                && tagged_matches
                && left_overlays.len() == right_overlays.len()
                && left_overlays.iter().zip(right_overlays).all(
                    |(
                        TargetOverlayMember {
                            field: lf,
                            group: lg,
                        },
                        TargetOverlayMember {
                            field: rf,
                            group: rg,
                        },
                    )| { map_field_id(*lf) == Some(*rf) && lg == rg },
                )
                && left_schema_fields.len() == right_schema_fields.len()
                && left_placements.len() == right_placements.len()
                && left_schema_fields
                    .iter()
                    .zip(right_schema_fields)
                    .all(|(lf, rf)| same_schema_field(lf, rf))
                && left_placements
                    .iter()
                    .zip(right_placements)
                    .all(|(lp, rp)| {
                        let TargetLayoutFieldStorage {
                            field: lf,
                            storage: ls,
                        } = lp;
                        let TargetLayoutFieldStorage {
                            field: rf,
                            storage: rs,
                        } = rp;
                        map_field_id(*lf) == Some(*rf) && ls == rs
                    })
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        AuthoredFieldStorage, AuthoredRecordStorage, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, LayoutApplicationId, StructuralFieldType, TargetLayoutApplication,
        TargetLayoutFieldStorage, TargetLayoutInput, TargetLayoutRealization,
        TargetLayoutSchemaArgument, TargetLayoutSchemaField, TargetLayoutSchemaFieldKind,
        TerminalIdentityIndex,
    };

    #[test]
    fn opaque_target_storage_compares_full_placements_after_coordinate_rebase() {
        let fields = |first| {
            [first, first + 1].map(|identity| StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                id: StructuralFieldId::new(identity).unwrap(),
                identity: TerminalIdentityIndex(identity as u32),
                relevance: BindingRelevance::Relevant,
                storage: None,
                inline_carrier: None,
                field_type: StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::Boolean),
            })
        };
        let left = fields(1);
        let right = fields(3);
        let input = TargetLayoutInput {
            target: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        let application = |raw, fields: &[StructuralFieldDeclaration]| TargetLayoutApplication {
            id: LayoutApplicationId(raw),
            record: StructuralTypeId::new(u64::from(raw)).unwrap(),
            schema: StructuralTypeId::new(99).unwrap(),
            policy_identity: TerminalIdentityIndex(1),
            plan_identity: TerminalIdentityIndex(2),
            target_inputs: vec![input.clone()],
            realizations: vec![TargetLayoutRealization {
                overlay_members: Vec::new(),
                tagged: None,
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
                    fields: fields
                        .iter()
                        .enumerate()
                        .map(|(ordinal, field)| TargetLayoutSchemaField {
                            record_field: field.id,
                            schema_field: StructuralFieldId::new(ordinal as u64 + 5).unwrap(),
                            key: ordinal as u64 + 1,
                            identity: None,
                            layout_source: terminal_psi::TargetLayoutFieldLayoutSource::Scalar,
                            byte_size: 8,
                            byte_alignment: 8,
                            kind: TargetLayoutSchemaFieldKind::Scalar,
                        })
                        .collect(),
                },
                fields: fields
                    .iter()
                    .enumerate()
                    .map(|(ordinal, field)| TargetLayoutFieldStorage {
                        field: field.id,
                        storage: AuthoredFieldStorage::Direct {
                            byte_offset: ordinal as u64 * 8,
                        },
                    })
                    .collect(),
            }],
        };
        let mut module = TerminalModule::declarations();
        module.layouts.target_layout_applications =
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
        assert!(matches(&module));
        let original = module.clone();
        let placements = &mut module.layouts.target_layout_applications[1].realizations[0].fields;
        placements[0].storage = AuthoredFieldStorage::Direct { byte_offset: 8 };
        placements[1].storage = AuthoredFieldStorage::Direct { byte_offset: 0 };
        assert!(
            !matches(&module),
            "equal size/alignment cannot justify swapped fields"
        );
        let mut module = original.clone();
        module.layouts.target_layout_applications[0].realizations[0].fields[0].field =
            StructuralFieldId::new(99).unwrap();
        assert!(
            !matches(&module),
            "unknown local coordinates cannot be rebased"
        );
        let mut module = original.clone();
        module.layouts.target_layout_applications[1].realizations[0].case_tag_size = 8;
        assert!(
            !matches(&module),
            "sum-tag geometry belongs to the exact representation"
        );
        let mut module = original.clone();
        module.layouts.target_layout_applications[1].target_inputs[0].case_tag_alignment = 8;
        assert!(
            !matches(&module),
            "issuer tag alignment cannot change behind equal storage"
        );
        let mut module = original;
        module.layouts.target_layout_applications[1].target_inputs[0].little_endian = false;
        assert!(
            !matches(&module),
            "all independent target facts remain exact"
        );
    }

    #[test]
    fn opaque_target_sum_and_overlays_compare_after_coordinate_rebase() {
        use semantic_vocabulary::StructuralCaseId;
        use terminal_psi::{TargetOverlayMember, TargetSumCase, TargetTaggedLayout};

        let make_field = |raw_id: u64, name: u32| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(raw_id).unwrap(),
            identity: TerminalIdentityIndex(name),
            relevance: BindingRelevance::Relevant,
            storage: None,
            inline_carrier: None,
            field_type: StructuralFieldType::Scalar(semantic_vocabulary::ScalarType::Boolean),
        };
        let make_case = |raw_case: u64, raw_payload_field: u64| StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: StructuralCaseId::new(raw_case).unwrap(),
            identity: TerminalIdentityIndex(100),
            fields: vec![make_field(raw_payload_field, 102)],
        };

        let left_direct = vec![make_field(1, 101)];
        let left_cases = vec![make_case(1, 2)];
        let right_direct = vec![make_field(10, 101)];
        let right_cases = vec![make_case(5, 11)];

        let input = TargetLayoutInput {
            target: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        let schema_field =
            |record_field: StructuralFieldId, schema_raw: u64, key: u64| TargetLayoutSchemaField {
                record_field,
                schema_field: StructuralFieldId::new(schema_raw).unwrap(),
                key,
                identity: None,
                layout_source: terminal_psi::TargetLayoutFieldLayoutSource::Scalar,
                byte_size: 1,
                byte_alignment: 1,
                kind: TargetLayoutSchemaFieldKind::Scalar,
            };
        let make_app = |app_id: u32,
                        direct: &[StructuralFieldDeclaration],
                        cases: &[StructuralCaseDeclaration]| {
            TargetLayoutApplication {
                id: LayoutApplicationId(app_id),
                record: StructuralTypeId::new(u64::from(app_id)).unwrap(),
                schema: StructuralTypeId::new(99).unwrap(),
                policy_identity: TerminalIdentityIndex(1),
                plan_identity: TerminalIdentityIndex(2),
                target_inputs: vec![input.clone()],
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
                        fields: vec![schema_field(direct[0].id, 5, 1)],
                    },
                    fields: vec![
                        TargetLayoutFieldStorage {
                            field: direct[0].id,
                            storage: AuthoredFieldStorage::Direct { byte_offset: 0 },
                        },
                        TargetLayoutFieldStorage {
                            field: cases[0].fields[0].id,
                            storage: AuthoredFieldStorage::Direct { byte_offset: 8 },
                        },
                    ],
                    tagged: Some(TargetTaggedLayout {
                        tag_byte_offset: 4,
                        tag_byte_size: 4,
                        cases: vec![TargetSumCase {
                            record_case: cases[0].id,
                            schema_case: StructuralCaseId::new(1).unwrap(),
                            key: 1,
                            identity: None,
                            ordinal: 0,
                            tag: 0,
                            fields: vec![schema_field(cases[0].fields[0].id, 6, 2)],
                            retired_payload_identities: vec![],
                        }],
                    }),
                    overlay_members: vec![TargetOverlayMember {
                        field: direct[0].id,
                        group: 7,
                    }],
                }],
            }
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

        let mut module = TerminalModule::declarations();
        module.layouts.target_layout_applications = vec![
            make_app(1, &left_direct, &left_cases),
            make_app(2, &right_direct, &right_cases),
        ];
        assert!(same_shape(&module, &left_shape, &right_shape));

        let original = module.clone();

        // Mutating overlay group must fail.
        module.layouts.target_layout_applications[1].realizations[0].overlay_members[0].group = 8;
        assert!(!same_shape(&module, &left_shape, &right_shape));

        // Swapping overlay member to payload field must fail.
        let mut module = original.clone();
        module.layouts.target_layout_applications[1].realizations[0].overlay_members[0].field =
            right_cases[0].fields[0].id;
        assert!(!same_shape(&module, &left_shape, &right_shape));

        // Mutating tagged case discriminant must fail.
        let mut module = original.clone();
        module.layouts.target_layout_applications[1].realizations[0]
            .tagged
            .as_mut()
            .unwrap()
            .cases[0]
            .tag = 1;
        assert!(!same_shape(&module, &left_shape, &right_shape));

        // Unknown local case ID in tagged layout must fail.
        let mut module = original.clone();
        module.layouts.target_layout_applications[0].realizations[0]
            .tagged
            .as_mut()
            .unwrap()
            .cases[0]
            .record_case = StructuralCaseId::new(99).unwrap();
        assert!(!same_shape(&module, &left_shape, &right_shape));

        // Mutating payload field placement offset must fail.
        let mut module = original;
        module.layouts.target_layout_applications[1].realizations[0].fields[1].storage =
            AuthoredFieldStorage::Direct { byte_offset: 12 };
        assert!(!same_shape(&module, &left_shape, &right_shape));
    }
}
