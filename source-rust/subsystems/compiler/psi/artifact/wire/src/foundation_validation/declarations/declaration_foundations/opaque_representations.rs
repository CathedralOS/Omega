// Validates opaque-representation relations against their carrier storage shapes, native layout
// provenance, and inert/copyable lifecycle reachability.

use crate::codec_error::{CodecError, malformed};
use application_identity::opaque_representations::OpaqueRepresentationCopyDisposition;
use terminal_psi::{
    StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralRecordStorage,
    StructuralTypeShape, TerminalModule,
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
            || [opaque.identity, carrier.identity]
                .iter()
                .any(|identity| module.identities.text(*identity).is_none_or(str::is_empty))
        {
            return malformed("opaque representation substituted its exact storage identity");
        }
        relation
            .application
            .validate_identity_encoding()
            .map_err(CodecError::NativeLayout)?;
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
                    .map_err(CodecError::NativeLayout)?;
                let right_fields = module
                    .layouts
                    .native_layouts
                    .fields(right)
                    .map_err(CodecError::NativeLayout)?;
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
                        .map_err(CodecError::NativeLayout)?
                        != module
                            .layouts
                            .native_layouts
                            .realizations(right)
                            .map_err(CodecError::NativeLayout)?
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
    use terminal_psi::{
        TargetLayoutApplication, TargetLayoutFieldStorage, TargetLayoutRealization,
        TargetLayoutSchemaArgument, TargetLayoutSchemaField,
    };

    let (StructuralRecordStorage::TargetLayout(left), StructuralRecordStorage::TargetLayout(right)) =
        (left, right)
    else {
        return left == right;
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
    // Opaque and carrier records assign distinct local `StructuralFieldId`s, so rebase left
    // field IDs onto right field IDs by declaration ordinal before comparing placements.
    let map_field_id = |identity| {
        let ordinal = left_fields.iter().position(|field| field.id == identity)?;
        right_fields.get(ordinal).map(|field| field.id)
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
            left_abi == right_abi
                && left_retired == right_retired
                && left_target == right_target
                && left_ptr_size == right_ptr_size
                && left_ptr_align == right_ptr_align
                && left_tag_size == right_tag_size
                && left_tag_align == right_tag_align
                && left_le == right_le
                && left_storage == right_storage
                && left_tagged == right_tagged
                && left_overlays == right_overlays
                && left_schema_fields.len() == right_schema_fields.len()
                && left_placements.len() == right_placements.len()
                && left_schema_fields
                    .iter()
                    .zip(right_schema_fields)
                    .all(|(lf, rf)| {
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
                    })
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
}
