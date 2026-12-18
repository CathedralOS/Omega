// Validates target-specific layout applications, their issuer target inputs, schema field and
// case correspondence, and record/tagged/overlay ABI geometry against the structural catalog.

use super::super::super::wire::strictly_increasing;
use super::super::structural_type_foundations::{StructuralCatalog, validate_catalog_type_shape};
use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    StructuralFieldDeclaration, StructuralRecordStorage, StructuralTypeShape,
    TargetLayoutFieldLayoutSource, TargetLayoutRealization, TargetLayoutSchemaField,
    TargetLayoutSchemaFieldKind, TerminalIdentityIndex, TerminalModule,
};

fn has_realization_field(
    fields: &[terminal_psi::TargetLayoutFieldStorage],
    target: semantic_vocabulary::StructuralFieldId,
) -> bool {
    let Some(first) = fields.first() else {
        return false;
    };
    if target < first.field {
        return false;
    }
    if target == first.field {
        return true;
    }
    let last_index = fields.len() - 1;
    let last = &fields[last_index];
    if target > last.field {
        return false;
    }
    if target == last.field {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    fields[1..last_index]
        .binary_search_by_key(&target, |field| field.field)
        .is_ok()
}

fn insert_sorted_unique<T: Copy + Ord>(values: &mut Vec<T>, value: T) -> bool {
    if let Some(&last) = values.last() {
        match last.cmp(&value) {
            std::cmp::Ordering::Less => {
                values.push(value);
                return true;
            }
            std::cmp::Ordering::Equal => return false,
            std::cmp::Ordering::Greater => {}
        }
    } else {
        values.push(value);
        return true;
    }
    let first = values[0];
    match value.cmp(&first) {
        std::cmp::Ordering::Less => {
            values.insert(0, value);
            return true;
        }
        std::cmp::Ordering::Equal => return false,
        std::cmp::Ordering::Greater => {}
    }
    let last_index = values.len() - 1;
    if last_index <= 1 {
        values.insert(1, value);
        return true;
    }
    match values[1..last_index].binary_search(&value) {
        Ok(_) => false,
        Err(offset) => {
            values.insert(1 + offset, value);
            true
        }
    }
}

pub(crate) fn validate(
    module: &TerminalModule,
    attachments: &[StructuralTypeId],
) -> Result<(), CodecError> {
    if !strictly_increasing(
        module
            .layouts
            .target_layout_applications
            .iter()
            .map(|application| application.id),
    ) {
        return malformed("layout applications are not strictly ordered");
    }
    let mut records = Vec::new();
    let mut keys = Vec::new();
    for application in &module.layouts.target_layout_applications {
        if application.id.0 == 0
            || application.policy_identity == TerminalIdentityIndex::ABSENT
            || application.plan_identity == TerminalIdentityIndex::ABSENT
            || module
                .identities
                .text(application.policy_identity)
                .is_none()
            || module.identities.text(application.plan_identity).is_none()
            || !insert_sorted_unique(&mut records, application.record)
        {
            return malformed("layout application has absent or duplicate identity");
        }
        let Some(record) = module.structural_type(application.record) else {
            return malformed("layout application has no record");
        };
        let (fields, id, selected_cases) = match &record.shape {
            StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::TargetLayout(id),
            } => (fields.as_slice(), id, None),
            StructuralTypeShape::TargetSum {
                fields,
                cases,
                storage: terminal_psi::StructuralSumStorage::Target(application),
            } if !cases.is_empty() => (fields.as_slice(), application, Some(cases.as_slice())),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {
                return malformed("layout application has no exact pending record marker");
            }
        };
        if *id != application.id {
            return malformed("layout application record marker differs");
        }
        let Some(schema) = module.structural_type(application.schema) else {
            return malformed("layout application has no semantic schema");
        };
        let (schema_fields, schema_cases) = match (&schema.shape, selected_cases) {
            (StructuralTypeShape::Record { fields, storage }, None)
                if !matches!(storage, StructuralRecordStorage::TargetLayout(_)) =>
            {
                (fields.as_slice(), None)
            }
            (StructuralTypeShape::Sum { cases }, Some(_)) => (&[][..], Some(cases.as_slice())),
            (StructuralTypeShape::Mixed { fields, cases }, Some(_)) => {
                (fields.as_slice(), Some(cases.as_slice()))
            }
            _ => return malformed("layout schema and represented storage have different shapes"),
        };
        if record.id == schema.id
            || record.owns_linear_claim != schema.owns_linear_claim
            || record.multiplicity != schema.multiplicity
        {
            return malformed("layout schema differs from the semantic custody shape");
        }
        // Field coordinates belong to their own records. Their ordered
        // source types and relevance already agree before any target
        // supplies an offset or an invocation receipt.
        if fields.len() != schema_fields.len()
            || fields
                .iter()
                .zip(schema_fields)
                .any(|(represented, semantic)| {
                    represented.relevance != semantic.relevance
                        || represented.field_type != semantic.field_type
                        || represented.inline_carrier != semantic.inline_carrier
                })
        {
            return malformed("layout record differs from its semantic field schema");
        }
        let live_fields = fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .collect::<Vec<_>>();
        let live_schema = schema_fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .collect::<Vec<_>>();
        if application.target_inputs.len() != application.realizations.len()
            || !strictly_increasing(
                application
                    .target_inputs
                    .iter()
                    .map(|input| input.target.as_str()),
            )
        {
            return malformed(
                "layout realizations do not cover the independent complete target input roster",
            );
        }
        for (realization, input) in application
            .realizations
            .iter()
            .zip(&application.target_inputs)
        {
            if realization.target != input.target
                || realization.pointer_size != input.pointer_size
                || realization.pointer_alignment != input.pointer_alignment
                || realization.case_tag_size != input.case_tag_size
                || realization.case_tag_alignment != input.case_tag_alignment
                || realization.little_endian != input.little_endian
            {
                return malformed("layout realization changed its independent issuer target input");
            }
            keys.clear();
            let retired = &realization.schema_argument.retired_field_identities;
            validate_scope(
                module,
                realization,
                &mut keys,
                LayoutScope {
                    represented: &live_fields,
                    semantic: &live_schema,
                    inputs: &realization.schema_argument.fields,
                    retired,
                },
            )?;
            if realization.target.is_empty()
                || realization.pointer_size == 0
                || !realization.pointer_alignment.is_power_of_two()
                || realization.pointer_size % realization.pointer_alignment != 0
                || realization.case_tag_size == 0
                || !realization.case_tag_alignment.is_power_of_two()
                || realization.case_tag_size % realization.case_tag_alignment != 0
                || selected_cases.is_none()
                    && (realization.fields.len() != live_fields.len()
                        || realization
                            .fields
                            .iter()
                            .zip(&live_fields)
                            .any(|(stored, field)| stored.field != field.id))
            {
                return malformed(
                    "fixed representation changed its target input or exact semantic fields",
                );
            }
            // Schema ABI versions lock the layout shape: 4 = plain record, 5 = tagged sum,
            // 6 = overlay record. Anything else disagrees with its structural declaration.
            match (
                selected_cases,
                schema_cases,
                &realization.tagged,
                realization.schema_argument.abi_version,
            ) {
                (Some(represented), Some(semantic), Some(tagged), 5)
                    if realization.overlay_members.is_empty() =>
                {
                    if !strictly_increasing(realization.fields.iter().map(|field| field.field))
                        || represented.len() != semantic.len()
                        || represented.len() != tagged.cases.len()
                        || tagged.cases.len() > 32
                    {
                        return malformed("tagged layout does not cover its semantic cases");
                    }
                    let numbered = tagged.cases.iter().any(|row| row.identity.is_some());
                    if numbered
                        && (tagged.cases.iter().any(|row| row.identity.is_none())
                            || !strictly_increasing(
                                tagged.cases.iter().filter_map(|row| row.identity),
                            ))
                    {
                        return malformed("layout cases are not in stable number order");
                    }
                    for (position, row) in tagged.cases.iter().enumerate() {
                        let ordinal = row.ordinal as usize;
                        let Some((case, source)) =
                            represented.get(ordinal).zip(semantic.get(ordinal))
                        else {
                            return malformed("layout case ordinal is outside its schema");
                        };
                        if row.key == 0
                            || !insert_sorted_unique(&mut keys, row.key)
                            || (!numbered && ordinal != position)
                            || row
                                .identity
                                .is_some_and(|identity| retired.contains(&identity))
                            || case.id != row.record_case
                            || source.id != row.schema_case
                            || case.declaration_identity != source.declaration_identity
                            || case.fields.len() != source.fields.len()
                            || case.fields.iter().zip(&source.fields).any(|(left, right)| {
                                left.declaration_identity != right.declaration_identity
                                    || left.relevance != right.relevance
                                    || left.field_type != right.field_type
                                    || left.inline_carrier != right.inline_carrier
                            })
                        {
                            return malformed(
                                "tagged layout case differs from its semantic declaration",
                            );
                        }
                        validate_scope(
                            module,
                            realization,
                            &mut keys,
                            LayoutScope {
                                represented: &live_fields_of(&case.fields),
                                semantic: &live_fields_of(&source.fields),
                                inputs: &row.fields,
                                retired: &row.retired_payload_identities,
                            },
                        )?;
                    }
                    realization
                        .sum_geometry(fields, represented)
                        .map_err(CodecError::MalformedStructuralFoundation)?;
                    continue;
                }
                (None, None, None, 4) if realization.overlay_members.is_empty() => {}
                (None, None, None, 6) => {
                    terminal_psi::layouts::overlay::OverlayFields::default()
                        .add(record, realization)
                        .map_err(CodecError::MalformedStructuralFoundation)?;
                    if realization.overlay_members.is_empty()
                        || !strictly_increasing(
                            realization
                                .overlay_members
                                .iter()
                                .map(|member| member.field),
                        )
                        || realization
                            .overlay_members
                            .iter()
                            .any(|member| !has_realization_field(&realization.fields, member.field))
                    {
                        return malformed(
                            "overlay membership must name distinct live fields in field order",
                        );
                    }
                }
                _ => return malformed("layout schema ABI differs from its structural shape"),
            }
            let mut resolved = record.clone();
            let StructuralTypeShape::Record { fields, storage } = &mut resolved.shape else {
                unreachable!()
            };
            *storage = StructuralRecordStorage::Authored(realization.storage);
            for field in fields
                .iter_mut()
                .filter(|field| !field.relevance.is_erased())
            {
                field.storage = realization
                    .fields
                    .iter()
                    .find(|stored| stored.field == field.id)
                    .map(|stored| stored.storage.clone());
            }
            validate_catalog_type_shape(
                &StructuralCatalog::from(module),
                &resolved,
                attachments,
                realization.little_endian,
                Some(realization),
            )?;
        }
    }
    for declaration in &module.types.structural_types {
        if let StructuralTypeShape::Record {
            storage: StructuralRecordStorage::TargetLayout(application),
            ..
        }
        | StructuralTypeShape::TargetSum {
            storage: terminal_psi::StructuralSumStorage::Target(application),
            ..
        } = declaration.shape
            && !module
                .layouts
                .target_layout_applications
                .iter()
                .any(|row| row.id == application && row.record == declaration.id)
        {
            return malformed("pending record has no exact layout application");
        }
    }
    Ok(())
}

fn live_fields_of(fields: &[StructuralFieldDeclaration]) -> Vec<&StructuralFieldDeclaration> {
    fields
        .iter()
        .filter(|field| !field.relevance.is_erased())
        .collect()
}

struct LayoutScope<'a> {
    represented: &'a [&'a StructuralFieldDeclaration], // Non-erased fields on the layout record/case.
    semantic: &'a [&'a StructuralFieldDeclaration], // Matching non-erased fields on the semantic schema.
    inputs: &'a [TargetLayoutSchemaField], // Schema field arguments supplied to the layout plan.
    retired: &'a [u64],                    // Retired field numbers; must be disjoint from `inputs`.
}

fn validate_scope(
    module: &TerminalModule,
    realization: &TargetLayoutRealization,
    keys: &mut Vec<u64>,
    scope: LayoutScope<'_>,
) -> Result<(), CodecError> {
    let LayoutScope {
        represented: live_fields,
        semantic: live_schema,
        inputs,
        retired,
    } = scope;
    if inputs.len() > 32
        || retired.len() > 32
        || inputs.len() != live_fields.len()
        || live_fields.len() != live_schema.len()
    {
        return malformed("layout schema argument does not cover exact live fields");
    }
    if retired
        .iter()
        .any(|number| inputs.iter().any(|field| field.identity == Some(*number)))
    {
        return malformed("layout schema argument has conflicting retired field identities");
    }
    let carriers = schema_target_carriers(realization)?;
    let numbered = inputs.iter().any(|field| field.identity.is_some());
    if (numbered
        && (inputs.iter().any(|field| field.identity.is_none())
            || !strictly_increasing(inputs.iter().filter_map(|field| field.identity))))
        || !strictly_increasing(retired.iter().copied())
    {
        return malformed("layout schema argument is not in canonical identity order");
    }
    // `inputs.len() <= 32` above guarantees every live field index fits in a `u32` bitmask.
    let mut captured_mask: u32 = 0;
    for (ordinal, input) in inputs.iter().enumerate() {
        let Some(position) = live_fields
            .iter()
            .position(|field| field.id == input.record_field)
        else {
            return malformed("layout schema argument names an absent record field");
        };
        let bit = 1u32 << position;
        let source = live_schema[position];
        if captured_mask & bit != 0
            || (!numbered && position != ordinal)
            || input.schema_field != source.id
            || input.key == 0
            || !insert_sorted_unique(keys, input.key)
        {
            return malformed("layout schema argument has stale field correspondence");
        }
        captured_mask |= bit;
        let geometry = if let Some(scalar) = source.field_type.scalar_type() {
            terminal_semantics::scalar_field_storage_geometry(scalar, Some(carriers))
                .ok()
                .map(|(size, align)| (size, align, TargetLayoutSchemaFieldKind::Scalar))
        } else if let Some(terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity }) =
            source.field_type.byte_sequence_carrier()
        {
            Some((capacity, 1, TargetLayoutSchemaFieldKind::Repeated))
        } else {
            source
                .field_type
                .as_structural()
                .map(|child| schema_storage_layout(module, child, realization))
                .transpose()?
                .map(|(size, align)| {
                    (
                        size,
                        align,
                        if source
                            .field_type
                            .as_structural()
                            .and_then(|id| module.structural_type(id))
                            .is_some_and(|ty| {
                                matches!(ty.shape, StructuralTypeShape::FixedArray { .. })
                            })
                        {
                            TargetLayoutSchemaFieldKind::Repeated
                        } else {
                            TargetLayoutSchemaFieldKind::Nested
                        },
                    )
                })
        };
        if geometry != Some((input.byte_size, input.byte_alignment, input.kind))
            || input.byte_size == 0
        {
            return malformed("layout schema argument differs from invariant field geometry");
        }
        if schema_layout_source(module, &source.field_type, realization)? != input.layout_source {
            return malformed("layout schema argument changed its field geometry source");
        }
    }
    Ok(())
}

fn schema_storage_layout(
    module: &TerminalModule,
    identity: StructuralTypeId,
    target: &terminal_psi::TargetLayoutRealization,
) -> Result<(u64, u64), CodecError> {
    terminal_semantics::ReferenceStorageGeometry::new(
        module.types.structural_types.iter(),
        |application| {
            Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                application,
            ))
        },
    )
    .with_target_carriers(Some(schema_target_carriers(target)?))
    .with_record_storage(SchemaStorage { module, target })
    .layout(identity)
    .map_err(|error| {
        CodecError::NativeLayout(format!(
            "schema {identity:?} under target {} has no represented geometry: {error:?}",
            target.target,
        ))
    })
}

fn schema_target_carriers(
    target: &terminal_psi::TargetLayoutRealization,
) -> Result<semantic_vocabulary::TargetCarrierLayout, CodecError> {
    Ok(semantic_vocabulary::TargetCarrierLayout {
        pointer_byte_size: target.pointer_size,
        pointer_byte_alignment: target.pointer_alignment,
        descriptor_byte_size: target.pointer_size.checked_mul(2).ok_or(
            CodecError::MalformedStructuralFoundation("target descriptor footprint overflows"),
        )?,
        descriptor_byte_alignment: target.pointer_alignment,
        case_tag_byte_size: target.case_tag_size,
        case_tag_byte_alignment: target.case_tag_alignment,
    })
}

struct SchemaStorage<'module> {
    module: &'module TerminalModule, // Module owning the nested target layout catalog.
    target: &'module terminal_psi::TargetLayoutRealization, // Active target parameters used to match child layouts.
}

impl terminal_semantics::RecordStorageResolver for SchemaStorage<'_> {
    fn realization(
        &self,
        record: StructuralTypeId,
        application: terminal_psi::LayoutApplicationId,
    ) -> Result<&terminal_psi::TargetLayoutRealization, terminal_semantics::StorageGeometryError>
    {
        selected_layout_realization(self.module, record, application, self.target).ok_or(
            terminal_semantics::StorageGeometryError::UnresolvedLayout(record),
        )
    }
}

fn schema_layout_source(
    module: &TerminalModule,
    field: &terminal_psi::StructuralFieldType,
    target: &terminal_psi::TargetLayoutRealization,
) -> Result<TargetLayoutFieldLayoutSource, CodecError> {
    match terminal_semantics::schema_field_layout_source(
        module,
        field,
        &SchemaStorage { module, target },
    ) {
        Ok(source) => Ok(source),
        Err(terminal_semantics::StorageGeometryError::RecursiveType(_)) => {
            malformed("layout schema geometry source contains an array cycle")
        }
        Err(terminal_semantics::StorageGeometryError::MissingType(_)) => {
            malformed("layout schema geometry source has an absent child")
        }
        Err(terminal_semantics::StorageGeometryError::UnresolvedLayout(_)) => {
            malformed("layout schema explicit child has no matching issuer target")
        }
        Err(error) => Err(CodecError::NativeLayout(format!(
            "layout schema geometry source: {error}"
        ))),
    }
}

fn selected_layout_realization<'module>(
    module: &'module TerminalModule,
    record: StructuralTypeId,
    id: terminal_psi::LayoutApplicationId,
    target: &terminal_psi::TargetLayoutRealization,
) -> Option<&'module terminal_psi::TargetLayoutRealization> {
    module
        .layouts
        .target_layout_applications
        .iter()
        .find(|application| application.id == id && application.record == record)?
        .realizations
        .iter()
        .find(|row| {
            row.target == target.target
                && row.pointer_size == target.pointer_size
                && row.pointer_alignment == target.pointer_alignment
                && row.case_tag_size == target.case_tag_size
                && row.case_tag_alignment == target.case_tag_alignment
                && row.little_endian == target.little_endian
        })
}

#[cfg(test)]
mod tests;
