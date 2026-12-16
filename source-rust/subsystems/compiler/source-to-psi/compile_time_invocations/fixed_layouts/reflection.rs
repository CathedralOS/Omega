//! A policy sees the actual fields with their target-resolved extents. Schema
//! construction does not inspect source text or choose a replacement layout.

use crate::source_state::data::{DataDefinition, DataField, DataMember};
use crate::source_state::types::{PrimitiveType, TypeReferenceHandle, TypeReferenceNode};
use crate::source_state::{PlanLaidSchemaField, PlanLaidSchemaFieldKind, TypedTrees};
use layout_plans::{LayoutTargetFacts, StorageGeometry};

#[derive(Default)]
pub struct LayoutSchema {
    pub fields: Vec<PlanLaidSchemaField>,
    pub cases: Vec<LayoutCase>,
    pub retired: Vec<u64>,
}

pub struct LayoutCase {
    pub symbol: symbols::SymbolHandle,
    pub key: u64,
    pub identity: Option<u64>,
    pub ordinal: u32,
    pub fields: Vec<PlanLaidSchemaField>,
    pub retired: Vec<u64>,
}

pub(super) fn layout_schema(
    typed: &TypedTrees,
    data: &DataDefinition,
    target: &LayoutTargetFacts,
) -> Result<LayoutSchema, String> {
    if data.quotient.is_some() {
        return Err("layout reflection needs the selected quotient representation".into());
    }
    // Keys are invocation-local and shared by all scopes. Stable numbers can
    // repeat in separate payloads and are never used as lookup keys.
    let mut last_key = 0u64;
    let mut next_key = || {
        last_key = last_key
            .checked_add(1)
            .ok_or("layout schema exceeds u64 keys")?;
        Ok::<_, String>(last_key)
    };
    let mut schema = LayoutSchema {
        retired: retirements(&data.retired_identities)?,
        ..LayoutSchema::default()
    };
    for (position, member) in typed.data_members(data).iter().enumerate() {
        match member {
            DataMember::Field(field) if !field.relevance.is_erased() => {
                schema
                    .fields
                    .push(schema_field(typed, field, target, next_key()?, position)?);
            }
            DataMember::Variant(variant) => {
                let key = next_key()?;
                let payload_fields = typed.data_payload_fields(variant);
                let mut fields = Vec::with_capacity(payload_fields.len());
                for (position, field) in payload_fields
                    .iter()
                    .enumerate()
                    .filter(|(_, f)| !f.relevance.is_erased())
                {
                    fields.push(schema_field(typed, field, target, next_key()?, position)?);
                }
                let retired = retirements(&variant.retired_payload_identities)?;
                canonical_order(&mut fields, |f| f.identity, &retired)?;
                schema.cases.push(LayoutCase {
                    symbol: variant.symbol,
                    key,
                    identity: variant.identity,
                    ordinal: u32::try_from(schema.cases.len())
                        .map_err(|_| "layout case position exceeds u32")?,
                    fields,
                    retired,
                });
            }
            DataMember::Field(_) => {}
        }
    }
    canonical_order(&mut schema.fields, |f| f.identity, &schema.retired)?;
    canonical_order(&mut schema.cases, |c| c.identity, &schema.retired)?;
    Ok(schema)
}

pub(super) fn retirements(identities: &[u64]) -> Result<Vec<u64>, String> {
    let mut retired = identities.to_vec();
    if retired.len() <= 1 || retired.windows(2).all(|pair| pair[0] < pair[1]) {
        return Ok(retired);
    }
    retired.sort_unstable();
    if retired.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err("layout schema repeats a retired identity".into());
    }
    Ok(retired)
}

pub(super) fn canonical_order<T>(
    members: &mut [T],
    identity: impl Fn(&T) -> Option<u64>,
    retired: &[u64],
) -> Result<(), String> {
    let mut any_numbered = false;
    let mut any_unnumbered = false;
    let mut already_sorted = true;
    let mut prev: Option<u64> = None;
    for member in members.iter() {
        match identity(member) {
            Some(number) => {
                any_numbered = true;
                if let Some(last) = prev
                    && last > number
                {
                    already_sorted = false;
                }
                prev = Some(number);
            }
            None => any_unnumbered = true,
        }
    }
    if !any_numbered && retired.is_empty() {
        return Ok(());
    }
    if any_unnumbered {
        return Err("layout schema mixes numbered and unnumbered physical members".into());
    }
    if !already_sorted {
        members.sort_unstable_by_key(&identity);
    }
    let mut retired_cursor = 0usize;
    let mut last_id: Option<u64> = None;
    for member in members.iter() {
        let Some(number) = identity(member) else {
            continue;
        };
        if last_id == Some(number) {
            return Err("layout schema repeats a stable member identity".into());
        }
        last_id = Some(number);
        while retired_cursor < retired.len() && retired[retired_cursor] < number {
            retired_cursor += 1;
        }
        if retired_cursor < retired.len() && retired[retired_cursor] == number {
            return Err("layout schema reuses a retired member identity".into());
        }
    }
    Ok(())
}

fn schema_field(
    typed: &TypedTrees,
    field: &DataField,
    target: &LayoutTargetFacts,
    key: u64,
    position: usize,
) -> Result<PlanLaidSchemaField, String> {
    let geometry = field_geometry(typed, field.type_reference, target, 0)?;
    let reference = typed
        .type_reference_table
        .unconstrained_type_reference(field.type_reference);
    let kind = match typed.type_reference_table.type_reference(reference) {
        TypeReferenceNode::FixedArray { .. } => PlanLaidSchemaFieldKind::Repeated,
        _ if typed.primitive_type_reference(reference).is_some() => PlanLaidSchemaFieldKind::Scalar,
        _ => PlanLaidSchemaFieldKind::Nested,
    };
    Ok(PlanLaidSchemaField {
        schema_field: field.symbol,
        declaration_position: u32::try_from(position)
            .map_err(|_| "layout field position exceeds u32")?,
        key,
        identity: field.identity,
        byte_size: geometry.byte_size,
        byte_alignment: geometry.byte_alignment,
        kind,
        layout_source: typed.field_layout_source(field.type_reference),
    })
}

fn field_geometry(
    typed: &TypedTrees,
    reference: TypeReferenceHandle,
    target: &LayoutTargetFacts,
    depth: usize,
) -> Result<StorageGeometry, String> {
    if depth >= layout_plans::CONVENTIONAL_RECORD_PATH_DEPTH_LIMIT {
        return Err("layout schema exceeds the supported nested storage depth".into());
    }
    if !typed
        .type_reference_table
        .contains_type_reference(reference)
    {
        return Err("layout field lost its complete type".into());
    }
    if let Some(primitive) = typed.primitive_type_reference(reference) {
        let (byte_size, byte_alignment) = match primitive {
            PrimitiveType::UnboundedInteger(_) => {
                return Err("unbounded integer requires an explicit layout".into());
            }
            PrimitiveType::Integer(carrier) => {
                let integer = semantic_vocabulary::ClosedIntegerType::from_fixed(carrier)
                    .ok_or("layout field integer has no supported native type")?;
                return layout_planning::field_integer_geometry(integer.bits()).ok_or_else(|| {
                    "layout field integer has no established storage geometry".into()
                });
            }
            PrimitiveType::Bool => (1, 1),
            PrimitiveType::F32 => (4, 4),
            PrimitiveType::F64 => (8, 8),
            PrimitiveType::Addr => (target.pointer_size, target.pointer_alignment),
            PrimitiveType::Selector => {
                return Err("a selector has no default field representation".into());
            }
        };
        return Ok(StorageGeometry {
            byte_size,
            byte_alignment,
        });
    }
    let reference = typed
        .type_reference_table
        .unconstrained_type_reference(reference);
    if let Some(plan) = typed.plan_laid_layout_for_type(reference) {
        return plan
            .geometry_for_target(typed, Some(&target.profile))
            .ok_or("nested layout is unavailable for this exact target")?
            .validated_layout
            .extent()
            .ok_or_else(|| "dynamic nested layout has no fixed field extent".into());
    }
    if typed.layout_storage_arguments(reference).is_some() {
        return Err("nested layout policy must finish before its containing schema".into());
    }
    match typed.type_reference_table.type_reference(reference) {
        // A reference to concrete data stores a target pointer. A scalar loan
        // may also carry a storage codec; a slice carries length. Neither
        // obtains the record-reference footprint from its pointee's size.
        TypeReferenceNode::Reference { referee, .. }
            if typed
                .closed_data_field_definition(*referee)
                .is_some_and(|data| {
                    data.supply_mode == language_core::DataSupplyMode::CheckedShape
                        && data.quotient.is_none()
                        && data.package_parameters.is_empty()
                }) =>
        {
            Ok(StorageGeometry {
                byte_size: target.pointer_size,
                byte_alignment: target.pointer_alignment,
            })
        }
        TypeReferenceNode::FixedArray { element_type, .. } => {
            let element = field_geometry(typed, *element_type, target, depth + 1)?;
            let length = typed
                .closed_fixed_array_length(reference)
                .ok_or("layout array extent is not a known length")?;
            let count = u64::try_from(length).map_err(|_| "layout array extent exceeds u64")?;
            Ok(StorageGeometry {
                byte_size: element
                    .byte_size
                    .checked_mul(count)
                    .ok_or("layout array byte extent overflows")?,
                byte_alignment: element.byte_alignment,
            })
        }
        TypeReferenceNode::Unit => Ok(StorageGeometry {
            byte_size: 0,
            byte_alignment: 1,
        }),
        TypeReferenceNode::Named { .. } | TypeReferenceNode::Generic { .. } => {
            let data = typed
                .closed_data_definition(reference)
                .ok_or("layout field has no closed data definition")?;
            if data.quotient.is_some() {
                return Err("nested layout needs its selected quotient representation".into());
            }
            let mut common = Vec::new();
            let mut cases = Vec::new();
            for member in typed.data_members(data) {
                match member {
                    DataMember::Field(field) if !field.relevance.is_erased() => {
                        common.push(field_geometry(
                            typed,
                            field.type_reference,
                            target,
                            depth + 1,
                        )?);
                    }
                    DataMember::Variant(variant) => {
                        cases.push(
                            typed
                                .data_payload_fields(variant)
                                .iter()
                                .filter(|field| !field.relevance.is_erased())
                                .map(|field| {
                                    field_geometry(typed, field.type_reference, target, depth + 1)
                                })
                                .collect::<Result<Vec<_>, _>>()?,
                        );
                    }
                    DataMember::Field(_) => {}
                }
            }
            if cases.is_empty() {
                layout_plans::packing::conventional_record_geometry(common)
                    .map(|(_, geometry)| geometry)
            } else {
                layout_plans::packing::conventional_sum_geometry(
                    StorageGeometry {
                        byte_size: target.case_tag_size,
                        byte_alignment: target.case_tag_alignment,
                    },
                    common,
                    cases,
                )
                .map(|geometry| geometry.storage)
            }
            .map_err(|error| format!("nested default field geometry: {error:?}"))
        }
        _ => Err("layout field needs an established fixed representation".into()),
    }
}
