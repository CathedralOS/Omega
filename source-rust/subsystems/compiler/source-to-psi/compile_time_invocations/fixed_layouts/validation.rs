//! A policy returns ordinary data. Check every active entry against the exact
//! supplied field roster before any consumer can trust its offsets or extent.

use crate::compile_time_invocations::BuildTimeValue as Value;
use crate::source_state::data::DataDefinition;
use crate::source_state::types::PrimitiveType;
use crate::source_state::{FixedStoragePlan, PlanLaidSchemaField, TypedTrees};
use layout_plans::{LayoutFieldEntryReport, LayoutPlanReport};
use semantic_vocabulary::AuthoredFieldStorage;

pub(super) fn field<'a>(value: &'a Value, name: &str) -> Result<&'a Value, String> {
    let Value::Struct { fields, .. } = value else {
        return Err(format!("layout result `{name}` requires a record"));
    };
    let mut found = fields.iter().filter(|(candidate, _)| candidate == name);
    let (_, value) = found
        .next()
        .ok_or_else(|| format!("layout result omits `{name}`"))?;
    if found.next().is_some() {
        return Err(format!("layout result repeats `{name}`"));
    }
    Ok(value)
}

pub(super) fn count(value: &Value, name: &str) -> Result<u64, String> {
    let Value::Int(value) = value else {
        return Err(format!("layout `{name}` is not an integer"));
    };
    // These fields were returned under the actual core LayoutPlan's u64
    // declarations. The shared value boundary retains their unsigned bits
    // in an i64 container; interpreting its sign would lose the high half.
    Ok(*value as u64)
}

pub(super) struct ReturnedPlan<'a> {
    pub entries: &'a [Value],
    pub size: u64,
    pub align: u64,
}

pub(super) fn returned_plan(result: &Value) -> Result<ReturnedPlan<'_>, String> {
    let entry_count = count(field(result, "entry_count")?, "entry_count")?;
    let Value::Array(cells) = field(result, "entries")? else {
        return Err("layout entries are not an array".into());
    };
    if cells.len() != 64 {
        return Err("layout result does not retain its complete 64-entry carrier".into());
    }
    if entry_count > 64 {
        return Err(format!(
            "layout entry_count {entry_count} is outside 0..=64"
        ));
    }
    let Value::Bool(dynamic) = field(result, "size_is_dynamic")? else {
        return Err("layout size_is_dynamic is not a bool".into());
    };
    if *dynamic {
        return Err("a fixed storage application requires a fixed layout extent".into());
    }
    let size = count(field(result, "size_fixed")?, "size_fixed")?;
    let align = count(field(result, "align")?, "align")?;
    if !align.is_power_of_two() || !size.is_multiple_of(align) {
        return Err("layout size and alignment do not describe aligned fixed storage".into());
    }
    Ok(ReturnedPlan {
        entries: &cells[..entry_count as usize],
        size,
        align,
    })
}

pub(super) fn record_plan(
    typed: &TypedTrees,
    data: &DataDefinition,
    schema: &[PlanLaidSchemaField],
    plan: ReturnedPlan<'_>,
    little_endian: bool,
) -> Result<FixedStoragePlan, String> {
    let ReturnedPlan {
        entries: cells,
        size,
        align,
    } = plan;
    let entry_count = cells.len();
    let mut by_field = vec![Vec::new(); schema.len()];
    let mut groups = vec![None; schema.len()];
    for cell in cells {
        let key = count(field(cell, "key")?, "field key")?;
        let index = schema
            .iter()
            .position(|row| row.key == key)
            .ok_or_else(|| format!("layout refers to unknown field key {key}"))?;
        let representation = field(cell, "representation")?;
        if let Value::Case { variant, payload } = representation
            && variant.rsplit("::").next() == Some("Overlay")
        {
            let [(name, value)] = payload.as_slice() else {
                return Err("overlay membership needs its group".into());
            };
            if name != "group" || groups[index].replace(count(value, "group")?).is_some() {
                return Err(format!(
                    "invalid or repeated overlay group for field key {key}"
                ));
            }
        } else {
            by_field[index].push(super::placements::field_plan(representation)?);
        }
    }
    let mut report = LayoutPlanReport {
        schema_report_fingerprint:
            crate::source_state::identity::normalized_schema_report_fingerprint(typed, data),
        entries: Vec::with_capacity(entry_count),
        offsets: None,
        size: Some(size),
        align,
    };
    let mut offsets = Vec::with_capacity(schema.len());
    let mut spans = Vec::with_capacity(entry_count);
    for ((source, mut entries), group) in schema.iter().zip(by_field).zip(&groups) {
        let declared = typed
            .data_members(data)
            .iter()
            .filter_map(|member| member.as_field())
            .find(|field| field.symbol == source.schema_field)
            .ok_or("layout field no longer belongs to its semantic schema")?;
        let name = declared.name.as_str();
        entries.sort_unstable_by_key(layout_plans::layout_placement_sort_key);
        report
            .entries
            .extend(entries.into_iter().map(|placement| LayoutFieldEntryReport {
                field: name.to_owned(),
                member_identity: source.identity,
                placement,
            }));
        let storage = source.record_storage(&report, name)?;
        let key = source.key;
        match &storage {
            AuthoredFieldStorage::Direct {
                byte_offset: offset,
            } => {
                if !source.byte_alignment.is_power_of_two()
                    || source.byte_alignment > align
                    || !offset.is_multiple_of(source.byte_alignment)
                {
                    return Err(format!(
                        "layout placement of field key {key} violates its alignment"
                    ));
                }
                if offset
                    .checked_add(source.byte_size)
                    .is_none_or(|end| end > size)
                {
                    return Err(format!(
                        "layout field key {key} extends past the fixed storage size"
                    ));
                }
                offsets.push(*offset);
            }
            AuthoredFieldStorage::Fragmented(recipe) => {
                let width = match typed.primitive_type_reference(declared.type_reference) {
                    Some(PrimitiveType::Bool) => 1,
                    Some(PrimitiveType::Integer(carrier)) => carrier.width(),
                    Some(PrimitiveType::F32) => 32,
                    Some(PrimitiveType::F64) => 64,
                    _ => {
                        return Err(format!(
                            "field key {key} cannot be placed as numeric bit fragments"
                        ));
                    }
                };
                recipe
                    .validate(width, size)
                    .map_err(|reason| format!("layout field key {key}: {reason}"))?;
            }
            _ => return Err("layout field does not have a public fixed placement".into()),
        }
        spans.extend(
            occupied_bits(&storage, source.byte_size, little_endian)?
                .into_iter()
                .map(|(start, end)| (start, end, key, *group)),
        );
    }
    spans.sort_unstable();
    // A long field can overlap several shorter fields. Check each intersecting
    // pair, including fragments of the same field inside an overlay.
    for (index, &(_, end, key, group)) in spans.iter().enumerate() {
        for &(_, _, other, other_group) in spans[index + 1..].iter().take_while(|span| span.0 < end)
        {
            if key == other || group.is_none() || group != other_group {
                return Err(format!(
                    "layout placements of field keys {key} and {other} overlap"
                ));
            }
        }
    }
    report.offsets = (offsets.len() == schema.len()).then_some(offsets);
    let members: Vec<_> = schema
        .iter()
        .zip(groups)
        .filter_map(|(field, group)| Some((field.key, group?)))
        .collect();
    if members.is_empty() {
        Ok(FixedStoragePlan::Record(report))
    } else {
        Ok(FixedStoragePlan::Overlay {
            record: report,
            members,
        })
    }
}

/// Public fields and private slots may occupy disjoint bits of the same byte.
pub(super) fn occupied_bits(
    storage: &AuthoredFieldStorage,
    byte_size: u64,
    little_endian: bool,
) -> Result<Vec<(u128, u128)>, &'static str> {
    if let AuthoredFieldStorage::Fragmented(recipe) = storage {
        let mut occupied = Vec::new();
        for fragment in recipe.fragments() {
            occupied.extend(
                fragment
                    .destination_intervals(little_endian)
                    .ok_or("fragment extends past its transfer container")?,
            );
        }
        return Ok(occupied);
    }
    let start = u128::from(
        storage
            .byte_offset()
            .ok_or("contiguous field has no byte offset")?,
    ) * 8;
    Ok((byte_size != 0)
        .then_some((start, start + u128::from(byte_size) * 8))
        .into_iter()
        .collect())
}
