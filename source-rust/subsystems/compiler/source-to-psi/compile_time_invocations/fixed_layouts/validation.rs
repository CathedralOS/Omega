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

pub(super) fn field_pair<'a>(
    value: &'a Value,
    first: &str,
    second: &str,
) -> Result<(&'a Value, &'a Value), String> {
    let Value::Struct { fields, .. } = value else {
        return Err(format!("layout result `{first}` requires a record"));
    };
    if let [(a_name, a_val), (b_name, b_val)] = fields.as_slice()
        && a_name == first
        && b_name == second
    {
        return Ok((a_val, b_val));
    }
    let mut first_val = None;
    let mut second_val = None;
    for (candidate, candidate_val) in fields {
        if candidate == first {
            if first_val.replace(candidate_val).is_some() {
                return Err(format!("layout result repeats `{first}`"));
            }
        } else if candidate == second && second_val.replace(candidate_val).is_some() {
            return Err(format!("layout result repeats `{second}`"));
        }
    }
    let first_val = first_val.ok_or_else(|| format!("layout result omits `{first}`"))?;
    let second_val = second_val.ok_or_else(|| format!("layout result omits `{second}`"))?;
    Ok((first_val, second_val))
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
        return Err("layout result is missing its full 64-entry array".into());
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
    let schema_by_key = if schema.windows(2).all(|pair| pair[0].key < pair[1].key) {
        None
    } else {
        let mut by_key: Vec<(u64, usize)> = schema
            .iter()
            .enumerate()
            .map(|(index, row)| (row.key, index))
            .collect();
        by_key.sort_unstable_by_key(|&(key, _)| key);
        Some(by_key)
    };
    let mut field_entries: Vec<(usize, layout_plans::LayoutPlacementReport)> =
        Vec::with_capacity(entry_count);
    let mut groups: Vec<Option<u64>> = Vec::new();
    for cell in cells {
        let (key_value, representation) = field_pair(cell, "key", "representation")?;
        let key = count(key_value, "field key")?;
        let index = match &schema_by_key {
            None => schema
                .binary_search_by_key(&key, |row| row.key)
                .map_err(|_| format!("layout refers to unknown field key {key}"))?,
            Some(by_key) => by_key
                .binary_search_by_key(&key, |&(candidate, _)| candidate)
                .map(|slot| by_key[slot].1)
                .map_err(|_| format!("layout refers to unknown field key {key}"))?,
        };
        if let Value::Case { variant, payload } = representation
            && variant.rsplit("::").next() == Some("Overlay")
        {
            let [(name, value)] = payload.as_slice() else {
                return Err("overlay membership needs its group".into());
            };
            if groups.is_empty() {
                groups.resize(schema.len(), None);
            }
            if name != "group" || groups[index].replace(count(value, "group")?).is_some() {
                return Err(format!(
                    "invalid or repeated overlay group for field key {key}"
                ));
            }
        } else {
            field_entries.push((index, super::placements::field_plan(representation)?));
        }
    }
    if field_entries.len() > 1
        && !field_entries.is_sorted_by_key(|(field_index, placement)| {
            (
                *field_index,
                layout_plans::layout_placement_sort_key(placement),
            )
        })
    {
        field_entries.sort_unstable_by_key(|(field_index, placement)| {
            (
                *field_index,
                layout_plans::layout_placement_sort_key(placement),
            )
        });
    }
    let data_members = typed.data_members(data);
    let mut declared_by_symbol: Option<Vec<((u32, u32), &crate::source_state::data::DataField)>> =
        None;
    let mut report = LayoutPlanReport {
        schema_report_fingerprint:
            crate::source_state::identity::normalized_schema_report_fingerprint(typed, data),
        entries: Vec::with_capacity(field_entries.len()),
        offsets: None,
        size: Some(size),
        align,
    };
    let mut offsets = Vec::with_capacity(schema.len());
    let mut spans = Vec::with_capacity(entry_count);
    let mut fe_cursor = 0usize;
    for (field_index, source) in schema.iter().enumerate() {
        let group = groups.get(field_index).copied().flatten();
        let declared = match data_members
            .get(source.declaration_position as usize)
            .and_then(|member| member.as_field())
            .filter(|field| field.symbol == source.schema_field)
        {
            Some(field) => field,
            None => {
                let by_symbol = declared_by_symbol.get_or_insert_with(|| {
                    let mut rows: Vec<_> = data_members
                        .iter()
                        .filter_map(|member| member.as_field())
                        .map(|field| {
                            (
                                (field.symbol.arena_index(), field.symbol.generation()),
                                field,
                            )
                        })
                        .collect();
                    rows.sort_unstable_by_key(|&(key, _)| key);
                    rows
                });
                let sym_key = (
                    source.schema_field.arena_index(),
                    source.schema_field.generation(),
                );
                by_symbol
                    .binary_search_by_key(&sym_key, |&(candidate, _)| candidate)
                    .map(|slot| by_symbol[slot].1)
                    .map_err(|_| "layout field no longer belongs to its semantic schema")?
            }
        };
        let name = declared.name.as_str();
        while fe_cursor < field_entries.len() && field_entries[fe_cursor].0 == field_index {
            report.entries.push(LayoutFieldEntryReport {
                field: name.to_owned(),
                member_identity: source.identity,
                placement: field_entries[fe_cursor].1,
            });
            fe_cursor += 1;
        }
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
            storage
                .occupied_bits(source.byte_size, little_endian)?
                .into_iter()
                .map(|(start, end)| layout_plans::overlay::FieldBits {
                    start,
                    end,
                    field: key,
                    group,
                }),
        );
    }
    if let Some((first, second)) = layout_plans::overlay::conflicting_fields(&mut spans) {
        return Err(format!(
            "layout placements of field keys {first} and {second} overlap"
        ));
    }
    report.offsets = (offsets.len() == schema.len()).then_some(offsets);
    if groups.is_empty() {
        return Ok(FixedStoragePlan::Record(report));
    }
    let members: Vec<_> = schema
        .iter()
        .zip(groups)
        .filter_map(|(field, group)| Some((field.key, group?)))
        .collect();
    Ok(FixedStoragePlan::Overlay {
        record: report,
        members,
    })
}
