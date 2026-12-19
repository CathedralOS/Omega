//! Resolve returned keys with the same invocation's target-resolved schema.
//! Non-overlap and tag uniqueness are checked after restoring semantic order.
use super::reflection::LayoutSchema;
use super::validation::{ReturnedPlan, count, field_pair};
use crate::compile_time_invocations::BuildTimeValue as Value;
use crate::source_state::PlanLaidSchemaField;
use layout_plans::StorageGeometry;
use layout_plans::tagged::{CaseLayout, FieldRegion, TaggedSumLayout};

pub(super) fn placement(
    schema: &LayoutSchema,
    plan: &ReturnedPlan<'_>,
) -> Result<TaggedSumLayout, String> {
    let mut offsets: Vec<(u64, u64)> = Vec::with_capacity(plan.entries.len());
    let mut tags: Vec<(u64, u64)> = Vec::with_capacity(schema.cases.len());
    let mut offsets_sorted = true;
    let mut tags_sorted = true;
    let mut tag_location = None;
    for cell in plan.entries {
        let (key_value, representation) = field_pair(cell, "key", "representation")?;
        let key = count(key_value, "layout key")?;
        let Value::Case { variant, payload } = representation else {
            return Err("layout representation is not a FieldPlan case".into());
        };
        let name = variant.rsplit("::").next().unwrap_or(variant.as_str());
        match (name, payload.as_slice()) {
            ("CaseTag", [(offset, start), (width, bits), (value, tag)])
                if offset == "offset" && width == "width" && value == "value" =>
            {
                let bits = count(bits, "tag width")?;
                if !(8..=64).contains(&bits) || !bits.is_multiple_of(8) {
                    return Err("layout tag width must describe one to eight whole bytes".into());
                }
                let location = (count(start, "tag offset")?, bits / 8);
                if tag_location
                    .replace(location)
                    .is_some_and(|other| other != location)
                {
                    return Err("layout cases specify different tag locations or widths".into());
                }
                let tag_value = count(tag, "tag value")?;
                if let Some(&(last_key, _)) = tags.last() {
                    if last_key == key {
                        return Err(format!(
                            "layout specifies more than one tag for case key {key}"
                        ));
                    }
                    if last_key > key {
                        tags_sorted = false;
                    }
                }
                tags.push((key, tag_value));
            }
            ("At", [(name, offset)]) if name == "offset" => {
                let offset_value = count(offset, "field offset")?;
                if let Some(&(last_key, _)) = offsets.last() {
                    if last_key == key {
                        return Err(format!("layout places field key {key} more than once"));
                    }
                    if last_key > key {
                        offsets_sorted = false;
                    }
                }
                offsets.push((key, offset_value));
            }
            _ => {
                return Err(format!(
                    "layout representation `{name}` has no established fixed-sum validation"
                ));
            }
        }
    }
    if !tags_sorted {
        tags.sort_unstable_by_key(|&(key, _)| key);
        if let Some(pair) = tags.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            let key = pair[0].0;
            return Err(format!(
                "layout specifies more than one tag for case key {key}"
            ));
        }
    }
    if !offsets_sorted {
        offsets.sort_unstable_by_key(|&(key, _)| key);
        if let Some(pair) = offsets.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            let key = pair[0].0;
            return Err(format!("layout places field key {key} more than once"));
        }
    }
    let (tag_offset, tag_bytes) = tag_location.ok_or("layout omits the case tag")?;
    let mut used_offsets = vec![false; offsets.len()];
    let mut used_tags = vec![false; tags.len()];
    let mut placed_fields = |fields: &[PlanLaidSchemaField]| -> Result<Vec<FieldRegion>, String> {
        if fields.is_empty() {
            return Ok(Vec::new());
        }
        let place_one = |field: &PlanLaidSchemaField| -> Result<FieldRegion, String> {
            let slot = offsets
                .binary_search_by_key(&field.key, |&(existing_key, _)| existing_key)
                .ok()
                .filter(|&slot| !used_offsets[slot])
                .ok_or_else(|| format!("layout omits field key {}", field.key))?;
            used_offsets[slot] = true;
            let offset = offsets[slot].1;
            Ok(FieldRegion {
                offset,
                geometry: StorageGeometry {
                    byte_size: field.byte_size,
                    byte_alignment: field.byte_alignment,
                },
            })
        };
        // Geometry follows the semantic declaration order even when schema
        // enumeration follows stable numbers.
        if fields
            .windows(2)
            .all(|pair| pair[0].declaration_position <= pair[1].declaration_position)
        {
            return fields.iter().map(place_one).collect();
        }
        let mut ordered = fields.iter().collect::<Vec<_>>();
        ordered.sort_unstable_by_key(|field| field.declaration_position);
        ordered.into_iter().map(place_one).collect()
    };
    let common = placed_fields(&schema.fields)?;
    let mut place_case = |case: &super::reflection::LayoutCase| -> Result<CaseLayout, String> {
        let slot = tags
            .binary_search_by_key(&case.key, |&(existing_key, _)| existing_key)
            .ok()
            .filter(|&slot| !used_tags[slot])
            .ok_or_else(|| format!("layout omits tag for case key {}", case.key))?;
        used_tags[slot] = true;
        let tag = tags[slot].1;
        Ok(CaseLayout {
            tag,
            payload: placed_fields(&case.fields)?,
        })
    };
    let cases = if schema
        .cases
        .windows(2)
        .all(|pair| pair[0].ordinal <= pair[1].ordinal)
    {
        schema
            .cases
            .iter()
            .map(&mut place_case)
            .collect::<Result<Vec<_>, _>>()?
    } else {
        let mut ordered_cases = schema.cases.iter().collect::<Vec<_>>();
        ordered_cases.sort_unstable_by_key(|case| case.ordinal);
        ordered_cases
            .into_iter()
            .map(&mut place_case)
            .collect::<Result<Vec<_>, _>>()?
    };
    if let Some(&(key, _)) = tags
        .iter()
        .zip(&used_tags)
        .find_map(|(entry, &used)| (!used).then_some(entry))
    {
        return Err(format!(
            "layout tag key {key} does not name a case of this schema"
        ));
    }
    if let Some(&(key, _)) = offsets
        .iter()
        .zip(&used_offsets)
        .find_map(|(entry, &used)| (!used).then_some(entry))
    {
        return Err(format!(
            "layout field key {key} does not name a field of this schema"
        ));
    }
    let placement = TaggedSumLayout {
        storage: StorageGeometry {
            byte_size: plan.size,
            byte_alignment: plan.align,
        },
        // A physical tag is transferred as bytes; the plan can place it at any byte.
        tag: FieldRegion {
            offset: tag_offset,
            geometry: StorageGeometry {
                byte_size: tag_bytes,
                byte_alignment: 1,
            },
        },
        common,
        cases,
    };
    placement.validate().map_err(|error| error.message())?;
    Ok(placement)
}
