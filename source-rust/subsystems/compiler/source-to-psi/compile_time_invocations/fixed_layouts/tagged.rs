//! Resolve returned keys with the same invocation's target-resolved schema.
//! Non-overlap and tag uniqueness are checked after restoring semantic order.
use super::reflection::LayoutSchema;
use super::validation::{ReturnedPlan, count, field};
use crate::compile_time_invocations::BuildTimeValue as Value;
use crate::source_state::PlanLaidSchemaField;
use layout_plans::StorageGeometry;
use layout_plans::tagged::{CaseLayout, FieldRegion, TaggedSumLayout};

pub(super) fn placement(
    schema: &LayoutSchema,
    plan: &ReturnedPlan<'_>,
) -> Result<TaggedSumLayout, String> {
    let mut offsets: Vec<(u64, u64)> = Vec::new();
    let mut tags: Vec<(u64, u64)> = Vec::new();
    let mut tag_location = None;
    for cell in plan.entries {
        let key = count(field(cell, "key")?, "layout key")?;
        let Value::Case { variant, payload } = field(cell, "representation")? else {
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
                    match last_key.cmp(&key) {
                        std::cmp::Ordering::Less => tags.push((key, tag_value)),
                        std::cmp::Ordering::Equal => {
                            return Err(format!(
                                "layout specifies more than one tag for case key {key}"
                            ));
                        }
                        std::cmp::Ordering::Greater => {
                            match tags.binary_search_by_key(&key, |&(existing_key, _)| existing_key)
                            {
                                Ok(_) => {
                                    return Err(format!(
                                        "layout specifies more than one tag for case key {key}"
                                    ));
                                }
                                Err(slot) => tags.insert(slot, (key, tag_value)),
                            }
                        }
                    }
                } else {
                    tags.push((key, tag_value));
                }
            }
            ("At", [(name, offset)]) if name == "offset" => {
                let offset_value = count(offset, "field offset")?;
                if let Some(&(last_key, _)) = offsets.last() {
                    match last_key.cmp(&key) {
                        std::cmp::Ordering::Less => offsets.push((key, offset_value)),
                        std::cmp::Ordering::Equal => {
                            return Err(format!("layout places field key {key} more than once"));
                        }
                        std::cmp::Ordering::Greater => {
                            match offsets
                                .binary_search_by_key(&key, |&(existing_key, _)| existing_key)
                            {
                                Ok(_) => {
                                    return Err(format!(
                                        "layout places field key {key} more than once"
                                    ));
                                }
                                Err(slot) => offsets.insert(slot, (key, offset_value)),
                            }
                        }
                    }
                } else {
                    offsets.push((key, offset_value));
                }
            }
            _ => {
                return Err(format!(
                    "layout representation `{name}` has no established fixed-sum validation"
                ));
            }
        }
    }
    let (tag_offset, tag_bytes) = tag_location.ok_or("layout omits the case tag")?;
    let mut placed_fields = |fields: &[PlanLaidSchemaField]| -> Result<Vec<FieldRegion>, String> {
        // Geometry follows the semantic declaration order even when schema
        // enumeration follows stable numbers.
        let mut ordered = fields.iter().collect::<Vec<_>>();
        ordered.sort_unstable_by_key(|field| field.declaration_position);
        ordered
            .into_iter()
            .map(|field| {
                let offset = offsets
                    .binary_search_by_key(&field.key, |&(existing_key, _)| existing_key)
                    .ok()
                    .map(|slot| offsets.remove(slot).1)
                    .ok_or_else(|| format!("layout omits field key {}", field.key))?;
                Ok(FieldRegion {
                    offset,
                    geometry: StorageGeometry {
                        byte_size: field.byte_size,
                        byte_alignment: field.byte_alignment,
                    },
                })
            })
            .collect()
    };
    let common = placed_fields(&schema.fields)?;
    let mut cases = schema.cases.iter().collect::<Vec<_>>();
    cases.sort_unstable_by_key(|case| case.ordinal);
    let cases = cases
        .into_iter()
        .map(|case| {
            let tag = tags
                .binary_search_by_key(&case.key, |&(existing_key, _)| existing_key)
                .ok()
                .map(|slot| tags.remove(slot).1)
                .ok_or_else(|| format!("layout omits tag for case key {}", case.key))?;
            Ok::<_, String>(CaseLayout {
                tag,
                payload: placed_fields(&case.fields)?,
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    if let Some(&(key, _)) = tags.first() {
        return Err(format!(
            "layout tag key {key} does not name a case of this schema"
        ));
    }
    if let Some(&(key, _)) = offsets.first() {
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
