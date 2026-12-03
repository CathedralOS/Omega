//! Resolve returned keys with the same invocation's target-resolved schema.
//! Non-overlap and tag uniqueness are checked after restoring semantic order.
use super::reflection::LayoutSchema;
use super::validation::{ReturnedPlan, count, field};
use crate::compile_time_invocations::BuildTimeValue as Value;
use crate::source_state::PlanLaidSchemaField;
use layout_plans::StorageGeometry;
use layout_plans::tagged::{PlacedCase, PlacedField, TaggedSumPlacement};
use std::collections::BTreeMap;

pub(super) fn placement(
    schema: &LayoutSchema,
    plan: &ReturnedPlan<'_>,
) -> Result<TaggedSumPlacement, String> {
    let mut offsets = BTreeMap::new();
    let mut tags = BTreeMap::new();
    let mut tag_location = None;
    for cell in plan.entries {
        let key = count(field(cell, "key")?, "layout key")?;
        let Value::Case { variant, payload } = field(cell, "representation")? else {
            return Err("layout representation is not a FieldPlan case".into());
        };
        let name = variant.rsplit("::").next().unwrap_or(variant);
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
                if tags.insert(key, count(tag, "tag value")?).is_some() {
                    return Err(format!(
                        "layout specifies more than one tag for case key {key}"
                    ));
                }
            }
            ("At", [(name, offset)]) if name == "offset" => {
                if offsets
                    .insert(key, count(offset, "field offset")?)
                    .is_some()
                {
                    return Err(format!("layout places field key {key} more than once"));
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
    let mut placed_fields = |fields: &[PlanLaidSchemaField]| -> Result<Vec<PlacedField>, String> {
        // Schema enumeration may be sorted by stable number. Keys were
        // issued in source order, the order of structural field coordinates.
        let mut ordered = fields.iter().collect::<Vec<_>>();
        ordered.sort_unstable_by_key(|field| field.key);
        ordered
            .into_iter()
            .map(|field| {
                Ok(PlacedField {
                    offset: offsets
                        .remove(&field.key)
                        .ok_or_else(|| format!("layout omits field key {}", field.key))?,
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
            Ok::<_, String>(PlacedCase {
                tag: tags
                    .remove(&case.key)
                    .ok_or_else(|| format!("layout omits tag for case key {}", case.key))?,
                payload: placed_fields(&case.fields)?,
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    if let Some(key) = tags.keys().next() {
        return Err(format!(
            "layout tag key {key} does not name a case of this schema"
        ));
    }
    if let Some(key) = offsets.keys().next() {
        return Err(format!(
            "layout field key {key} does not name a field of this schema"
        ));
    }
    let placement = TaggedSumPlacement {
        storage: StorageGeometry {
            byte_size: plan.size,
            byte_alignment: plan.align,
        },
        // A physical tag is transferred as bytes; the plan can place it at any byte.
        tag: PlacedField {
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
