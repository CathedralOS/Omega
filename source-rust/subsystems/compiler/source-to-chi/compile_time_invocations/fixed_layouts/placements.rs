// Decode the active entries of a fixed LayoutPlan before applying record or sum rules.
use super::validation::{count, field_pair};
use crate::compile_time_invocations::BuildTimeValue as Value;
use layout_plans::LayoutPlacementReport;

#[derive(Debug, PartialEq, Eq)]
pub(super) enum FieldPlan {
    Place(LayoutPlacementReport),
    CaseTag { offset: u64, width: u64, value: u64 },
    Overlay { group: u64 },
}

pub(super) fn entry(cell: &Value) -> Result<(u64, FieldPlan), String> {
    let (key, representation) = field_pair(cell, "key", "representation")?;
    Ok((count(key, "layout key")?, field_plan(representation)?))
}

pub(super) fn field_plan(value: &Value) -> Result<FieldPlan, String> {
    let Value::Case { variant, payload } = value else {
        return Err("layout representation is not a FieldPlan case".into());
    };
    // Terminal projection supplies the declared case label. A qualified name
    // with the same suffix is not an alternative encoding of that label.
    let fields = |index: usize, name: &str| {
        let (_, value) = payload
            .get(index)
            .filter(|(label, _)| label.as_ref() == name)
            .or_else(|| payload.iter().find(|(label, _)| label.as_ref() == name))
            .ok_or_else(|| format!("layout FieldPlan lacks {name}"))?;
        count(value, name)
    };
    Ok(match (variant.as_ref(), payload.len()) {
        ("At", 1) => FieldPlan::Place(LayoutPlacementReport::At {
            offset: fields(0, "offset")?,
        }),
        ("Bits", 5) => FieldPlan::Place(LayoutPlacementReport::Bits {
            container: fields(0, "container")?,
            container_width: fields(1, "container_width")?,
            destination_lsb: fields(2, "destination_lsb")?,
            source_lsb: fields(3, "source_lsb")?,
            width: fields(4, "width")?,
        }),
        ("CaseTag", 3) => FieldPlan::CaseTag {
            offset: fields(0, "offset")?,
            width: fields(1, "width")?,
            value: fields(2, "value")?,
        },
        ("Overlay", 1) => FieldPlan::Overlay {
            group: fields(0, "group")?,
        },
        _ => return Err(format!("invalid fixed layout representation `{variant}`")),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn case(name: &str, values: &[(&str, i64)]) -> Value {
        Value::Case {
            variant: name.into(),
            payload: values
                .iter()
                .map(|&(key, value)| (key.into(), Value::Int(value)))
                .collect(),
        }
    }

    #[test]
    fn fixed_entries_require_exact_case_labels() {
        for (name, values, expected) in [
            (
                "At",
                &[("offset", 3)][..],
                FieldPlan::Place(LayoutPlacementReport::At { offset: 3 }),
            ),
            (
                "Overlay",
                &[("group", -1)],
                FieldPlan::Overlay { group: u64::MAX },
            ),
            (
                "CaseTag",
                &[("offset", 2), ("width", 8), ("value", 7)],
                FieldPlan::CaseTag {
                    offset: 2,
                    width: 8,
                    value: 7,
                },
            ),
            (
                "Bits",
                &[
                    ("width", 3),
                    ("container", 0),
                    ("destination_lsb", 1),
                    ("source_lsb", 2),
                    ("container_width", 8),
                ],
                FieldPlan::Place(LayoutPlacementReport::Bits {
                    container: 0,
                    container_width: 8,
                    destination_lsb: 1,
                    source_lsb: 2,
                    width: 3,
                }),
            ),
        ] {
            assert_eq!(field_plan(&case(name, values)).unwrap(), expected);
            assert!(field_plan(&case(&format!("Other::{name}"), values)).is_err());
        }
    }

    #[test]
    fn fixed_entries_require_the_declared_payload() {
        assert!(field_plan(&case("At", &[("offset", 0), ("offset", 1)])).is_err());
        assert!(
            field_plan(&case(
                "CaseTag",
                &[("offset", 0), ("width", 8), ("width", 7)]
            ))
            .is_err()
        );
        assert!(field_plan(&case("Overlay", &[("offset", 1)])).is_err());
        assert!(field_plan(&case("Varint", &[("tag", 1)])).is_err());
    }
}
