//! Decode returned fixed-layout field placement values.

use crate::compile_time_invocations::BuildTimeValue;
use layout_plans::LayoutPlacementReport;

pub(super) fn placement(value: &BuildTimeValue) -> Result<LayoutPlacementReport, String> {
    if let BuildTimeValue::Int(_) = value {
        return Ok(LayoutPlacementReport::At {
            offset: super::validation::count(value, "offset")?,
        });
    }
    field_plan(value)
}

/// Decode the placement value returned by an executed public or private policy entry.
pub(super) fn field_plan(value: &BuildTimeValue) -> Result<LayoutPlacementReport, String> {
    let BuildTimeValue::Case { variant, payload } = value else {
        return Err("layout field representation is not a FieldPlan case".into());
    };
    let field = |name| {
        payload
            .iter()
            .find(|(label, _)| label == name)
            .ok_or_else(|| format!("layout FieldPlan lacks {name}"))
            .and_then(|(_, value)| super::validation::count(value, name))
    };
    let variant = variant.rsplit("::").next().unwrap_or(variant);
    match (variant, payload.as_slice()) {
        ("At", [(label, offset)]) if label == "offset" => Ok(LayoutPlacementReport::At {
            offset: super::validation::count(offset, "offset")?,
        }),
        ("At", _) if payload.len() == 1 => Ok(LayoutPlacementReport::At {
            offset: field("offset")?,
        }),
        ("Bits", [(k0, v0), (k1, v1), (k2, v2), (k3, v3), (k4, v4)])
            if k0 == "container"
                && k1 == "container_width"
                && k2 == "destination_lsb"
                && k3 == "source_lsb"
                && k4 == "width" =>
        {
            Ok(LayoutPlacementReport::Bits {
                container: super::validation::count(v0, "container")?,
                container_width: super::validation::count(v1, "container_width")?,
                destination_lsb: super::validation::count(v2, "destination_lsb")?,
                source_lsb: super::validation::count(v3, "source_lsb")?,
                width: super::validation::count(v4, "width")?,
            })
        }
        ("Bits", _) if payload.len() == 5 => Ok(LayoutPlacementReport::Bits {
            container: field("container")?,
            container_width: field("container_width")?,
            destination_lsb: field("destination_lsb")?,
            source_lsb: field("source_lsb")?,
            width: field("width")?,
        }),
        _ => Err(format!(
            "layout representation `{variant}` has no established fixed-field validation"
        )),
    }
}
