// Validates returned `LayoutPlan` records (entry count, fixed extent, power-of-two alignment) before field placement checks.

use crate::compile_time_invocations::BuildTimeValue as Value;

pub(super) fn field<'a>(value: &'a Value, name: &str) -> Result<&'a Value, String> {
    let Value::Struct { fields, .. } = value else {
        return Err(format!("layout result `{name}` requires a record"));
    };
    let mut found = fields
        .iter()
        .filter(|(candidate, _)| candidate.as_ref() == name);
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
        && a_name.as_ref() == first
        && b_name.as_ref() == second
    {
        return Ok((a_val, b_val));
    }
    let mut first_val = None;
    let mut second_val = None;
    for (candidate, candidate_val) in fields {
        if candidate.as_ref() == first {
            if first_val.replace(candidate_val).is_some() {
                return Err(format!("layout result repeats `{first}`"));
            }
        } else if candidate.as_ref() == second && second_val.replace(candidate_val).is_some() {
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
    pub entries: &'a [Value], // Active prefix (`..entry_count`) of the 64-element `entries` array.
    pub size: u64,            // Fixed byte size, guaranteed to be a multiple of `align`.
    pub align: u64,           // Guaranteed power of two.
}

pub(super) fn returned_plan(result: &Value) -> Result<ReturnedPlan<'_>, String> {
    let entry_count = count(field(result, "entry_count")?, "entry_count")?;
    let Value::Array(cells) = field(result, "entries")? else {
        return Err("layout entries are not an array".into());
    };
    // @Volatile: 64 matches `FIELD_CAPACITY` in `schema.rs` and core's `LayoutPlan`.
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
