// Strict `BuildTimeValue` record, case, array, and boolean readers for returned domain access plans.

use crate::compile_time_invocations::BuildTimeValue;

pub(super) type Fields = [(Box<str>, BuildTimeValue)];

pub(super) fn extract_fields<'v, const N: usize>(
    fields: &'v Fields,
    names: [&str; N],
) -> Result<[&'v BuildTimeValue; N], String> {
    // Fast path when the returned record already lists fields in declared order;
    // otherwise fall back to slot-indexed matching so out-of-order fields work
    // while duplicates and unknown names still fail closed.
    if fields.len() != N {
        return Err("access-plan record differs from its complete declared field roster".into());
    }
    // Fast path when the returned record already lists fields in declared order;
    // otherwise fall back to slot-indexed matching so out-of-order fields work
    // while duplicates and unknown names still fail closed.
    if fields
        .iter()
        .zip(names)
        .all(|((key, _), name)| key.as_ref() == name)
    {
        return Ok(std::array::from_fn(|index| &fields[index].1));
    }
    let mut ordered: [Option<&'v BuildTimeValue>; N] = [None; N];
    for (key, value) in fields {
        let Some(slot) = names.iter().position(|name| *name == key.as_ref()) else {
            return Err(
                "access-plan record differs from its complete declared field roster".into(),
            );
        };
        if ordered[slot].replace(value).is_some() {
            return Err(
                "access-plan record differs from its complete declared field roster".into(),
            );
        }
    }
    Ok(std::array::from_fn(|index| {
        ordered[index].expect("all N distinct slots are populated")
    }))
}

pub(super) fn record_fields<'v, const N: usize>(
    value: &'v BuildTimeValue,
    names: [&str; N],
) -> Result<[&'v BuildTimeValue; N], String> {
    let BuildTimeValue::Struct { fields, .. } = value else {
        return Err("access-plan value is not its declared record".into());
    };
    extract_fields(fields, names)
}

pub(super) fn array(value: &BuildTimeValue) -> Result<&[BuildTimeValue], String> {
    match value {
        BuildTimeValue::Array(values) => Ok(values),
        _ => Err("access-plan value lost its complete sequence".into()),
    }
}

pub(super) fn boolean(value: &BuildTimeValue) -> Result<bool, String> {
    match value {
        BuildTimeValue::Bool(value) => Ok(*value),
        _ => Err("access-plan value lost its Boolean carrier".into()),
    }
}

pub(super) fn case(value: &BuildTimeValue) -> Result<(&str, &Fields), String> {
    match value {
        BuildTimeValue::Case { variant, payload } => Ok((variant, payload)),
        _ => Err("access-plan value lost its declared alternative".into()),
    }
}
