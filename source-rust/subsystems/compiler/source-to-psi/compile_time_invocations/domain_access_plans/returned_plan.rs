//! Pure `BuildTimeValue` field/case/array/scalar decoders shared by side-table and legacy access-plan decoding.

use crate::compile_time_invocations::BuildTimeValue;

pub(super) type Fields = [(String, BuildTimeValue)];

pub(super) fn require_empty_roster(fields: &Fields) -> Result<(), String> {
    if !fields.is_empty() {
        return Err("access-plan record differs from its complete declared field roster".into());
    }
    Ok(())
}

pub(super) fn extract_fields<'v, const N: usize>(
    fields: &'v Fields,
    names: [&str; N],
) -> Result<[&'v BuildTimeValue; N], String> {
    if fields.len() != N {
        return Err("access-plan record differs from its complete declared field roster".into());
    }
    if fields
        .iter()
        .zip(names)
        .all(|((key, _), name)| key.as_str() == name)
    {
        return Ok(std::array::from_fn(|index| &fields[index].1));
    }
    let mut ordered: [Option<&'v BuildTimeValue>; N] = [None; N];
    for (key, value) in fields {
        let Some(slot) = names.iter().position(|name| *name == key.as_str()) else {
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

pub(super) fn bytes(value: &BuildTimeValue) -> Result<&[u8], String> {
    match value {
        BuildTimeValue::Text(value) => Ok(value),
        _ => Err("declaration description lost its immutable byte contents".into()),
    }
}

pub(super) fn word(value: &BuildTimeValue) -> Result<u64, String> {
    match value {
        BuildTimeValue::Int(value) => Ok(*value as u64),
        _ => Err("access-plan value lost its unsigned scalar carrier".into()),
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
