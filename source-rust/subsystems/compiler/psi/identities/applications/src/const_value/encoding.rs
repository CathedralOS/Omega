use super::{DecodedCanonicalConstValue, MAX_DECODE_DEPTH, byte_limit, framed, node_limit};

pub(super) fn encode(value: &DecodedCanonicalConstValue) -> Option<String> {
    node(value, 0, &mut 0, false)
}

pub(super) fn encode_declaration(value: &DecodedCanonicalConstValue) -> Option<String> {
    node(value, 0, &mut 0, true)
}

fn node(
    value: &DecodedCanonicalConstValue,
    depth: usize,
    nodes: &mut usize,
    declaration: bool,
) -> Option<String> {
    if depth >= MAX_DECODE_DEPTH || *nodes >= node_limit(declaration) {
        return None;
    }
    *nodes += 1;
    let encoding = match value {
        DecodedCanonicalConstValue::Integer {
            integer_type,
            value,
        } => {
            if !integer_type.admits(value) {
                return None;
            }
            framed("integer", [integer_type.name(), value.to_string()])
        }
        DecodedCanonicalConstValue::Boolean(value) => {
            framed("boolean", [if *value { "true" } else { "false" }])
        }
        DecodedCanonicalConstValue::Float { format, bits } if declaration => match format {
            numeric_literals::FloatFormat::F32 if *bits <= u64::from(u32::MAX) => {
                format!("float:f32:{bits:08x}")
            }
            numeric_literals::FloatFormat::F64 => format!("float:f64:{bits:016x}"),
            _ => return None,
        },
        DecodedCanonicalConstValue::Float { .. } => return None,
        DecodedCanonicalConstValue::StaticCallable {
            declaration,
            application,
            requirement,
        } => {
            if declaration.is_empty()
                || application.as_ref().is_some_and(String::is_empty)
                || requirement.as_ref().is_some_and(String::is_empty)
            {
                return None;
            }
            framed(
                "static-callable",
                [
                    declaration.as_str(),
                    application.as_deref().unwrap_or(""),
                    requirement.as_deref().unwrap_or(""),
                ],
            )
        }
        DecodedCanonicalConstValue::Array { type_name, values } => {
            let mut pieces = Vec::with_capacity(values.len() + 1);
            pieces.push(type_name.clone());
            for value in values {
                pieces.push(node(value, depth + 1, nodes, declaration)?);
            }
            framed("array", pieces)
        }
        DecodedCanonicalConstValue::Record { type_name, fields } => {
            let mut pieces = Vec::with_capacity(fields.len() * 2 + 1);
            pieces.push(type_name.clone());
            framed(
                "record",
                fields_encoding(pieces, fields, depth, nodes, declaration)?,
            )
        }
        DecodedCanonicalConstValue::Variant {
            type_name,
            case_name,
            fields,
        } => {
            let mut pieces = Vec::with_capacity(fields.len() * 2 + 2);
            pieces.push(type_name.clone());
            pieces.push(case_name.clone());
            framed(
                "variant",
                fields_encoding(pieces, fields, depth, nodes, declaration)?,
            )
        }
    };
    (encoding.len() <= byte_limit(declaration)).then_some(encoding)
}

fn fields_encoding(
    mut pieces: Vec<String>,
    fields: &[(String, DecodedCanonicalConstValue)],
    depth: usize,
    nodes: &mut usize,
    declaration: bool,
) -> Option<Vec<String>> {
    pieces.reserve(fields.len() * 2);
    for (name, value) in fields {
        pieces.push(name.clone());
        pieces.push(node(value, depth + 1, nodes, declaration)?);
    }
    Some(pieces)
}
