// Encodes `DecodedCanonicalConstValue` trees into the canonical length-prefixed
// string format under either application-key or declaration size/node bounds.
use std::fmt::Write as _;

use super::{DecodedCanonicalConstValue, MAX_DECODE_DEPTH, byte_limit, node_limit};

pub(super) fn encode(value: &DecodedCanonicalConstValue) -> Option<String> {
    encode_with_mode(value, false)
}

pub(super) fn encode_declaration(value: &DecodedCanonicalConstValue) -> Option<String> {
    encode_with_mode(value, true)
}

fn encode_with_mode(value: &DecodedCanonicalConstValue, declaration: bool) -> Option<String> {
    let mut output = String::new();
    let mut pool = Vec::new();
    encode_node(value, 0, &mut 0, declaration, &mut output, &mut pool)?;
    Some(output)
}

#[inline]
fn push_framed_piece(output: &mut String, piece: &str) {
    let _ = write!(output, "{}:{piece}", piece.len());
}

fn encode_node(
    value: &DecodedCanonicalConstValue,
    depth: usize,
    nodes: &mut usize,
    declaration: bool,
    output: &mut String,
    pool: &mut Vec<String>,
) -> Option<()> {
    let limit = byte_limit(declaration);
    if depth >= MAX_DECODE_DEPTH || *nodes >= node_limit(declaration) {
        return None;
    }
    *nodes += 1;
    match value {
        DecodedCanonicalConstValue::Integer {
            integer_type,
            value,
        } => {
            if !integer_type.admits(value) {
                return None;
            }
            let type_name = integer_type.name();
            let spelling = value.to_string();
            output.push_str("integer");
            push_framed_piece(output, &type_name);
            push_framed_piece(output, &spelling);
        }
        DecodedCanonicalConstValue::Boolean(value) => {
            output.push_str(if *value {
                "boolean4:true"
            } else {
                "boolean5:false"
            });
        }
        DecodedCanonicalConstValue::Float { format, bits } if declaration => match format {
            numeric_literals::FloatFormat::F32 if *bits <= u64::from(u32::MAX) => {
                let _ = write!(output, "float:f32:{bits:08x}");
            }
            numeric_literals::FloatFormat::F64 => {
                let _ = write!(output, "float:f64:{bits:016x}");
            }
            _ => return None,
        },
        DecodedCanonicalConstValue::Float { .. } => return None,
        DecodedCanonicalConstValue::StaticCallable {
            declaration,
            application,
            requirement,
        } => {
            if declaration.is_empty()
                || application.as_deref().is_some_and(str::is_empty)
                || requirement.as_deref().is_some_and(str::is_empty)
            {
                return None;
            }
            output.push_str("static-callable");
            push_framed_piece(output, declaration);
            push_framed_piece(output, application.as_deref().unwrap_or(""));
            push_framed_piece(output, requirement.as_deref().unwrap_or(""));
        }
        DecodedCanonicalConstValue::Array { type_name, values } => {
            output.push_str("array");
            push_framed_piece(output, type_name);
            if output.len() > limit {
                return None;
            }
            // Reuse one scratch `String` per nesting depth across sibling
            // elements to avoid per-element heap allocations.
            let mut child_buffer = pool.pop().unwrap_or_default();
            for element in values {
                child_buffer.clear();
                encode_node(
                    element,
                    depth + 1,
                    nodes,
                    declaration,
                    &mut child_buffer,
                    pool,
                )?;
                push_framed_piece(output, &child_buffer);
                if output.len() > limit {
                    pool.push(child_buffer);
                    return None;
                }
            }
            pool.push(child_buffer);
        }
        DecodedCanonicalConstValue::Record { type_name, fields } => {
            output.push_str("record");
            push_framed_piece(output, type_name);
            if output.len() > limit {
                return None;
            }
            encode_fields(fields, depth, nodes, declaration, limit, output, pool)?;
        }
        DecodedCanonicalConstValue::Variant {
            type_name,
            case_name,
            fields,
        } => {
            output.push_str("variant");
            push_framed_piece(output, type_name);
            push_framed_piece(output, case_name);
            if output.len() > limit {
                return None;
            }
            encode_fields(fields, depth, nodes, declaration, limit, output, pool)?;
        }
    }
    (output.len() <= limit).then_some(())
}

fn encode_fields(
    fields: &[(Box<str>, DecodedCanonicalConstValue)],
    depth: usize,
    nodes: &mut usize,
    declaration: bool,
    limit: usize,
    output: &mut String,
    pool: &mut Vec<String>,
) -> Option<()> {
    let mut child_buffer = pool.pop().unwrap_or_default();
    for (field_name, field_value) in fields {
        push_framed_piece(output, field_name);
        if output.len() > limit {
            pool.push(child_buffer);
            return None;
        }
        child_buffer.clear();
        encode_node(
            field_value,
            depth + 1,
            nodes,
            declaration,
            &mut child_buffer,
            pool,
        )?;
        push_framed_piece(output, &child_buffer);
        if output.len() > limit {
            pool.push(child_buffer);
            return None;
        }
    }
    pool.push(child_buffer);
    Some(())
}
