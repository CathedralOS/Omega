// Encodes a `LayoutSchema` into the fixed-capacity core `Schema` `BuildTimeValue` passed to layout policies.

use super::reflection::{LayoutCase, LayoutSchema};
use crate::compile_time_invocations::BuildTimeValue as Value;
use crate::source_state::{
    PlanLaidFieldLayoutSource, PlanLaidSchemaField, PlanLaidSchemaFieldKind,
};

// @Volatile: Must match the fixed array capacities declared in core's `Schema`
// and `SchemaCase` records (and the 64-entry check in `validation.rs`).
const FIELD_CAPACITY: usize = 64;
const CASE_PAYLOAD_CAPACITY: usize = 32;
const CASE_CAPACITY: usize = 32;

fn record<const N: usize>(name: &str, fields: [(&'static str, Value); N]) -> Value {
    let mut entries = Vec::with_capacity(N);
    for (field_name, value) in fields {
        entries.push((field_name.into(), value));
    }
    Value::Struct {
        type_name: name.into(),
        fields: entries,
    }
}

fn case(name: &str) -> Value {
    Value::Case {
        variant: name.into(),
        payload: Vec::new(),
    }
}

fn count(value: u64) -> Value {
    // The declared formal supplies signedness. BuildTimeValue carries the
    // same 64 bits for u64 and i64, including identities above i64::MAX.
    Value::Int(value as i64)
}

fn optional_identity(identity: Option<u64>) -> Value {
    match identity {
        None => case("None"),
        Some(identity) => Value::Case {
            variant: "Some".into(),
            payload: vec![("value".into(), count(identity))],
        },
    }
}

fn field(field: Option<&PlanLaidSchemaField>) -> Value {
    let key = field.map_or(0, |field| field.key);
    let size = field.map_or(0, |field| field.byte_size);
    let align = field.map_or(1, |field| field.byte_alignment);
    let identity = field.and_then(|field| field.identity);
    let kind = match field.map(|field| field.kind) {
        None | Some(PlanLaidSchemaFieldKind::Scalar) => "Scalar",
        Some(PlanLaidSchemaFieldKind::Nested) => "Nested",
        Some(PlanLaidSchemaFieldKind::Repeated) => "Repeated",
    };
    let source = match field.map(|field| field.layout_source) {
        None | Some(PlanLaidFieldLayoutSource::Default) => "Default",
        Some(PlanLaidFieldLayoutSource::Scalar) => "Scalar",
        Some(PlanLaidFieldLayoutSource::Explicit) => "Explicit",
    };
    record(
        "SchemaField",
        [
            ("key", count(key)),
            ("size", count(size)),
            ("align", count(align)),
            ("identity", optional_identity(identity)),
            ("kind", case(kind)),
            ("layout_source", case(source)),
        ],
    )
}

fn field_list(
    fields: &[PlanLaidSchemaField],
    placeholder: &Value,
    capacity: usize,
) -> Result<Value, String> {
    if fields.len() > capacity {
        return Err("layout exceeds the core Schema's complete field capacity".into());
    }
    let mut values = Vec::with_capacity(capacity);
    values.extend(fields.iter().map(|entry| field(Some(entry))));
    if values.len() < capacity {
        values.resize(capacity, placeholder.clone());
    }
    Ok(Value::Array(values))
}

fn retirements(numbers: &[u64], capacity: usize) -> Result<Value, String> {
    if numbers.len() > capacity {
        return Err("layout exceeds the core Schema's complete retirement capacity".into());
    }
    let mut values = Vec::with_capacity(capacity);
    values.extend(numbers.iter().copied().map(count));
    values.resize(capacity, count(0));
    Ok(Value::Array(values))
}

fn case_argument(member: Option<&LayoutCase>, placeholder: &Value) -> Result<Value, String> {
    let fields = member.map_or(&[][..], |case| case.fields.as_slice());
    let retired = member.map_or(&[][..], |case| case.retired.as_slice());
    Ok(record(
        "SchemaCase",
        [
            ("key", count(member.map_or(0, |case| case.key))),
            (
                "identity",
                optional_identity(member.and_then(|case| case.identity)),
            ),
            (
                "payload_fields",
                field_list(fields, placeholder, CASE_PAYLOAD_CAPACITY)?,
            ),
            ("payload_field_count", count(fields.len() as u64)),
            (
                "retired_payload_identities",
                retirements(retired, CASE_PAYLOAD_CAPACITY)?,
            ),
            (
                "retired_payload_identity_count",
                count(retired.len() as u64),
            ),
        ],
    ))
}

/// Supply a complete checked schema, including valid inactive array tails.
/// A top-level retirement belongs to the declaration's member scope.
pub(super) fn argument(schema: &LayoutSchema) -> Result<Value, String> {
    if schema.cases.len() > CASE_CAPACITY {
        return Err("layout exceeds the core Schema's complete case capacity".into());
    }
    // Inactive tail slots must still be valid `SchemaField` values (alignment 1,
    // key 0) so the policy sees a well-formed fixed array; `field_count` and
    // `case_count` mark the active prefix.
    let placeholder = field(None);
    let mut cases = Vec::with_capacity(CASE_CAPACITY);
    for case in &schema.cases {
        cases.push(case_argument(Some(case), &placeholder)?);
    }
    if cases.len() < CASE_CAPACITY {
        let empty_case = case_argument(None, &placeholder)?;
        let remaining = CASE_CAPACITY - cases.len();
        for _ in 1..remaining {
            cases.push(empty_case.clone());
        }
        cases.push(empty_case);
    }
    // Numbered schemas are canonicalized by identity. Retain the inverse
    // permutation for policies that place live fields in declaration order.
    let mut declaration_order = vec![count(0); FIELD_CAPACITY];
    for (index, field) in schema.fields.iter().enumerate() {
        let position = field.declaration_position as usize;
        if position >= schema.fields.len() || position >= FIELD_CAPACITY {
            return Err("invalid layout field declaration position".into());
        }
        declaration_order[position] = count(index as u64);
    }
    let field_retirements = if !schema.fields.is_empty() || schema.cases.is_empty() {
        schema.retired.as_slice()
    } else {
        &[]
    };
    let case_retirements = if schema.cases.is_empty() {
        &[]
    } else {
        schema.retired.as_slice()
    };
    Ok(record(
        "Schema",
        [
            (
                "fields",
                field_list(&schema.fields, &placeholder, FIELD_CAPACITY)?,
            ),
            ("field_declaration_order", Value::Array(declaration_order)),
            ("field_count", count(schema.fields.len() as u64)),
            (
                "retired_field_identities",
                retirements(field_retirements, FIELD_CAPACITY)?,
            ),
            (
                "retired_field_identity_count",
                count(field_retirements.len() as u64),
            ),
            ("cases", Value::Array(cases)),
            ("case_count", count(schema.cases.len() as u64)),
            (
                "retired_case_identities",
                retirements(case_retirements, CASE_CAPACITY)?,
            ),
            (
                "retired_case_identity_count",
                count(case_retirements.len() as u64),
            ),
        ],
    ))
}
