// Byte-level staging and decoding of admitted `LayoutPlanReport` records for aggregate and scalar
// storage.
//
// `stage_aggregate_layout` validates field identities and schema coverage up front, zeroes the
// `[..byte_len]` prefix for deterministic padding, and then runs two passes: whole and repeated
// `At` placements write directly while marking byte occupancy (`occupied`), and any `Bits` scalar
// placements are deferred to a second pass that checks both `occupied` and a per-byte bitmask
// (`fragment_bits`) in physical byte order so neither whole extents nor bit fragments can overlap
// across container widths or endiannesses. Scalar decoding (`decode_single_scalar_entries`,
// `decode_scalar_layout`) accumulates a `covered` bitmask and requires `covered == low_mask(width_bits)`
// so partial or overlapping fragment sets fail closed.
//
// Scope boundary: this module only interprets admitted layout records to read, stage, and write
// storage bytes; it never chooses a layout, activates source, or generates executable code.
// Single-field scalar staging and aggregate field decoding live in `field_codec.rs`, and
// endian-aware container read-modify-write helpers live in `fragment_writes.rs`.
//
// Provenance: contract and replay-fingerprint tests live in `contract_tests.rs`; single-field
// codec tests live in `field_codec.rs`.

#![forbid(unsafe_code)]

pub(crate) use field_codec::{decode_aggregate_field_into, stage_scalar_field};

#[cfg(test)]
use layout_plans::test_support;

#[cfg(test)]
mod contract_tests;

mod field_codec;

mod fragment_writes;

use layout_plans::MaterializationDiagnostic;

use fragment_writes::{
    apply_fragment, container_range, low_mask, read_container, scalar_fragment, validate_fragment,
};
#[cfg(test)]
use layout_plans::LayoutPlacementReport;
#[cfg(test)]
use layout_plans::field_identities::{
    index_supplied_fields, materialization_field_key, planned_entries_by_key,
    validate_materialization_field_identities, validate_supplied_field_coverage,
};
use layout_plans::field_values::ScalarFieldValue;
#[cfg(test)]
use layout_plans::field_values::{
    AggregateFieldSchema, AggregateFieldShape, AggregateFieldValue, ScalarFieldSchema,
};
use layout_plans::{ByteOrder, LayoutFieldEntryReport, LayoutPlanReport};

#[cfg(test)]
fn checked_buffer_len(
    layout: &LayoutPlanReport,
    actual: usize,
    materialization: &str,
    buffer_role: &str,
) -> Result<usize, MaterializationDiagnostic> {
    let byte_len = fixed_layout_byte_len(layout, materialization)?;
    if actual < byte_len {
        return Err(MaterializationDiagnostic(
            format!("{materialization} needs {byte_len} bytes, {buffer_role} has {actual}").into(),
        ));
    }
    Ok(byte_len)
}

#[cfg(test)]
fn checked_aggregate_bytes<'a, Bytes: AsRef<[u8]>>(
    field_name: &str,
    schema: &AggregateFieldSchema,
    value: &'a AggregateFieldValue<Bytes>,
) -> Result<(&'a [u8], usize), MaterializationDiagnostic> {
    let expected_size = usize::try_from(schema.byte_size).map_err(|_| {
        MaterializationDiagnostic(
            format!(
                "aggregate field `{field_name}` extent cannot be represented on this compiler host"
            )
            .into(),
        )
    })?;
    let bytes = value.bytes.as_ref();
    if bytes.len() != expected_size {
        return Err(MaterializationDiagnostic(
            format!(
                "aggregate field `{field_name}` supplies {} bytes, but its compiler-derived extent is {expected_size}",
                bytes.len()
            )
            .into(),
        ));
    }
    Ok((bytes, expected_size))
}

pub(crate) fn fixed_layout_byte_len(
    layout: &LayoutPlanReport,
    materialization: &str,
) -> Result<usize, MaterializationDiagnostic> {
    layout
        .size
        .ok_or_else(|| {
            MaterializationDiagnostic(
                format!("{materialization} requires a fixed-size layout plan").into(),
            )
        })
        .and_then(|size| {
            usize::try_from(size).map_err(|_| {
                MaterializationDiagnostic(
                    format!("fixed layout size {size} cannot be represented on this compiler host")
                        .into(),
                )
            })
        })
}

#[cfg(test)]
pub fn stage_aggregate_layout<Bytes: AsRef<[u8]>>(
    layout: &LayoutPlanReport,
    fields: &[AggregateFieldSchema],
    values: &[AggregateFieldValue<Bytes>],
    byte_order: ByteOrder,
    destination: &mut [u8],
) -> Result<(), MaterializationDiagnostic> {
    let byte_len = checked_buffer_len(
        layout,
        destination.len(),
        "aggregate materialization",
        "destination",
    )?;
    validate_materialization_field_identities(layout)?;
    let schemas = index_supplied_fields(
        fields,
        "aggregate",
        "declared",
        |field: &AggregateFieldSchema| (field.field.as_ref(), field.member_identity),
    )?;
    let supplied = index_supplied_fields(
        values,
        "aggregate",
        "supplied",
        |value: &AggregateFieldValue<Bytes>| (value.field.as_ref(), None),
    )?;
    validate_supplied_field_coverage(
        layout,
        &schemas,
        "aggregate schema extent",
        "aggregate schema field",
    )?;
    if let Some(field) = fields
        .iter()
        .find(|field| supplied.named(field.field.as_ref()).is_none())
    {
        return Err(MaterializationDiagnostic(
            format!(
                "layout field `{}` has no supplied aggregate value",
                field.field
            )
            .into(),
        ));
    }
    if let Some(field) = supplied
        .names()
        .find(|field| schemas.named(field).is_none())
    {
        return Err(MaterializationDiagnostic(
            format!("supplied aggregate field `{field}` has no compiler-derived aggregate schema")
                .into(),
        ));
    }
    let mut planned = planned_entries_by_key(layout);

    let staged = &mut destination[..byte_len];
    staged.fill(0);
    let mut occupied = vec![false; byte_len];
    let mut deferred_scalars = Vec::new();
    let mut deferred_fragments = Vec::new();
    for (field_key, schema) in schemas.fields_by_key() {
        let field_name = schema.field.as_ref();
        let entries = planned
            .get_mut(field_key)
            .expect("complete aggregate plan set validated above");
        let has_scalar_placement = entries
            .iter()
            .any(|entry| matches!(entry.placement, LayoutPlacementReport::Bits { .. }));
        if has_scalar_placement
            && entries
                .iter()
                .any(|entry| matches!(entry.placement, LayoutPlacementReport::At { .. }))
        {
            return Err(MaterializationDiagnostic(
                format!("aggregate field `{field_name}` mixes `At` with scalar placements").into(),
            ));
        }
        let value = supplied
            .named(field_name)
            .expect("complete aggregate field set validated above");
        if has_scalar_placement {
            if !matches!(schema.shape, AggregateFieldShape::Whole) {
                return Err(MaterializationDiagnostic(
                    format!(
                        "aggregate field `{field_name}` carries scalar placements but is an outer fixed array"
                    )
                    .into(),
                ));
            }
            if schema.byte_size > 8 {
                return Err(MaterializationDiagnostic(
                    format!(
                        "aggregate field `{field_name}` extent is {} bytes, past the 64-bit scalar placement carrier",
                        schema.byte_size
                    )
                    .into(),
                ));
            }
            let (bytes, expected_size) = checked_aggregate_bytes(field_name, schema, value)?;
            let scalar_index = deferred_scalars.len();
            deferred_scalars.push(ScalarFieldValue {
                field: value.field.clone(),
                member_identity: schema.member_identity,
                width_bits: u16::try_from(expected_size * 8)
                    .expect("the eight-byte carrier bound keeps the extent inside u16"),
                value: read_container(bytes, byte_order),
            });
            deferred_fragments.extend(entries.iter().map(|entry| (*entry, scalar_index)));
            continue;
        }
        let (bytes, expected_size) = checked_aggregate_bytes(field_name, schema, value)?;

        if entries.len() > 1
            && !entries.is_sorted_by_key(|entry| match entry.placement {
                LayoutPlacementReport::At { offset } => offset,
                _ => unreachable!("non-At aggregate entries rejected above"),
            })
        {
            entries.sort_unstable_by_key(|entry| match entry.placement {
                LayoutPlacementReport::At { offset } => offset,
                _ => unreachable!("non-At aggregate entries rejected above"),
            });
        }
        let (source_chunk_size, required_align) = if entries.len() == 1 {
            (expected_size, None)
        } else {
            let AggregateFieldShape::Repeated {
                element_byte_size,
                element_align,
                element_count,
            } = schema.shape
            else {
                return Err(MaterializationDiagnostic(
                    format!(
                        "aggregate field `{field_name}` has more than one `At` placement but is not an outer fixed array"
                    )
                    .into(),
                ));
            };
            let actual_count = u64::try_from(entries.len()).map_err(|_| {
                MaterializationDiagnostic(
                    format!("aggregate field `{field_name}` placement count cannot be represented as u64")
                        .into(),
                )
            })?;
            if actual_count != element_count {
                return Err(MaterializationDiagnostic(
                    format!(
                        "repeated aggregate field `{field_name}` has {actual_count} element placements, expected {element_count}"
                    )
                    .into(),
                ));
            }
            let element_byte_size = usize::try_from(element_byte_size).map_err(|_| {
                MaterializationDiagnostic(
                    format!(
                        "aggregate field `{field_name}` element extent cannot be represented on this compiler host"
                    )
                    .into(),
                )
            })?;
            let at_offset = |entry: &&LayoutFieldEntryReport| match entry.placement {
                LayoutPlacementReport::At { offset } => offset,
                _ => unreachable!("non-At aggregate entries rejected above"),
            };
            let stride = at_offset(&entries[1])
                .checked_sub(at_offset(&entries[0]))
                .ok_or_else(|| {
                    MaterializationDiagnostic(
                        format!("repeated aggregate field `{field_name}` element offsets are not ordered")
                            .into(),
                    )
                })?;
            if stride < element_byte_size as u64
                || entries
                    .windows(2)
                    .any(|pair| at_offset(&pair[1]) - at_offset(&pair[0]) != stride)
            {
                return Err(MaterializationDiagnostic(
                    format!(
                        "repeated aggregate field `{field_name}` element placements do not have one nonoverlapping constant stride"
                    )
                    .into(),
                ));
            }
            (element_byte_size, Some(element_align))
        };

        let chunks = bytes.chunks_exact(source_chunk_size);
        if !chunks.remainder().is_empty() || chunks.len() != entries.len() {
            return Err(MaterializationDiagnostic(
                format!(
                    "aggregate field `{field_name}` bytes do not tile its compiler-derived source elements exactly"
                )
                .into(),
            ));
        }
        for (entry, source) in entries.iter().zip(chunks) {
            let LayoutPlacementReport::At { offset } = entry.placement else {
                unreachable!("non-At aggregate entries rejected above")
            };
            if required_align.is_some_and(|align| !offset.is_multiple_of(align)) {
                return Err(MaterializationDiagnostic(
                    format!(
                        "repeated aggregate field `{field_name}` element offset {offset} violates its compiler-derived alignment {}",
                        required_align.expect("checked as present")
                    )
                    .into(),
                ));
            }
            let start = usize::try_from(offset).map_err(|_| {
                MaterializationDiagnostic(
                    format!("aggregate field `{field_name}` offset cannot be represented on this compiler host")
                        .into(),
                )
            })?;
            let end = start.checked_add(source.len()).ok_or_else(|| {
                MaterializationDiagnostic(
                    format!("aggregate field `{field_name}` destination range overflows").into(),
                )
            })?;
            if end > byte_len {
                return Err(MaterializationDiagnostic(
                    format!(
                        "aggregate field `{field_name}` writes through byte {end}, past the {byte_len}-byte layout"
                    )
                    .into(),
                ));
            }
            if occupied[start..end].iter().any(|occupied| *occupied) {
                return Err(MaterializationDiagnostic(
                    format!(
                        "aggregate field `{field_name}` overlaps an earlier aggregate placement"
                    )
                    .into(),
                ));
            }
            staged[start..end].copy_from_slice(source);
            occupied[start..end].fill(true);
        }
    }
    // Defer `Bits` placements until after all whole `At` extents are marked in `occupied` so
    // fragment overlap checks catch collisions with every whole-extent byte in one pass.
    if !deferred_fragments.is_empty() {
        let mut fragment_bits = vec![0_u8; byte_len];
        for (entry, scalar_index) in deferred_fragments {
            let scalar = &deferred_scalars[scalar_index];
            let fragment = scalar_fragment(entry, scalar.width_bits)?;
            for bit in fragment.destination_lsb..fragment.destination_lsb + fragment.width {
                let relative_byte = match byte_order {
                    ByteOrder::LittleEndian => bit / 8,
                    ByteOrder::BigEndian => fragment.container_width_bits / 8 - 1 - bit / 8,
                };
                let physical_byte = fragment
                    .container_byte_offset
                    .checked_add(u64::from(relative_byte))
                    .ok_or_else(|| {
                        MaterializationDiagnostic(
                            format!(
                                "aggregate field `{}` fragment destination range overflows",
                                entry.field
                            )
                            .into(),
                        )
                    })?;
                let byte = usize::try_from(physical_byte).map_err(|_| {
                    MaterializationDiagnostic(
                        format!(
                            "aggregate field `{}` fragment destination cannot be represented on this compiler host",
                            entry.field
                        )
                        .into(),
                    )
                })?;
                let Some(whole_byte_claimed) = occupied.get(byte) else {
                    return Err(MaterializationDiagnostic(
                        format!(
                            "aggregate field `{}` fragment writes byte {byte}, past the {byte_len}-byte layout",
                            entry.field
                        )
                        .into(),
                    ));
                };
                if *whole_byte_claimed {
                    return Err(MaterializationDiagnostic(
                        format!(
                            "aggregate field `{}` fragment destination overlaps a whole-extent placement",
                            entry.field
                        )
                        .into(),
                    ));
                }
                let mask = 1_u8 << (bit % 8);
                let applied = &mut fragment_bits[byte];
                if *applied & mask != 0 {
                    return Err(MaterializationDiagnostic(
                        format!(
                            "aggregate field `{}` fragment destination overlaps an earlier fragment",
                            entry.field
                        )
                        .into(),
                    ));
                }
                *applied |= mask;
            }
            apply_scalar_entry(staged, byte_order, entry, scalar)?;
        }
    }
    Ok(())
}

#[cfg(test)]
pub fn decode_scalar_layout(
    layout: &LayoutPlanReport,
    fields: &[ScalarFieldSchema],
    byte_order: ByteOrder,
    source: &[u8],
) -> Result<Vec<ScalarFieldValue>, MaterializationDiagnostic> {
    let byte_len = checked_buffer_len(layout, source.len(), "scalar decoding", "source")?;
    validate_materialization_field_identities(layout)?;
    let supplied =
        index_supplied_fields(fields, "scalar", "declared", |field: &ScalarFieldSchema| {
            (field.field.as_ref(), field.member_identity)
        })?;
    validate_supplied_field_coverage(
        layout,
        &supplied,
        "scalar decode schema",
        "scalar decode field",
    )?;
    let mut decoded = supplied
        .fields_by_key()
        .map(|(key, field)| (key.clone(), (field, 0_u64, 0_u64)))
        .collect::<Vec<_>>();
    if !decoded.is_sorted_by(|left, right| left.0 <= right.0) {
        decoded.sort_by(|left, right| left.0.cmp(&right.0));
    }

    for entry in &layout.entries {
        let key = materialization_field_key(&entry.field, entry.member_identity);
        let last_index = decoded.len() - 1;
        let pos = if decoded[0].0 == key {
            0
        } else if decoded[last_index].0 == key {
            last_index
        } else {
            1 + decoded[1..last_index]
                .binary_search_by(|(existing, _)| existing.cmp(&key))
                .expect("complete field set validated above")
        };
        let (field, value, covered) = &mut decoded[pos].1;
        let width_bits = field.width_bits;
        let fragment = scalar_fragment(entry, width_bits)?;
        validate_fragment(
            byte_len,
            &entry.field,
            fragment.container_byte_offset,
            fragment.container_width_bits,
            fragment.destination_lsb,
            fragment.source_lsb,
            fragment.width,
        )?;
        let source_mask = low_mask(fragment.width) << fragment.source_lsb;
        if *covered & source_mask != 0 {
            return Err(MaterializationDiagnostic(
                format!(
                    "scalar field `{}` decode fragments overlap in the logical source",
                    entry.field
                )
                .into(),
            ));
        }
        let range = container_range(
            fragment.container_byte_offset,
            fragment.container_width_bits,
            "container",
        )?;
        let container = read_container(&source[range], byte_order);
        let value_fragment = (container >> fragment.destination_lsb) & low_mask(fragment.width);
        *value |= value_fragment << fragment.source_lsb;
        *covered |= source_mask;
    }

    decoded
        .into_iter()
        .map(|(_, (field, value, covered))| {
            let width_bits = field.width_bits;
            if covered != low_mask(width_bits) {
                return Err(MaterializationDiagnostic(
                    format!(
                        "scalar field `{}` decode fragments do not tile its complete {width_bits}-bit source",
                        field.field
                    )
                    .into(),
                ));
            }
            Ok(ScalarFieldValue {
                field: field.field.clone(),
                member_identity: field.member_identity,
                width_bits,
                value,
            })
        })
        .collect()
}

pub(crate) fn decode_single_scalar_entries<'a>(
    entries: impl Iterator<Item = &'a LayoutFieldEntryReport>,
    field_name: &str,
    width_bits: u16,
    byte_order: ByteOrder,
    source: &[u8],
) -> Result<u64, MaterializationDiagnostic> {
    layout_plans::field_values::validate_authored_width("scalar", width_bits)?;
    let byte_len = source.len();
    let mut prior_name: Option<&str> = None;
    let mut value = 0_u64;
    let mut covered = 0_u64;
    for entry in entries {
        if let Some(prior) = prior_name {
            if prior != entry.field.as_ref() {
                return Err(MaterializationDiagnostic(
                    format!(
                        "layout field identity names both `{prior}` and `{}`",
                        entry.field
                    )
                    .into(),
                ));
            }
        } else {
            prior_name = Some(entry.field.as_ref());
        }
        let fragment = scalar_fragment(entry, width_bits)?;
        validate_fragment(
            byte_len,
            &entry.field,
            fragment.container_byte_offset,
            fragment.container_width_bits,
            fragment.destination_lsb,
            fragment.source_lsb,
            fragment.width,
        )?;
        let source_mask = low_mask(fragment.width) << fragment.source_lsb;
        if covered & source_mask != 0 {
            return Err(MaterializationDiagnostic(
                format!(
                    "scalar field `{}` decode fragments overlap in the logical source",
                    entry.field
                )
                .into(),
            ));
        }
        let range = container_range(
            fragment.container_byte_offset,
            fragment.container_width_bits,
            "container",
        )?;
        let container = read_container(&source[range], byte_order);
        let value_fragment = (container >> fragment.destination_lsb) & low_mask(fragment.width);
        value |= value_fragment << fragment.source_lsb;
        covered |= source_mask;
    }
    if covered != low_mask(width_bits) {
        return Err(MaterializationDiagnostic(
            format!(
                "scalar field `{field_name}` decode fragments do not tile its complete {width_bits}-bit source"
            )
            .into(),
        ));
    }
    Ok(value)
}

pub(crate) fn apply_scalar_entry(
    bytes: &mut [u8],
    byte_order: ByteOrder,
    entry: &LayoutFieldEntryReport,
    value: &ScalarFieldValue,
) -> Result<(), MaterializationDiagnostic> {
    let fragment = scalar_fragment(entry, value.width_bits)?;
    validate_fragment(
        bytes.len(),
        &value.field,
        fragment.container_byte_offset,
        fragment.container_width_bits,
        fragment.destination_lsb,
        fragment.source_lsb,
        fragment.width,
    )?;
    apply_fragment(
        bytes,
        byte_order,
        &value.field,
        fragment.container_byte_offset,
        fragment.container_width_bits,
        fragment.destination_lsb,
        fragment.source_lsb,
        fragment.width,
        value.value,
    )
}
