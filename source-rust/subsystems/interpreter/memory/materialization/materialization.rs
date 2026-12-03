//! Interpret admitted layout records to read, stage and write storage bytes.
//! This service never chooses a layout, activates source or generates executable
//! code.
#![forbid(unsafe_code)]

pub(crate) use field_codec::{decode_aggregate_field_into, stage_scalar_field};

#[cfg(test)]
use layout_plans::test_support;

#[cfg(test)]
mod contract_tests;

mod field_codec;

mod stored_integer_writes;

use layout_plans::MaterializationDiagnostic;

use layout_plans::field_identities::{
    index_supplied_fields, materialization_field_key, planned_entries_by_key,
    validate_materialization_field_identities, validate_supplied_field_coverage,
};
use layout_plans::field_values::{
    AggregateFieldSchema, AggregateFieldShape, AggregateFieldValue, ScalarFieldSchema,
    ScalarFieldValue,
};
use layout_plans::{ByteOrder, LayoutFieldEntryReport};
use layout_plans::{IntegerInterpretation, LayoutPlacementReport, LayoutPlanReport};
use stored_integer_writes::{
    apply_fragment, byte_sized_width, container_range, low_mask, read_container, scalar_fragment,
    validate_fragment, validate_stored_integer_value,
};

fn checked_buffer_len(
    layout: &LayoutPlanReport,
    actual: usize,
    materialization: &str,
    buffer_role: &str,
) -> Result<usize, MaterializationDiagnostic> {
    let byte_len = fixed_layout_byte_len(layout, materialization)?;
    if actual < byte_len {
        return Err(MaterializationDiagnostic(format!(
            "{materialization} needs {byte_len} bytes, {buffer_role} has {actual}"
        )));
    }
    Ok(byte_len)
}

fn checked_aggregate_bytes<'a, Bytes: AsRef<[u8]>>(
    field_name: &str,
    schema: &AggregateFieldSchema,
    value: &'a AggregateFieldValue<Bytes>,
) -> Result<(&'a [u8], usize), MaterializationDiagnostic> {
    let expected_size = usize::try_from(schema.byte_size).map_err(|_| {
        MaterializationDiagnostic(format!(
            "aggregate field `{field_name}` extent cannot be represented on this compiler host"
        ))
    })?;
    let bytes = value.bytes.as_ref();
    if bytes.len() != expected_size {
        return Err(MaterializationDiagnostic(format!(
            "aggregate field `{field_name}` supplies {} bytes, but its compiler-derived extent is {expected_size}",
            bytes.len()
        )));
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
            MaterializationDiagnostic(format!(
                "{materialization} requires a fixed-size layout plan"
            ))
        })
        .and_then(|size| {
            usize::try_from(size).map_err(|_| {
                MaterializationDiagnostic(format!(
                    "fixed layout size {size} cannot be represented on this compiler host"
                ))
            })
        })
}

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
        |field: &AggregateFieldSchema| (field.field.as_str(), field.member_identity),
    )?;
    let supplied = index_supplied_fields(
        values,
        "aggregate",
        "supplied",
        |value: &AggregateFieldValue<Bytes>| (value.field.as_str(), None),
    )?;
    validate_supplied_field_coverage(
        layout,
        &schemas,
        "aggregate schema extent",
        "aggregate schema field",
    )?;
    if let Some(field) = fields
        .iter()
        .find(|field| supplied.named(field.field.as_str()).is_none())
    {
        return Err(MaterializationDiagnostic(format!(
            "layout field `{}` has no supplied aggregate value",
            field.field
        )));
    }
    if let Some(field) = supplied
        .names()
        .find(|field| schemas.named(field).is_none())
    {
        return Err(MaterializationDiagnostic(format!(
            "supplied aggregate field `{field}` has no compiler-derived aggregate schema"
        )));
    }
    let mut planned = planned_entries_by_key(layout);

    let staged = &mut destination[..byte_len];
    staged.fill(0);
    let mut occupied = vec![false; byte_len];
    let mut deferred_fragments = Vec::new();
    for (field_key, schema) in schemas.fields_by_key() {
        let field_name = schema.field.as_str();
        let entries = planned
            .get_mut(field_key)
            .expect("complete aggregate plan set validated above");
        let has_scalar_placement = entries.iter().any(|entry| {
            matches!(
                entry.placement,
                LayoutPlacementReport::IntegerAt { .. } | LayoutPlacementReport::Bits { .. }
            )
        });
        if has_scalar_placement
            && entries
                .iter()
                .any(|entry| matches!(entry.placement, LayoutPlacementReport::At { .. }))
        {
            return Err(MaterializationDiagnostic(format!(
                "aggregate field `{field_name}` mixes `At` with scalar placements"
            )));
        }
        let value = supplied
            .named(field_name)
            .expect("complete aggregate field set validated above");
        if has_scalar_placement {
            if !matches!(schema.shape, AggregateFieldShape::Whole) {
                return Err(MaterializationDiagnostic(format!(
                    "aggregate field `{field_name}` carries scalar placements but is an outer fixed array"
                )));
            }
            if schema.byte_size > 8 {
                return Err(MaterializationDiagnostic(format!(
                    "aggregate field `{field_name}` extent is {} bytes, past the 64-bit scalar placement carrier",
                    schema.byte_size
                )));
            }
            let (bytes, expected_size) = checked_aggregate_bytes(field_name, schema, value)?;
            let scalar = ScalarFieldValue {
                field: value.field.clone(),
                member_identity: schema.member_identity,
                width_bits: u16::try_from(expected_size * 8)
                    .expect("the eight-byte carrier bound keeps the extent inside u16"),
                value: read_container(bytes, byte_order),
            };
            for entry in entries.iter() {
                match entry.placement {
                    LayoutPlacementReport::IntegerAt { .. } => {
                        let fragment = scalar_fragment(entry, scalar.width_bits)?;
                        let start =
                            usize::try_from(fragment.container_byte_offset).map_err(|_| {
                                MaterializationDiagnostic(format!(
                                    "aggregate field `{field_name}` stored-integer offset cannot be represented on this compiler host"
                                ))
                            })?;
                        let end = start
                            .checked_add(usize::from(fragment.container_width_bits / 8))
                            .ok_or_else(|| {
                                MaterializationDiagnostic(format!(
                                    "aggregate field `{field_name}` stored-integer range overflows"
                                ))
                            })?;
                        if end > byte_len {
                            return Err(MaterializationDiagnostic(format!(
                                "aggregate field `{field_name}` writes through byte {end}, past the {byte_len}-byte layout"
                            )));
                        }
                        if occupied[start..end].iter().any(|claimed| *claimed) {
                            return Err(MaterializationDiagnostic(format!(
                                "aggregate field `{field_name}` stored-integer placement overlaps an earlier placement"
                            )));
                        }
                        apply_scalar_entry(staged, byte_order, entry, &scalar)?;
                        occupied[start..end].fill(true);
                    }
                    LayoutPlacementReport::Bits { .. } => {
                        deferred_fragments.push((*entry, scalar.clone()));
                    }
                    LayoutPlacementReport::At { .. } => {
                        unreachable!("mixed `At` and scalar placements rejected above")
                    }
                }
            }
            continue;
        }
        let (bytes, expected_size) = checked_aggregate_bytes(field_name, schema, value)?;

        entries.sort_unstable_by_key(|entry| match entry.placement {
            LayoutPlacementReport::At { offset } => offset,
            _ => unreachable!("non-At aggregate entries rejected above"),
        });
        let (source_chunk_size, required_align) = if entries.len() == 1 {
            (expected_size, None)
        } else {
            let AggregateFieldShape::Repeated {
                element_byte_size,
                element_align,
                element_count,
            } = schema.shape
            else {
                return Err(MaterializationDiagnostic(format!(
                    "aggregate field `{field_name}` has more than one `At` placement but is not an outer fixed array"
                )));
            };
            let actual_count = u64::try_from(entries.len()).map_err(|_| {
                MaterializationDiagnostic(format!(
                    "aggregate field `{field_name}` placement count cannot be represented as u64"
                ))
            })?;
            if actual_count != element_count {
                return Err(MaterializationDiagnostic(format!(
                    "repeated aggregate field `{field_name}` has {actual_count} element placements, expected {element_count}"
                )));
            }
            let element_byte_size = usize::try_from(element_byte_size).map_err(|_| {
                MaterializationDiagnostic(format!(
                    "aggregate field `{field_name}` element extent cannot be represented on this compiler host"
                ))
            })?;
            let offsets = entries
                .iter()
                .map(|entry| match entry.placement {
                    LayoutPlacementReport::At { offset } => offset,
                    _ => unreachable!("non-At aggregate entries rejected above"),
                })
                .collect::<Vec<_>>();
            let stride = offsets[1].checked_sub(offsets[0]).ok_or_else(|| {
                MaterializationDiagnostic(format!(
                    "repeated aggregate field `{field_name}` element offsets are not ordered"
                ))
            })?;
            if stride < element_byte_size as u64
                || offsets.windows(2).any(|pair| pair[1] - pair[0] != stride)
            {
                return Err(MaterializationDiagnostic(format!(
                    "repeated aggregate field `{field_name}` element placements do not have one nonoverlapping constant stride"
                )));
            }
            (element_byte_size, Some(element_align))
        };

        let chunks = bytes.chunks_exact(source_chunk_size);
        if !chunks.remainder().is_empty() || chunks.len() != entries.len() {
            return Err(MaterializationDiagnostic(format!(
                "aggregate field `{field_name}` bytes do not tile its compiler-derived source elements exactly"
            )));
        }
        for (entry, source) in entries.iter().zip(chunks) {
            let LayoutPlacementReport::At { offset } = entry.placement else {
                unreachable!("non-At aggregate entries rejected above")
            };
            if required_align.is_some_and(|align| !offset.is_multiple_of(align)) {
                return Err(MaterializationDiagnostic(format!(
                    "repeated aggregate field `{field_name}` element offset {offset} violates its compiler-derived alignment {}",
                    required_align.expect("checked as present")
                )));
            }
            let start = usize::try_from(offset).map_err(|_| {
                MaterializationDiagnostic(format!(
                    "aggregate field `{field_name}` offset cannot be represented on this compiler host"
                ))
            })?;
            let end = start.checked_add(source.len()).ok_or_else(|| {
                MaterializationDiagnostic(format!(
                    "aggregate field `{field_name}` destination range overflows"
                ))
            })?;
            if end > byte_len {
                return Err(MaterializationDiagnostic(format!(
                    "aggregate field `{field_name}` writes through byte {end}, past the {byte_len}-byte layout"
                )));
            }
            if occupied[start..end].iter().any(|occupied| *occupied) {
                return Err(MaterializationDiagnostic(format!(
                    "aggregate field `{field_name}` overlaps an earlier aggregate placement"
                )));
            }
            staged[start..end].copy_from_slice(source);
            occupied[start..end].fill(true);
        }
    }
    let mut fragment_destinations = std::collections::BTreeMap::<usize, u8>::new();
    for (entry, scalar) in deferred_fragments {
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
                    MaterializationDiagnostic(format!(
                        "aggregate field `{}` fragment destination range overflows",
                        entry.field
                    ))
                })?;
            let byte = usize::try_from(physical_byte)
                .map_err(|_| {
                    MaterializationDiagnostic(format!(
                        "aggregate field `{}` fragment destination cannot be represented on this compiler host",
                        entry.field
                    ))
                })?;
            let Some(whole_byte_claimed) = occupied.get(byte) else {
                return Err(MaterializationDiagnostic(format!(
                    "aggregate field `{}` fragment writes byte {byte}, past the {byte_len}-byte layout",
                    entry.field
                )));
            };
            if *whole_byte_claimed {
                return Err(MaterializationDiagnostic(format!(
                    "aggregate field `{}` fragment destination overlaps a whole-extent placement",
                    entry.field
                )));
            }
            let mask = 1_u8 << (bit % 8);
            let applied = fragment_destinations.entry(byte).or_default();
            if *applied & mask != 0 {
                return Err(MaterializationDiagnostic(format!(
                    "aggregate field `{}` fragment destination overlaps an earlier fragment",
                    entry.field
                )));
            }
            *applied |= mask;
        }
        apply_scalar_entry(staged, byte_order, entry, &scalar)?;
    }
    Ok(())
}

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
            (field.field.as_str(), field.member_identity)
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
        .collect::<std::collections::BTreeMap<_, _>>();

    for entry in &layout.entries {
        let key = materialization_field_key(&entry.field, entry.member_identity);
        let (field, value, covered) = decoded
            .get_mut(&key)
            .expect("complete field set validated above");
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
        if let LayoutPlacementReport::IntegerAt {
            stored_width,
            interpretation,
            ..
        } = entry.placement
        {
            let stored_width = u16::try_from(stored_width).map_err(|_| {
                MaterializationDiagnostic(format!(
                    "scalar field `{}` has an invalid stored-integer width",
                    entry.field
                ))
            })?;
            if !byte_sized_width(stored_width) || width_bits < stored_width {
                return Err(MaterializationDiagnostic(format!(
                    "scalar field `{}` cannot decode {stored_width}-bit stored-integer storage into its {}-bit semantic carrier",
                    entry.field, width_bits
                )));
            }
            if *covered != 0 {
                return Err(MaterializationDiagnostic(format!(
                    "scalar field `{}` has more than one stored-integer decode entry",
                    entry.field
                )));
            }
            let range = container_range(
                fragment.container_byte_offset,
                fragment.container_width_bits,
                "stored-integer",
            )?;
            let stored = read_container(&source[range], byte_order) & low_mask(stored_width);
            *value = match interpretation {
                IntegerInterpretation::Unsigned => stored,
                IntegerInterpretation::Signed if stored & (1_u64 << (stored_width - 1)) != 0 => {
                    stored | (low_mask(width_bits) & !low_mask(stored_width))
                }
                IntegerInterpretation::Signed => stored,
            };
            *covered = low_mask(width_bits);
            continue;
        }
        let source_mask = low_mask(fragment.width) << fragment.source_lsb;
        if *covered & source_mask != 0 {
            return Err(MaterializationDiagnostic(format!(
                "scalar field `{}` decode fragments overlap in the logical source",
                entry.field
            )));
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
                return Err(MaterializationDiagnostic(format!(
                    "scalar field `{}` decode fragments do not tile its complete {width_bits}-bit source",
                    field.field
                )));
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

pub(crate) fn apply_scalar_entry(
    bytes: &mut [u8],
    byte_order: ByteOrder,
    entry: &LayoutFieldEntryReport,
    value: &ScalarFieldValue,
) -> Result<(), MaterializationDiagnostic> {
    validate_stored_integer_value(entry, value)?;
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
