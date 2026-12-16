//! Side-table fixed-layout reflection, schema argument construction, and
//! returned layout validation over frozen
//! `(&SyntaxTrees, &DenseSyntaxIndex, &ResolvedSideTable, &TypedSideTable, &PreparedSideTable)`.
//!
//! Shares core canonical ordering (`reflection::retirements`,
//! `reflection::canonical_order`), schema argument construction (`schema::argument`),
//! and returned layout validation (`validation::returned_plan`, `placements::field_plan`)
//! without duplicating geometry logic or touching `TypedTrees`.

use diagnostics::{Diagnostic, DriverRefusalKind};
use layout_plans::{LayoutPlacementReport, LayoutTargetFacts, StorageGeometry};
use symbols::SymbolHandle;
use syntax_trees::item::{DataMember, Item, ItemHandle};
use typed_trees::side_table::{TypeId, TypeKind};

use super::placements;
pub use super::reflection::LayoutSchema;
use super::reflection::{LayoutCase, canonical_order, retirements};
use super::schema;
use super::validation;
use crate::compile_time_invocations::BuildTimeValue;
use crate::compile_time_invocations::constants::side_table::resolve_array_extent_from_side_tables;
use crate::compile_time_invocations::side_table::SideTableContext;
use crate::source_state::{
    PlanLaidFieldLayoutSource, PlanLaidSchemaField, PlanLaidSchemaFieldKind,
};

/// One closed `data` declaration reflected from additive side-tables for fixed-layout planning.
pub struct SideTableLayoutDemand {
    pub symbol_id: u32,
    pub data_name: String,
    pub schema: LayoutSchema,
    pub field_names: Vec<String>,
    pub schema_argument: BuildTimeValue,
}

/// Validated layout entry of one field from a returned layout plan.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableFieldLayoutEntry {
    pub field_name: String,
    pub key: u64,
    pub placement: LayoutPlacementReport,
}

/// Checked fixed-layout result validated directly against a side-table [`LayoutSchema`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableEvaluatedLayout {
    pub byte_size: u64,
    pub byte_alignment: u64,
    pub entries: Vec<SideTableFieldLayoutEntry>,
}

/// Discovers and reflects closed top-level `data` declarations directly from
/// additive side-tables, producing complete [`LayoutSchema`] and `BuildTimeValue`
/// `Schema` arguments without reading `TypedTrees`.
pub fn discover_fixed_layouts_from_side_tables(
    context: &SideTableContext<'_>,
    target: &LayoutTargetFacts,
) -> Result<Vec<SideTableLayoutDemand>, Vec<Diagnostic>> {
    let mut demands = Vec::new();
    for &item_handle in &context.syntax.roots.items {
        let Item::Data(data) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if !data.type_parameters.is_empty() || data.quotient.is_some() {
            continue;
        }
        let Some(symbol) = context
            .resolved
            .item_symbol(context.dense_index, item_handle)
        else {
            continue;
        };
        let (layout_schema, field_names) =
            reflect_data_layout_schema_from_side_tables(context, item_handle, target).map_err(
                |reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                    ]
                },
            )?;
        let schema_argument =
            build_schema_argument_from_side_tables(&layout_schema).map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                ]
            })?;
        demands.push(SideTableLayoutDemand {
            symbol_id: symbol.raw(),
            data_name: data.name.as_str(context.syntax).to_owned(),
            schema: layout_schema,
            field_names,
            schema_argument,
        });
    }
    demands.sort_unstable_by_key(|demand| demand.symbol_id);
    Ok(demands)
}

/// Reflects one frozen `Item::Data` declaration into a [`LayoutSchema`] and its
/// parallel field-name roster using only additive side-tables.
pub fn reflect_data_layout_schema_from_side_tables(
    context: &SideTableContext<'_>,
    data_item: ItemHandle,
    target: &LayoutTargetFacts,
) -> Result<(LayoutSchema, Vec<String>), String> {
    let Item::Data(data) = context.syntax.items.item(data_item) else {
        return Err("fixed-layout side-table reflection requires a data declaration".into());
    };
    if data.quotient.is_some() {
        return Err("layout reflection needs the selected quotient representation".into());
    }

    let mut last_key = 0u64;
    let mut next_key = || {
        last_key = last_key
            .checked_add(1)
            .ok_or("layout schema exceeds u64 keys")?;
        Ok::<_, String>(last_key)
    };

    let mut raw_retired = Vec::new();
    let mut fields_with_names: Vec<(PlanLaidSchemaField, String)> = Vec::new();
    let mut cases = Vec::new();

    for (position, member) in context
        .syntax
        .items
        .data_members(data.members)
        .iter()
        .enumerate()
    {
        match member {
            DataMember::Retired(identity) => raw_retired.push(*identity),
            DataMember::Field(field) if !field.relevance.is_erased() => {
                let type_slot = context
                    .dense_index
                    .type_reference_slot(field.type_reference)
                    .ok_or("layout field type reference is not indexed")?;
                let field_type = context
                    .typed
                    .type_reference_type(type_slot)
                    .ok_or("layout field has no resolved side-table type")?;
                let (geometry, kind) = side_table_type_geometry(context, field_type, target)?;
                let schema_field = PlanLaidSchemaField {
                    schema_field: SymbolHandle::invalid(),
                    declaration_position: u32::try_from(position)
                        .map_err(|_| "layout field position exceeds u32")?,
                    key: next_key()?,
                    identity: field.identity,
                    byte_size: geometry.byte_size,
                    byte_alignment: geometry.byte_alignment,
                    kind,
                    layout_source: PlanLaidFieldLayoutSource::Default,
                };
                fields_with_names
                    .push((schema_field, field.name.as_str(context.syntax).to_owned()));
            }
            DataMember::Variant(variant) => {
                let key = next_key()?;
                let mut payload_fields = Vec::new();
                for (payload_pos, payload_field) in context
                    .syntax
                    .items
                    .data_payload_fields(variant.payload)
                    .iter()
                    .enumerate()
                    .filter(|(_, candidate)| !candidate.relevance.is_erased())
                {
                    let type_slot = context
                        .dense_index
                        .type_reference_slot(payload_field.type_reference)
                        .ok_or("layout variant payload type reference is not indexed")?;
                    let field_type = context
                        .typed
                        .type_reference_type(type_slot)
                        .ok_or("layout variant payload has no resolved side-table type")?;
                    let (geometry, kind) = side_table_type_geometry(context, field_type, target)?;
                    payload_fields.push(PlanLaidSchemaField {
                        schema_field: SymbolHandle::invalid(),
                        declaration_position: u32::try_from(payload_pos)
                            .map_err(|_| "layout payload field position exceeds u32")?,
                        key: next_key()?,
                        identity: payload_field.identity,
                        byte_size: geometry.byte_size,
                        byte_alignment: geometry.byte_alignment,
                        kind,
                        layout_source: PlanLaidFieldLayoutSource::Default,
                    });
                }
                let variant_retired = retirements(&variant.retired_payload_identities)?;
                canonical_order(
                    &mut payload_fields,
                    |entry| entry.identity,
                    &variant_retired,
                )?;
                cases.push(LayoutCase {
                    symbol: SymbolHandle::invalid(),
                    key,
                    identity: variant.identity,
                    ordinal: u32::try_from(cases.len())
                        .map_err(|_| "layout case position exceeds u32")?,
                    fields: payload_fields,
                    retired: variant_retired,
                });
            }
            DataMember::Field(_) => {}
        }
    }

    let retired = retirements(&raw_retired)?;
    canonical_order(
        &mut fields_with_names,
        |(entry, _)| entry.identity,
        &retired,
    )?;
    canonical_order(&mut cases, |entry| entry.identity, &retired)?;

    let (fields, field_names): (Vec<_>, Vec<_>) = fields_with_names.into_iter().unzip();
    Ok((
        LayoutSchema {
            fields,
            cases,
            retired,
        },
        field_names,
    ))
}

/// Builds the core `Schema` [`BuildTimeValue`] argument by reusing `schema::argument`.
pub fn build_schema_argument_from_side_tables(
    layout_schema: &LayoutSchema,
) -> Result<BuildTimeValue, String> {
    schema::argument(layout_schema)
}

/// Validates a policy's returned `LayoutPlan` [`BuildTimeValue`] against a
/// side-table [`LayoutSchema`], reusing `validation::returned_plan` and
/// `placements::field_plan` with zero `TypedTrees` reads.
pub fn validate_returned_layout_from_side_tables(
    layout_schema: &LayoutSchema,
    field_names: &[String],
    result: &BuildTimeValue,
) -> Result<SideTableEvaluatedLayout, String> {
    let plan = validation::returned_plan(result)?;
    let fields = &layout_schema.fields;
    let mut placements_out = Vec::with_capacity(plan.entries.len());
    let mut occupied_spans: Vec<(u64, u64)> = Vec::with_capacity(plan.entries.len());

    for cell in plan.entries {
        let (key_value, representation) = validation::field_pair(cell, "key", "representation")?;
        let key = validation::count(key_value, "field key")?;
        let field_index = fields
            .iter()
            .position(|candidate| candidate.key == key)
            .ok_or_else(|| format!("layout refers to unknown field key {key}"))?;
        let source_field = &fields[field_index];
        let placement = placements::field_plan(representation)?;

        if let LayoutPlacementReport::At {
            offset: byte_offset,
        } = placement
        {
            if !source_field.byte_alignment.is_power_of_two()
                || source_field.byte_alignment > plan.align
                || !byte_offset.is_multiple_of(source_field.byte_alignment)
            {
                return Err(format!(
                    "layout placement of field key {key} violates its alignment"
                ));
            }
            let Some(byte_end) = byte_offset.checked_add(source_field.byte_size) else {
                return Err(format!("layout field key {key} offset overflows u64"));
            };
            if byte_end > plan.size {
                return Err(format!(
                    "layout field key {key} extends past the fixed storage size"
                ));
            }
            if source_field.byte_size > 0 {
                occupied_spans.push((byte_offset, byte_end));
            }
        }

        let field_name = field_names
            .get(field_index)
            .cloned()
            .unwrap_or_else(|| format!("field_{field_index}"));
        placements_out.push(SideTableFieldLayoutEntry {
            field_name,
            key,
            placement,
        });
    }

    // Verify non-overlapping direct byte spans.
    occupied_spans.sort_unstable();
    for pair in occupied_spans.windows(2) {
        if pair[0].1 > pair[1].0 {
            return Err("layout direct field placements overlap".into());
        }
    }

    Ok(SideTableEvaluatedLayout {
        byte_size: plan.size,
        byte_alignment: plan.align,
        entries: placements_out,
    })
}

fn side_table_type_geometry(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    target: &LayoutTargetFacts,
) -> Result<(StorageGeometry, PlanLaidSchemaFieldKind), String> {
    let row = context
        .typed
        .type_pool
        .row(type_id)
        .ok_or("layout field type id is out of bounds")?;
    match row.kind {
        TypeKind::Unit => Ok((
            StorageGeometry {
                byte_size: 0,
                byte_alignment: 1,
            },
            PlanLaidSchemaFieldKind::Scalar,
        )),
        TypeKind::Bool => Ok((
            StorageGeometry {
                byte_size: 1,
                byte_alignment: 1,
            },
            PlanLaidSchemaFieldKind::Scalar,
        )),
        TypeKind::Int => {
            let bytes = match row.data_second {
                0 => target.pointer_size,
                width => u64::from(width).div_ceil(8),
            };
            let align = bytes.max(1).min(target.pointer_alignment.max(1));
            Ok((
                StorageGeometry {
                    byte_size: bytes,
                    byte_alignment: align,
                },
                PlanLaidSchemaFieldKind::Scalar,
            ))
        }
        TypeKind::Float => {
            let bytes = u64::from(row.data_first).div_ceil(8).max(1);
            Ok((
                StorageGeometry {
                    byte_size: bytes,
                    byte_alignment: bytes,
                },
                PlanLaidSchemaFieldKind::Scalar,
            ))
        }
        TypeKind::Reference => Ok((
            StorageGeometry {
                byte_size: target.pointer_size,
                byte_alignment: target.pointer_alignment,
            },
            PlanLaidSchemaFieldKind::Scalar,
        )),
        TypeKind::Slice | TypeKind::Str => Ok((
            StorageGeometry {
                byte_size: target.pointer_size.saturating_mul(2),
                byte_alignment: target.pointer_alignment,
            },
            PlanLaidSchemaFieldKind::Scalar,
        )),
        TypeKind::PolicyInteger | TypeKind::ConstInteger => {
            let carrier = TypeId::new(row.data_first)
                .ok_or("policy/const integer type has no carrier type")?;
            side_table_type_geometry(context, carrier, target)
        }
        TypeKind::Array => {
            let element_type =
                TypeId::new(row.data_first).ok_or("array type has no element type")?;
            let length = resolve_array_extent_from_side_tables(context, type_id)
                .ok_or("array layout field has no evaluated constant extent")?;
            let (element_geom, _) = side_table_type_geometry(context, element_type, target)?;
            let stride = align_up(element_geom.byte_size, element_geom.byte_alignment)?;
            let total_size = stride
                .checked_mul(length)
                .ok_or("array layout byte size overflows u64")?;
            Ok((
                StorageGeometry {
                    byte_size: total_size,
                    byte_alignment: element_geom.byte_alignment,
                },
                PlanLaidSchemaFieldKind::Repeated,
            ))
        }
        TypeKind::Tuple => {
            let element_ids = context
                .typed
                .type_pool
                .arguments_slice(row.data_first, row.data_second);
            let mut offset = 0u64;
            let mut max_align = 1u64;
            for &element_raw in element_ids {
                let element_type =
                    TypeId::new(element_raw).ok_or("tuple element has invalid type id")?;
                let (geom, _) = side_table_type_geometry(context, element_type, target)?;
                offset = align_up(offset, geom.byte_alignment)?;
                offset = offset
                    .checked_add(geom.byte_size)
                    .ok_or("tuple layout byte size overflows u64")?;
                max_align = max_align.max(geom.byte_alignment);
            }
            let total_size = align_up(offset, max_align)?;
            Ok((
                StorageGeometry {
                    byte_size: total_size,
                    byte_alignment: max_align,
                },
                PlanLaidSchemaFieldKind::Nested,
            ))
        }
        _ => Err(format!(
            "side-table layout reflection does not yet support type kind {:?}",
            row.kind
        )),
    }
}

#[inline]
fn align_up(offset: u64, alignment: u64) -> Result<u64, String> {
    if alignment <= 1 {
        return Ok(offset);
    }
    let remainder = offset % alignment;
    if remainder == 0 {
        Ok(offset)
    } else {
        offset
            .checked_add(alignment - remainder)
            .ok_or_else(|| "layout alignment rounding overflows u64".into())
    }
}
