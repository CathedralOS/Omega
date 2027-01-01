// Reflects `Item::Data` and `LayoutStorage<Value, Policy>` types from side-tables, executes layout policies, and validates returned geometry.

use crate::compile_time_invocations::calls::side_table::{
    CompiledSideTableInvocation, compile_side_table_invocation,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use layout_plans::{LayoutPlacementReport, LayoutSummary, LayoutTargetFacts, StorageGeometry};
use symbols::SymbolHandle;
use syntax_trees::item::{DataMember, Item, ItemHandle};
use typed_trees::side_table::{
    PlanLaidFieldLayoutSource, PlanLaidSchemaField, PlanLaidSchemaFieldKind, TypeId, TypeKind,
};
use worker_budget::prelude::*;

use super::placements::{self, FieldPlan};
pub use super::reflection::LayoutSchema;
use super::reflection::{LayoutCase, canonical_order, retirements};
use super::schema;
use super::validation;
use crate::compile_time_invocations::BuildTimeValue;
use crate::compile_time_invocations::constants::side_table::resolve_array_extent_from_side_tables;
use crate::compile_time_invocations::side_table::{
    SideTableContext, SideTableExecutionRequest, settle_side_table_demands,
};
use prepared_source::side_table::{
    PreparedConstValue, PreparedFieldStorage, PreparedFixedLayoutEntry, PreparedSideTable,
    PreparedTaggedCase, PreparedTaggedLayout, SpecId, decode_spec_const_value,
};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::TypedSideTable;

/// Validated layout entry of one field from a returned layout plan.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableFieldLayoutEntry {
    pub field_name: std::sync::Arc<str>,
    pub key: u64,
    pub placement: LayoutPlacementReport,
}

/// Checked fixed-layout result validated directly against a side-table [`LayoutSchema`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableEvaluatedLayout {
    pub byte_size: u64,
    pub byte_alignment: u64,
    pub entries: Vec<SideTableFieldLayoutEntry>,
    pub is_overlay: bool,
    pub overlay_members: Vec<(u32, u64)>,
    pub tagged: Option<PreparedTaggedLayout>,
}

/// Reflects, executes, and validates fixed-layout policies for the specified
/// `(data_symbol_id, policy_specialization)` pairs directly through additive
/// side-tables without reading `TypedTrees`.
///
/// Fails closed if any `data_symbol_id` does not resolve to a closed `Item::Data`
/// or if any policy's returned layout violates alignment, bounds, or overlap rules.
pub fn prepare_fixed_layouts_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
    target: &LayoutTargetFacts,
    policy_bindings: &[(u32, SpecId)],
) -> Result<Vec<(u32, SideTableEvaluatedLayout)>, Vec<Diagnostic>> {
    if policy_bindings.is_empty() {
        return Ok(Vec::new());
    }
    let context = SideTableContext {
        syntax,
        dense_index,
        resolved,
        typed,
        prepared,
    };
    let mut requests = Vec::with_capacity(policy_bindings.len());
    for &(data_symbol_id, policy_specialization) in policy_bindings {
        let data_item = syntax
            .roots
            .items
            .iter()
            .copied()
            .find(|&item_handle| {
                matches!(syntax.items.item(item_handle), Item::Data(_))
                    && resolved
                        .item_symbol(dense_index, item_handle)
                        .map(|symbol| symbol.raw())
                        == Some(data_symbol_id)
            })
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(format!(
                        "fixed-layout demand for symbol {data_symbol_id} has no closed data declaration"
                    ))
                    .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                ]
            })?;
        let (schema, field_names) = reflect_data_layout_schema_from_side_tables(
            &context, data_item, target,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
            ]
        })?;
        requests.push(SideTableExecutionRequest::FixedLayout {
            data_symbol_id,
            policy_specialization,
            schema,
            field_names,
            prerequisites: Vec::new(),
        });
    }
    let settled =
        settle_side_table_demands(syntax, dense_index, resolved, typed, prepared, &requests)?;
    Ok(settled.evaluated_layouts)
}

/// Reflects one frozen `Item::Data` declaration into a [`LayoutSchema`] and its
/// parallel field-name roster using only additive side-tables.
pub fn reflect_data_layout_schema_from_side_tables(
    context: &SideTableContext<'_>,
    data_item: ItemHandle,
    target: &LayoutTargetFacts,
) -> Result<(LayoutSchema, Vec<std::sync::Arc<str>>), String> {
    reflect_data_layout_schema_with_args(context, data_item, &[], target)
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
    field_names: &[std::sync::Arc<str>],
    result: &BuildTimeValue,
) -> Result<SideTableEvaluatedLayout, String> {
    validate_returned_layout_from_side_tables_with_endianness(
        layout_schema,
        field_names,
        result,
        true,
    )
}

pub fn validate_returned_layout_from_side_tables_with_endianness(
    layout_schema: &LayoutSchema,
    field_names: &[std::sync::Arc<str>],
    result: &BuildTimeValue,
    little_endian: bool,
) -> Result<SideTableEvaluatedLayout, String> {
    let plan = validation::returned_plan(result)?;
    if !layout_schema.cases.is_empty() {
        let placed = super::tagged::placement(layout_schema, &plan)?;
        let mut common_order: Vec<usize> = (0..layout_schema.fields.len()).collect();
        common_order.sort_unstable_by_key(|&field_index| {
            layout_schema.fields[field_index].declaration_position
        });
        let mut entries = Vec::with_capacity(common_order.len());
        for (decl_idx, &schema_idx) in common_order.iter().enumerate() {
            let source_field = &layout_schema.fields[schema_idx];
            let field_name = field_names
                .get(schema_idx)
                .cloned()
                .unwrap_or_else(|| std::sync::Arc::from(format!("field_{schema_idx}")));
            entries.push(SideTableFieldLayoutEntry {
                field_name,
                key: source_field.key,
                placement: LayoutPlacementReport::At {
                    offset: placed.common[decl_idx].offset,
                },
            });
        }
        let mut tagged_cases = Vec::with_capacity(layout_schema.cases.len());
        for case in &layout_schema.cases {
            let placed_case = &placed.cases[case.ordinal as usize];
            let mut payload_order: Vec<usize> = (0..case.fields.len()).collect();
            payload_order
                .sort_unstable_by_key(|&field_index| case.fields[field_index].declaration_position);
            let mut field_storages = Vec::with_capacity(payload_order.len());
            for (decl_idx, &schema_idx) in payload_order.iter().enumerate() {
                let payload_field = &case.fields[schema_idx];
                field_storages.push(PreparedFieldStorage {
                    declaration_position: payload_field.declaration_position,
                    storage: semantic_vocabulary::AuthoredFieldStorage::Direct {
                        byte_offset: placed_case.payload[decl_idx].offset,
                    },
                });
            }
            tagged_cases.push(PreparedTaggedCase {
                key: case.key,
                identity: case.identity,
                ordinal: case.ordinal,
                tag: placed_case.tag,
                fields: case.fields.clone(),
                retired_payload_identities: case.retired.clone(),
                field_storages,
            });
        }
        return Ok(SideTableEvaluatedLayout {
            byte_size: plan.size,
            byte_alignment: plan.align,
            entries,
            is_overlay: false,
            overlay_members: Vec::new(),
            tagged: Some(PreparedTaggedLayout {
                tag_byte_offset: placed.tag.offset,
                tag_byte_size: placed.tag.geometry.byte_size,
                cases: tagged_cases,
            }),
        });
    }
    let fields = &layout_schema.fields;
    let mut field_entries: Vec<(usize, LayoutPlacementReport)> =
        Vec::with_capacity(plan.entries.len());
    let mut groups: Vec<Option<u64>> = Vec::new();

    for cell in plan.entries {
        let (key, plan) = placements::entry(cell)?;
        let field_index = fields
            .iter()
            .position(|candidate| candidate.key == key)
            .ok_or_else(|| format!("layout refers to unknown field key {key}"))?;
        match plan {
            FieldPlan::Place(placement) => field_entries.push((field_index, placement)),
            FieldPlan::Overlay { group } => {
                if groups.is_empty() {
                    groups.resize(fields.len(), None);
                }
                if groups[field_index].replace(group).is_some() {
                    return Err(format!("repeated overlay group for field key {key}"));
                }
            }
            FieldPlan::CaseTag { .. } => {
                return Err(format!("record layout has a case tag for field key {key}"));
            }
        }
    }

    if field_entries.len() > 1
        && !field_entries.is_sorted_by_key(|(field_index, placement)| {
            (
                *field_index,
                layout_plans::layout_placement_sort_key(placement),
            )
        })
    {
        field_entries.sort_unstable_by_key(|(field_index, placement)| {
            (
                *field_index,
                layout_plans::layout_placement_sort_key(placement),
            )
        });
    }

    let mut placements_out = Vec::with_capacity(field_entries.len());
    let mut report = layout_plans::LayoutPlanReport {
        schema_report_fingerprint: 0,
        entries: Vec::with_capacity(field_entries.len()),
        offsets: None,
        size: Some(plan.size),
        align: plan.align,
    };
    let mut spans = Vec::with_capacity(field_entries.len());
    let mut fe_cursor = 0usize;
    for (field_index, source_field) in fields.iter().enumerate() {
        let group = groups.get(field_index).copied().flatten();
        let field_name: std::sync::Arc<str> = field_names
            .get(field_index)
            .cloned()
            .unwrap_or_else(|| std::sync::Arc::from(format!("field_{field_index}")));
        while fe_cursor < field_entries.len() && field_entries[fe_cursor].0 == field_index {
            let placement = field_entries[fe_cursor].1;
            report.entries.push(layout_plans::LayoutFieldEntryReport {
                field: std::sync::Arc::clone(&field_name),
                member_identity: source_field.identity,
                placement,
            });
            placements_out.push(SideTableFieldLayoutEntry {
                field_name: std::sync::Arc::clone(&field_name),
                key: source_field.key,
                placement,
            });
            fe_cursor += 1;
        }
        let storage = source_field
            .record_storage(&report, &field_name)
            .map_err(str::to_owned)?;
        let key = source_field.key;
        match &storage {
            semantic_vocabulary::AuthoredFieldStorage::Direct { byte_offset } => {
                if !source_field.byte_alignment.is_power_of_two()
                    || source_field.byte_alignment > plan.align
                    || !byte_offset.is_multiple_of(source_field.byte_alignment)
                {
                    return Err(format!(
                        "layout placement of field key {key} violates its alignment"
                    ));
                }
                if byte_offset
                    .checked_add(source_field.byte_size)
                    .is_none_or(|end| end > plan.size)
                {
                    return Err(format!(
                        "layout field key {key} extends past the fixed storage size"
                    ));
                }
            }
            semantic_vocabulary::AuthoredFieldStorage::Fragmented(recipe) => {
                let width = source_field.representation_bits.ok_or_else(|| {
                    format!("layout field key {key} requires a known scalar representation width")
                })?;
                recipe
                    .validate(width, plan.size)
                    .map_err(|reason| format!("layout field key {key}: {reason}"))?;
            }
            _ => return Err("layout field does not have a public fixed placement".into()),
        }
        spans.extend(
            storage
                .occupied_bits(source_field.byte_size, little_endian)?
                .into_iter()
                .map(|(start, end)| layout_plans::overlay::FieldBits {
                    start,
                    end,
                    field: key,
                    group,
                }),
        );
    }

    if let Some((first, second)) = layout_plans::overlay::conflicting_fields(&mut spans) {
        return Err(format!(
            "layout placements of field keys {first} and {second} overlap"
        ));
    }

    let overlay_members: Vec<(u32, u64)> = fields
        .iter()
        .zip(groups)
        .filter_map(|(field, group)| Some((field.declaration_position, group?)))
        .collect();
    let is_overlay = !overlay_members.is_empty();

    Ok(SideTableEvaluatedLayout {
        byte_size: plan.size,
        byte_alignment: plan.align,
        entries: placements_out,
        is_overlay,
        overlay_members,
        tagged: None,
    })
}

struct ReflectedTypePool<'a> {
    base: &'a typed_trees::side_table::TypePool,
    extra_rows: Vec<typed_trees::side_table::TypeRow>,
    extra_arguments: Vec<u32>,
    extra_extents: Vec<typed_trees::side_table::FixedArrayExtent>,
}

impl<'a> ReflectedTypePool<'a> {
    fn new(base: &'a typed_trees::side_table::TypePool) -> Self {
        Self {
            base,
            extra_rows: Vec::new(),
            extra_arguments: Vec::new(),
            extra_extents: Vec::new(),
        }
    }

    fn row(&self, type_id: TypeId) -> Option<typed_trees::side_table::TypeRow> {
        let index = type_id.zero_based_index();
        if let Some(&row) = self.base.rows.get(index) {
            Some(row)
        } else {
            self.extra_rows.get(index - self.base.rows.len()).copied()
        }
    }

    fn arguments_slice(&self, start_offset: u32, element_count: u32) -> &[u32] {
        if element_count == 0 {
            return &[];
        }
        let start = start_offset as usize;
        let base_len = self.base.arguments.len();
        if start < base_len {
            self.base.arguments_slice(start_offset, element_count)
        } else {
            let local_start = start - base_len;
            let Some(local_end) = local_start.checked_add(element_count as usize) else {
                return &[];
            };
            self.extra_arguments
                .get(local_start..local_end)
                .unwrap_or(&[])
        }
    }

    fn array_extent(&self, type_id: TypeId) -> typed_trees::side_table::FixedArrayExtent {
        let Some(row) = self.row(type_id) else {
            return typed_trees::side_table::FixedArrayExtent::Missing;
        };
        if row.kind != TypeKind::Array || row.data_second == 0 {
            return typed_trees::side_table::FixedArrayExtent::Missing;
        }
        let index = (row.data_second - 1) as usize;
        if let Some(&extent) = self.base.array_extents.get(index) {
            extent
        } else {
            self.extra_extents
                .get(index - self.base.array_extents.len())
                .copied()
                .unwrap_or(typed_trees::side_table::FixedArrayExtent::Missing)
        }
    }

    fn const_u64_value(&self, type_id: TypeId) -> Option<u64> {
        let row = self.row(type_id)?;
        (row.kind == TypeKind::ConstInteger)
            .then_some(u64::from(row.data_second) | (u64::from(row.data_third) << 32))
    }

    fn is_base_type(&self, type_id: TypeId) -> bool {
        type_id.zero_based_index() < self.base.rows.len()
    }

    fn push_extent(&mut self, extent: typed_trees::side_table::FixedArrayExtent) -> u32 {
        if let Some(pos) = self.base.array_extents.iter().position(|&e| e == extent) {
            return (pos + 1) as u32;
        }
        if let Some(pos) = self.extra_extents.iter().position(|&e| e == extent) {
            return (self.base.array_extents.len() + pos + 1) as u32;
        }
        let id = u32::try_from(self.base.array_extents.len() + self.extra_extents.len() + 1)
            .expect("reflected array extent pool exceeds u32");
        self.extra_extents.push(extent);
        id
    }

    fn push_arguments(&mut self, arguments: &[u32]) -> (u32, u32) {
        let start = u32::try_from(self.base.arguments.len() + self.extra_arguments.len())
            .expect("reflected argument pool exceeds u32");
        let count = u32::try_from(arguments.len()).expect("reflected argument count exceeds u32");
        self.extra_arguments.extend_from_slice(arguments);
        (start, count)
    }

    fn all_rows(&self) -> impl Iterator<Item = (usize, typed_trees::side_table::TypeRow)> + '_ {
        self.base
            .rows
            .iter()
            .copied()
            .chain(self.extra_rows.iter().copied())
            .enumerate()
    }

    fn find_or_intern_simple(
        &mut self,
        kind: TypeKind,
        data_first: u32,
        data_second: u32,
        data_third: u32,
    ) -> TypeId {
        let target_row = typed_trees::side_table::TypeRow {
            kind,
            data_first,
            data_second,
            data_third,
        };
        if let Some((slot, _)) = self.all_rows().find(|&(_, row)| row == target_row) {
            return TypeId::from_zero_based(slot);
        }
        let slot = self.base.rows.len() + self.extra_rows.len();
        self.extra_rows.push(target_row);
        TypeId::from_zero_based(slot)
    }

    fn find_or_intern_tuple(&mut self, elements: &[u32]) -> TypeId {
        let count = u32::try_from(elements.len()).expect("tuple element count exceeds u32");
        if let Some((slot, _)) = self.all_rows().find(|&(_, row)| {
            row.kind == TypeKind::Tuple
                && row.data_second == count
                && self.arguments_slice(row.data_first, row.data_second) == elements
        }) {
            return TypeId::from_zero_based(slot);
        }
        let (start, len) = self.push_arguments(elements);
        let slot = self.base.rows.len() + self.extra_rows.len();
        self.extra_rows.push(typed_trees::side_table::TypeRow {
            kind: TypeKind::Tuple,
            data_first: start,
            data_second: len,
            data_third: 0,
        });
        TypeId::from_zero_based(slot)
    }

    fn find_or_intern_generic_instance(&mut self, owner_symbol: u32, arguments: &[u32]) -> TypeId {
        let count = u32::try_from(arguments.len()).expect("generic argument count exceeds u32");
        if let Some((slot, _)) = self.all_rows().find(|&(_, row)| {
            row.kind == TypeKind::GenericInstance
                && row.data_first == owner_symbol
                && row.data_third == count
                && self.arguments_slice(row.data_second, row.data_third) == arguments
        }) {
            return TypeId::from_zero_based(slot);
        }
        let (start, len) = self.push_arguments(arguments);
        let slot = self.base.rows.len() + self.extra_rows.len();
        self.extra_rows.push(typed_trees::side_table::TypeRow {
            kind: TypeKind::GenericInstance,
            data_first: owner_symbol,
            data_second: start,
            data_third: len,
        });
        TypeId::from_zero_based(slot)
    }

    fn find_or_intern_machine(&mut self, parameters: &[u32], return_type_raw: u32) -> TypeId {
        let count = u32::try_from(parameters.len()).expect("machine parameter count exceeds u32");
        if let Some((slot, _)) = self.all_rows().find(|&(_, row)| {
            row.kind == TypeKind::Machine
                && row.data_second == count
                && row.data_third == return_type_raw
                && self.arguments_slice(row.data_first, row.data_second) == parameters
        }) {
            return TypeId::from_zero_based(slot);
        }
        let (start, len) = self.push_arguments(parameters);
        let slot = self.base.rows.len() + self.extra_rows.len();
        self.extra_rows.push(typed_trees::side_table::TypeRow {
            kind: TypeKind::Machine,
            data_first: start,
            data_second: len,
            data_third: return_type_raw,
        });
        TypeId::from_zero_based(slot)
    }
}

fn side_table_type_geometry_and_source(
    context: &SideTableContext<'_>,
    pool: &mut ReflectedTypePool<'_>,
    type_id: TypeId,
    target: &LayoutTargetFacts,
) -> Result<
    (
        StorageGeometry,
        PlanLaidSchemaFieldKind,
        PlanLaidFieldLayoutSource,
    ),
    String,
> {
    if pool.is_base_type(type_id)
        && let Some(entry) = context.prepared.fixed_layouts.iter().find(|entry| {
            entry.layout_storage_type == type_id.raw()
                && entry.target_name.as_ref() == target.profile.as_ref()
        })
    {
        return Ok((
            StorageGeometry {
                byte_size: entry.byte_size,
                byte_alignment: entry.byte_alignment,
            },
            PlanLaidSchemaFieldKind::Nested,
            PlanLaidFieldLayoutSource::Explicit,
        ));
    }
    let (geometry, kind) = side_table_type_geometry_in_pool(context, pool, type_id, target)?;
    let layout_source = match kind {
        PlanLaidSchemaFieldKind::Scalar => PlanLaidFieldLayoutSource::Scalar,
        PlanLaidSchemaFieldKind::Repeated => {
            if is_scalar_array_type(pool, type_id) {
                PlanLaidFieldLayoutSource::Scalar
            } else {
                PlanLaidFieldLayoutSource::Default
            }
        }
        PlanLaidSchemaFieldKind::Nested => PlanLaidFieldLayoutSource::Default,
    };
    Ok((geometry, kind, layout_source))
}

#[cfg(test)]
fn representation_bits(
    context: &SideTableContext<'_>,
    field_type: TypeId,
    target: &LayoutTargetFacts,
) -> Option<u64> {
    let pool = ReflectedTypePool::new(&context.typed.type_pool);
    representation_bits_in_pool(&pool, field_type, target)
}

fn representation_bits_in_pool(
    pool: &ReflectedTypePool<'_>,
    field_type: TypeId,
    target: &LayoutTargetFacts,
) -> Option<u64> {
    let row = pool.row(field_type)?;
    match row.kind {
        TypeKind::Bool => row.boolean_width(),
        // Only `address` (`data_first == 0, data_second == 0, data_third == 0`)
        // carries a target pointer bit width; unbounded `i`/`u` (`data_third == 1`)
        // has no finite storage representation.
        TypeKind::Int if row.data_second == 0 => (row.data_first == 0 && row.data_third == 0)
            .then(|| target.pointer_size.checked_mul(8))
            .flatten(),
        TypeKind::Int if row.data_third == 0 => Some(u64::from(row.data_second)),
        TypeKind::Int => None,
        TypeKind::Float => Some(u64::from(row.data_first)),
        TypeKind::PolicyInteger | TypeKind::ConstInteger | TypeKind::ClassifiedScalar => {
            representation_bits_in_pool(pool, TypeId::new(row.data_first)?, target)
        }
        TypeKind::Unit
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::Data
        | TypeKind::GenericParam
        | TypeKind::Reference
        | TypeKind::Slice
        | TypeKind::Array
        | TypeKind::Tuple
        | TypeKind::GenericInstance
        | TypeKind::Machine
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger => None,
    }
}

fn is_scalar_array_type(pool: &ReflectedTypePool<'_>, type_id: TypeId) -> bool {
    let Some(row) = pool.row(type_id) else {
        return false;
    };
    match row.kind {
        TypeKind::Array => {
            TypeId::new(row.data_first).is_some_and(|elem| is_scalar_array_type(pool, elem))
        }
        TypeKind::Int => row.data_third == 0 && (row.data_second != 0 || row.data_first == 0),
        TypeKind::Unit
        | TypeKind::Never
        | TypeKind::Bool
        | TypeKind::Float
        | TypeKind::Reference
        | TypeKind::Machine
        | TypeKind::Slice
        | TypeKind::Str => true,
        TypeKind::PolicyInteger | TypeKind::ConstInteger | TypeKind::ClassifiedScalar => {
            TypeId::new(row.data_first).is_some_and(|carrier| is_scalar_array_type(pool, carrier))
        }
        TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::Data
        | TypeKind::GenericParam
        | TypeKind::Tuple
        | TypeKind::GenericInstance
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger => false,
    }
}

#[cfg(test)]
fn side_table_type_geometry(
    context: &SideTableContext<'_>,
    type_id: TypeId,
    target: &LayoutTargetFacts,
) -> Result<(StorageGeometry, PlanLaidSchemaFieldKind), String> {
    let mut pool = ReflectedTypePool::new(&context.typed.type_pool);
    side_table_type_geometry_in_pool(context, &mut pool, type_id, target)
}

fn side_table_type_geometry_in_pool(
    context: &SideTableContext<'_>,
    pool: &mut ReflectedTypePool<'_>,
    type_id: TypeId,
    target: &LayoutTargetFacts,
) -> Result<(StorageGeometry, PlanLaidSchemaFieldKind), String> {
    let mut visiting = Vec::new();
    side_table_type_geometry_inner(
        context,
        pool,
        type_id,
        target,
        &mut visiting,
        layout_planning::field_integer_geometry,
    )
}

fn resolve_array_extent_in_pool(
    context: &SideTableContext<'_>,
    pool: &ReflectedTypePool<'_>,
    array_type: TypeId,
) -> Option<u64> {
    match pool.array_extent(array_type) {
        typed_trees::side_table::FixedArrayExtent::Literal(length) => Some(length),
        typed_trees::side_table::FixedArrayExtent::ConstParameter { symbol_slot } => {
            match context.prepared.symbol_const_value(symbol_slot)? {
                PreparedConstValue::Uint(length) => Some(length),
                PreparedConstValue::Int(length) => u64::try_from(length).ok(),
                _ => None,
            }
        }
        typed_trees::side_table::FixedArrayExtent::Expression {
            expression_slot, ..
        } => match context.prepared.expression_const_value(expression_slot)? {
            PreparedConstValue::Uint(length) => Some(length),
            PreparedConstValue::Int(length) => u64::try_from(length).ok(),
            _ => None,
        },
        typed_trees::side_table::FixedArrayExtent::Missing => {
            if pool.is_base_type(array_type) {
                resolve_array_extent_from_side_tables(context, array_type)
            } else {
                None
            }
        }
    }
}

fn side_table_type_geometry_inner(
    context: &SideTableContext<'_>,
    pool: &mut ReflectedTypePool<'_>,
    type_id: TypeId,
    target: &LayoutTargetFacts,
    visiting: &mut Vec<u32>,
    integer_geometry: fn(u16) -> Option<StorageGeometry>,
) -> Result<(StorageGeometry, PlanLaidSchemaFieldKind), String> {
    let row = pool
        .row(type_id)
        .ok_or("layout field type id is out of bounds")?;
    match row.kind {
        TypeKind::Unit | TypeKind::Never => Ok((
            StorageGeometry {
                byte_size: 0,
                byte_alignment: 1,
            },
            PlanLaidSchemaFieldKind::Scalar,
        )),
        TypeKind::Bool => {
            let width = row
                .boolean_width()
                .ok_or("missing layout field Boolean width")?;
            let geometry = u16::try_from(width)
                .ok()
                .and_then(integer_geometry)
                .ok_or_else(|| format!("unsupported layout field Boolean width {width}"))?;
            Ok((geometry, PlanLaidSchemaFieldKind::Scalar))
        }
        TypeKind::Int => {
            // Only `address` (`data_first == 0, data_second == 0, data_third == 0`)
            // depends on pointer geometry; unbounded `i`/`u` (`data_second == 0,
            // data_third == 1`) have no fixed storage layout (`numeric_values.md`).
            let geometry = match row.data_second {
                0 if row.data_first == 0 && row.data_third == 0 => StorageGeometry {
                    byte_size: target.pointer_size,
                    byte_alignment: target.pointer_alignment,
                },
                0 => {
                    return Err(
                        "unbounded integer type (`i`/`u`) has no fixed storage layout".into(),
                    );
                }
                _ if row.data_third != 0 => {
                    return Err("unsupported layout field integer representation".into());
                }
                width => u16::try_from(width)
                    .ok()
                    .and_then(integer_geometry)
                    .ok_or_else(|| format!("unsupported layout field integer width {width}"))?,
            };
            Ok((geometry, PlanLaidSchemaFieldKind::Scalar))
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
        TypeKind::Reference | TypeKind::Machine => Ok((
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
        TypeKind::PolicyInteger | TypeKind::ConstInteger | TypeKind::ClassifiedScalar => {
            let carrier = TypeId::new(row.data_first)
                .ok_or("policy/const/classified scalar type has no carrier type")?;
            side_table_type_geometry_inner(
                context,
                pool,
                carrier,
                target,
                visiting,
                integer_geometry,
            )
        }
        TypeKind::Array => {
            let element_type =
                TypeId::new(row.data_first).ok_or("array type has no element type")?;
            let length = resolve_array_extent_in_pool(context, pool, type_id)
                .ok_or("array layout field has no evaluated constant extent")?;
            // An array repeats standalone elements, including when the
            // array itself is a record field. Keep direct fields distinct.
            let (element, _) = side_table_type_geometry_inner(
                context,
                pool,
                element_type,
                target,
                visiting,
                layout_planning::standalone_integer_geometry,
            )?;
            let array =
                LayoutSummary::fixed_array(LayoutSummary::primitive(element, false), length)
                    .map_err(|_| "array layout byte size overflows u64")?;
            Ok((array.geometry, PlanLaidSchemaFieldKind::Repeated))
        }
        TypeKind::Tuple => {
            let element_ids: Vec<u32> = pool
                .arguments_slice(row.data_first, row.data_second)
                .to_vec();
            let mut offset = 0u64;
            let mut max_align = 1u64;
            for element_raw in element_ids {
                let element_type =
                    TypeId::new(element_raw).ok_or("tuple element has invalid type id")?;
                let (geom, _) = side_table_type_geometry_inner(
                    context,
                    pool,
                    element_type,
                    target,
                    visiting,
                    layout_planning::field_integer_geometry,
                )?;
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
        TypeKind::Data => {
            side_table_data_geometry_inner(context, pool, row.data_first, &[], target, visiting)
        }
        TypeKind::GenericInstance => {
            if pool.is_base_type(type_id)
                && let Some(entry) = context.prepared.fixed_layouts.iter().find(|entry| {
                    entry.layout_storage_type == type_id.raw()
                        && entry.target_name.as_ref() == target.profile.as_ref()
                })
            {
                return Ok((
                    StorageGeometry {
                        byte_size: entry.byte_size,
                        byte_alignment: entry.byte_alignment,
                    },
                    PlanLaidSchemaFieldKind::Nested,
                ));
            }
            // Fall back to Data reflection for non-LayoutStorage generic records
            // (e.g. Envelope<'view, T> when T is a reference or scalar).
            let data_symbol_id = row.data_first;
            let type_arguments: Vec<u32> = pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            side_table_data_geometry_inner(
                context,
                pool,
                data_symbol_id,
                &type_arguments,
                target,
                visiting,
            )
        }
        TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::GenericParam
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger => Err(format!(
            "non-layout type kind {:?} cannot have a fixed storage layout",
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

fn side_table_data_geometry_inner(
    context: &SideTableContext<'_>,
    pool: &mut ReflectedTypePool<'_>,
    data_symbol_id: u32,
    type_arguments: &[u32],
    target: &LayoutTargetFacts,
    visiting: &mut Vec<u32>,
) -> Result<(StorageGeometry, PlanLaidSchemaFieldKind), String> {
    if visiting.contains(&data_symbol_id) {
        return Err(format!(
            "recursive data declaration (symbol {data_symbol_id}) cannot have a fixed layout"
        ));
    }
    let data_item = context
        .syntax
        .roots
        .items
        .iter()
        .copied()
        .find(|&item_handle| {
            matches!(context.syntax.items.item(item_handle), Item::Data(_))
                && context
                    .resolved
                    .item_symbol(context.dense_index, item_handle)
                    .map(|symbol| symbol.raw())
                    == Some(data_symbol_id)
        })
        .ok_or_else(|| {
            format!(
                "nested layout field references data symbol {data_symbol_id} with no root declaration"
            )
        })?;
    let Item::Data(data) = context.syntax.items.item(data_item) else {
        unreachable!();
    };
    let type_parameters = context.syntax.items.type_parameters(data.type_parameters);
    visiting.push(data_symbol_id);
    let mut record_offset = 0u64;
    let mut record_align = 1u64;
    let mut has_variants = false;
    let mut max_variant_size = 0u64;
    let mut max_variant_align = 1u64;

    for member in context.syntax.items.data_members(data.members) {
        match member {
            DataMember::Field(field) if !field.relevance.is_erased() => {
                let type_slot = context
                    .dense_index
                    .type_reference_slot(field.type_reference)
                    .ok_or("nested data field type reference is not indexed")?;
                let raw_field_type = context
                    .typed
                    .type_reference_type(type_slot)
                    .ok_or("nested data field has no resolved side-table type")?;
                let field_type = substitute_type_param(
                    context,
                    pool,
                    raw_field_type,
                    type_parameters,
                    type_arguments,
                    0,
                );
                let (geom, _) = side_table_type_geometry_inner(
                    context,
                    pool,
                    field_type,
                    target,
                    visiting,
                    layout_planning::field_integer_geometry,
                )?;
                record_offset = align_up(record_offset, geom.byte_alignment)?;
                record_offset = record_offset
                    .checked_add(geom.byte_size)
                    .ok_or("nested data layout byte size overflows u64")?;
                record_align = record_align.max(geom.byte_alignment);
            }
            DataMember::Variant(variant) => {
                has_variants = true;
                let mut variant_offset = 0u64;
                let mut variant_align = 1u64;
                for payload_field in context
                    .syntax
                    .items
                    .data_payload_fields(variant.payload)
                    .iter()
                    .filter(|candidate| !candidate.relevance.is_erased())
                {
                    let type_slot = context
                        .dense_index
                        .type_reference_slot(payload_field.type_reference)
                        .ok_or("nested variant payload type reference is not indexed")?;
                    let raw_field_type = context
                        .typed
                        .type_reference_type(type_slot)
                        .ok_or("nested variant payload has no resolved side-table type")?;
                    let field_type = substitute_type_param(
                        context,
                        pool,
                        raw_field_type,
                        type_parameters,
                        type_arguments,
                        0,
                    );
                    let (geom, _) = side_table_type_geometry_inner(
                        context,
                        pool,
                        field_type,
                        target,
                        visiting,
                        layout_planning::field_integer_geometry,
                    )?;
                    variant_offset = align_up(variant_offset, geom.byte_alignment)?;
                    variant_offset = variant_offset
                        .checked_add(geom.byte_size)
                        .ok_or("nested variant layout byte size overflows u64")?;
                    variant_align = variant_align.max(geom.byte_alignment);
                }
                max_variant_size = max_variant_size.max(align_up(variant_offset, variant_align)?);
                max_variant_align = max_variant_align.max(variant_align);
            }
            DataMember::Field(_) | DataMember::Retired(_) => {}
        }
    }
    visiting.pop();

    let geometry = if has_variants {
        let tag_align = target.case_tag_alignment.max(1);
        let total_align = tag_align.max(max_variant_align);
        let payload_offset = align_up(target.case_tag_size, max_variant_align)?;
        let total_size = align_up(
            payload_offset
                .checked_add(max_variant_size)
                .ok_or("nested tagged enum layout byte size overflows u64")?,
            total_align,
        )?;
        StorageGeometry {
            byte_size: total_size,
            byte_alignment: total_align,
        }
    } else {
        StorageGeometry {
            byte_size: align_up(record_offset, record_align)?,
            byte_alignment: record_align,
        }
    };
    Ok((geometry, PlanLaidSchemaFieldKind::Nested))
}

fn substitute_type_param(
    context: &SideTableContext<'_>,
    pool: &mut ReflectedTypePool<'_>,
    type_id: TypeId,
    type_parameters: &[syntax_trees::item::TypeParameter],
    type_arguments: &[u32],
    depth: usize,
) -> TypeId {
    if type_arguments.is_empty() || type_parameters.is_empty() || depth > 16 {
        return type_id;
    }
    let Some(row) = pool.row(type_id) else {
        return type_id;
    };
    match row.kind {
        TypeKind::GenericParam => {
            let parameter_symbol = row.data_first;
            for (parameter_index, parameter) in type_parameters.iter().enumerate() {
                let matches_sym = context
                    .resolved
                    .parameter_symbol(parameter.name.source_span())
                    .map(|symbol| symbol.raw())
                    == Some(parameter_symbol);
                if matches_sym
                    && let Some(&arg_raw) = type_arguments.get(parameter_index)
                    && let Some(arg_ty) = TypeId::new(arg_raw)
                {
                    return arg_ty;
                }
            }
            type_id
        }
        TypeKind::Reference => {
            let Some(referent) = TypeId::new(row.data_first) else {
                return type_id;
            };
            let substituted = substitute_type_param(
                context,
                pool,
                referent,
                type_parameters,
                type_arguments,
                depth + 1,
            );
            if substituted == referent {
                return type_id;
            }
            pool.find_or_intern_simple(TypeKind::Reference, substituted.raw(), row.data_second, 0)
        }
        TypeKind::Slice => {
            let Some(element) = TypeId::new(row.data_first) else {
                return type_id;
            };
            let substituted = substitute_type_param(
                context,
                pool,
                element,
                type_parameters,
                type_arguments,
                depth + 1,
            );
            if substituted == element {
                return type_id;
            }
            pool.find_or_intern_simple(TypeKind::Slice, substituted.raw(), 0, 0)
        }
        TypeKind::Array => {
            let Some(element) = TypeId::new(row.data_first) else {
                return type_id;
            };
            let substituted_element = substitute_type_param(
                context,
                pool,
                element,
                type_parameters,
                type_arguments,
                depth + 1,
            );
            let mut extent_id = row.data_second;
            if let typed_trees::side_table::FixedArrayExtent::ConstParameter { symbol_slot } =
                pool.array_extent(type_id)
            {
                for (parameter_index, parameter) in type_parameters.iter().enumerate() {
                    let matches_sym = context
                        .resolved
                        .parameter_symbol(parameter.name.source_span())
                        .map(|symbol| symbol.raw())
                        == Some(symbol_slot);
                    if matches_sym
                        && let Some(&arg_raw) = type_arguments.get(parameter_index)
                        && let Some(arg_ty) = TypeId::new(arg_raw)
                        && let Some(const_len) = pool.const_u64_value(arg_ty)
                    {
                        extent_id = pool.push_extent(
                            typed_trees::side_table::FixedArrayExtent::Literal(const_len),
                        );
                        break;
                    }
                }
            }
            if substituted_element == element && extent_id == row.data_second {
                return type_id;
            }
            pool.find_or_intern_simple(TypeKind::Array, substituted_element.raw(), extent_id, 0)
        }
        TypeKind::Tuple => {
            let original: Vec<u32> = pool
                .arguments_slice(row.data_first, row.data_second)
                .to_vec();
            let mut changed = false;
            let mut substituted = Vec::with_capacity(original.len());
            for raw_elem in original {
                if let Some(elem_ty) = TypeId::new(raw_elem) {
                    let next_ty = substitute_type_param(
                        context,
                        pool,
                        elem_ty,
                        type_parameters,
                        type_arguments,
                        depth + 1,
                    );
                    changed |= next_ty != elem_ty;
                    substituted.push(next_ty.raw());
                } else {
                    substituted.push(raw_elem);
                }
            }
            if !changed {
                return type_id;
            }
            pool.find_or_intern_tuple(&substituted)
        }
        TypeKind::GenericInstance => {
            let original: Vec<u32> = pool
                .arguments_slice(row.data_second, row.data_third)
                .to_vec();
            let mut changed = false;
            let mut substituted = Vec::with_capacity(original.len());
            for raw_arg in original {
                if let Some(arg_ty) = TypeId::new(raw_arg) {
                    let next_ty = substitute_type_param(
                        context,
                        pool,
                        arg_ty,
                        type_parameters,
                        type_arguments,
                        depth + 1,
                    );
                    changed |= next_ty != arg_ty;
                    substituted.push(next_ty.raw());
                } else {
                    substituted.push(raw_arg);
                }
            }
            if !changed {
                return type_id;
            }
            pool.find_or_intern_generic_instance(row.data_first, &substituted)
        }
        TypeKind::PolicyInteger | TypeKind::ConstInteger | TypeKind::ClassifiedScalar => {
            let Some(carrier) = TypeId::new(row.data_first) else {
                return type_id;
            };
            let substituted = substitute_type_param(
                context,
                pool,
                carrier,
                type_parameters,
                type_arguments,
                depth + 1,
            );
            if substituted == carrier {
                return type_id;
            }
            pool.find_or_intern_simple(row.kind, substituted.raw(), row.data_second, row.data_third)
        }
        TypeKind::Machine => {
            let original_params: Vec<u32> = pool
                .arguments_slice(row.data_first, row.data_second)
                .to_vec();
            let mut changed = false;
            let mut substituted_params = Vec::with_capacity(original_params.len());
            for raw_param in original_params {
                if let Some(param_ty) = TypeId::new(raw_param) {
                    let next_ty = substitute_type_param(
                        context,
                        pool,
                        param_ty,
                        type_parameters,
                        type_arguments,
                        depth + 1,
                    );
                    changed |= next_ty != param_ty;
                    substituted_params.push(next_ty.raw());
                } else {
                    substituted_params.push(raw_param);
                }
            }
            let substituted_return = if let Some(ret_ty) = TypeId::new(row.data_third) {
                let next_ty = substitute_type_param(
                    context,
                    pool,
                    ret_ty,
                    type_parameters,
                    type_arguments,
                    depth + 1,
                );
                changed |= next_ty != ret_ty;
                next_ty.raw()
            } else {
                row.data_third
            };
            if !changed {
                return type_id;
            }
            pool.find_or_intern_machine(&substituted_params, substituted_return)
        }
        TypeKind::Unit
        | TypeKind::Bool
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::Data
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger => type_id,
    }
}

fn type_has_unresolved_generic_param(
    typed: &TypedSideTable,
    type_id: TypeId,
    depth: usize,
) -> bool {
    // Fail closed as unresolved past depth 16 so malformed cyclic type graphs
    // cannot overflow the stack during candidate filtering.
    if depth > 16 {
        return true;
    }
    let Some(row) = typed.type_pool.row(type_id) else {
        return false;
    };
    match row.kind {
        TypeKind::GenericParam => true,
        TypeKind::Reference | TypeKind::Slice | TypeKind::Array => TypeId::new(row.data_first)
            .is_some_and(|inner| type_has_unresolved_generic_param(typed, inner, depth + 1)),
        TypeKind::Tuple => typed
            .type_pool
            .arguments_slice(row.data_first, row.data_second)
            .iter()
            .any(|&arg| {
                TypeId::new(arg).is_some_and(|arg_type| {
                    type_has_unresolved_generic_param(typed, arg_type, depth + 1)
                })
            }),
        TypeKind::GenericInstance => typed
            .type_pool
            .arguments_slice(row.data_second, row.data_third)
            .iter()
            .any(|&arg| {
                TypeId::new(arg).is_some_and(|arg_type| {
                    type_has_unresolved_generic_param(typed, arg_type, depth + 1)
                })
            }),
        _ => false,
    }
}

fn reflect_data_layout_schema_with_args(
    context: &SideTableContext<'_>,
    data_item: ItemHandle,
    type_arguments: &[u32],
    target: &LayoutTargetFacts,
) -> Result<(LayoutSchema, Vec<std::sync::Arc<str>>), String> {
    let Item::Data(data) = context.syntax.items.item(data_item) else {
        return Err("fixed-layout side-table reflection requires a data declaration".into());
    };
    if data.quotient.is_some() {
        return Err("layout reflection needs the selected quotient representation".into());
    }
    let type_parameters = context.syntax.items.type_parameters(data.type_parameters);
    let mut pool = ReflectedTypePool::new(&context.typed.type_pool);
    let mut last_key = 0u64;
    let mut next_key = || {
        last_key = last_key
            .checked_add(1)
            .ok_or("layout schema exceeds u64 keys")?;
        Ok::<_, String>(last_key)
    };
    let mut raw_retired = Vec::new();
    let mut fields_with_names: Vec<(PlanLaidSchemaField, std::sync::Arc<str>)> = Vec::new();
    let mut cases = Vec::new();
    let mut live_field_pos = 0u32;
    for member in context.syntax.items.data_members(data.members) {
        match member {
            DataMember::Retired(identity) => raw_retired.push(*identity),
            DataMember::Field(field) if !field.relevance.is_erased() => {
                let type_slot = context
                    .dense_index
                    .type_reference_slot(field.type_reference)
                    .ok_or("layout field type reference is not indexed")?;
                let raw_field_type = context
                    .typed
                    .type_reference_type(type_slot)
                    .ok_or("layout field has no resolved side-table type")?;
                let field_type = substitute_type_param(
                    context,
                    &mut pool,
                    raw_field_type,
                    type_parameters,
                    type_arguments,
                    0,
                );
                let (geometry, kind, layout_source) =
                    side_table_type_geometry_and_source(context, &mut pool, field_type, target)?;
                let schema_field = PlanLaidSchemaField {
                    representation_bits: representation_bits_in_pool(&pool, field_type, target),
                    schema_field: SymbolHandle::invalid(),
                    declaration_position: live_field_pos,
                    key: next_key()?,
                    identity: field.identity,
                    byte_size: geometry.byte_size,
                    byte_alignment: geometry.byte_alignment,
                    kind,
                    layout_source,
                };
                live_field_pos = live_field_pos
                    .checked_add(1)
                    .ok_or("layout field position exceeds u32")?;
                fields_with_names.push((
                    schema_field,
                    std::sync::Arc::from(field.name.as_str(context.syntax)),
                ));
            }
            DataMember::Variant(variant) => {
                let key = next_key()?;
                let mut payload_fields = Vec::new();
                for (payload_pos, payload_field) in context
                    .syntax
                    .items
                    .data_payload_fields(variant.payload)
                    .iter()
                    .filter(|candidate| !candidate.relevance.is_erased())
                    .enumerate()
                {
                    let type_slot = context
                        .dense_index
                        .type_reference_slot(payload_field.type_reference)
                        .ok_or("layout variant payload type reference is not indexed")?;
                    let raw_field_type = context
                        .typed
                        .type_reference_type(type_slot)
                        .ok_or("layout variant payload has no resolved side-table type")?;
                    let field_type = substitute_type_param(
                        context,
                        &mut pool,
                        raw_field_type,
                        type_parameters,
                        type_arguments,
                        0,
                    );
                    let (geometry, kind, layout_source) = side_table_type_geometry_and_source(
                        context, &mut pool, field_type, target,
                    )?;
                    payload_fields.push(PlanLaidSchemaField {
                        representation_bits: representation_bits_in_pool(&pool, field_type, target),
                        schema_field: SymbolHandle::invalid(),
                        declaration_position: u32::try_from(payload_pos)
                            .map_err(|_| "layout payload field position exceeds u32")?,
                        key: next_key()?,
                        identity: payload_field.identity,
                        byte_size: geometry.byte_size,
                        byte_alignment: geometry.byte_alignment,
                        kind,
                        layout_source,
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

fn validate_to_prepared_entry(
    layout_storage_type: u32,
    value_symbol_id: u32,
    policy_symbol_id: u32,
    policy_const_args: Vec<u64>,
    policy_identity: String,
    plan_identity: String,
    layout_schema: &LayoutSchema,
    field_names: &[std::sync::Arc<str>],
    target: &LayoutTargetFacts,
    result: &BuildTimeValue,
) -> Result<PreparedFixedLayoutEntry, String> {
    let evaluated = validate_returned_layout_from_side_tables_with_endianness(
        layout_schema,
        field_names,
        result,
        target.little_endian,
    )?;
    let report_entries: Vec<layout_plans::LayoutFieldEntryReport> = evaluated
        .entries
        .iter()
        .map(|entry| {
            let member_identity = layout_schema
                .fields
                .iter()
                .find(|field| field.key == entry.key)
                .and_then(|field| field.identity);
            layout_plans::LayoutFieldEntryReport {
                field: std::sync::Arc::clone(&entry.field_name),
                member_identity,
                placement: entry.placement,
            }
        })
        .collect();
    let report = layout_plans::LayoutPlanReport {
        size: Some(evaluated.byte_size),
        align: evaluated.byte_alignment,
        offsets: None,
        entries: report_entries,
        schema_report_fingerprint: 0,
    };
    let mut field_storages = Vec::with_capacity(layout_schema.fields.len());
    for (index, source_field) in layout_schema.fields.iter().enumerate() {
        let name = field_names.get(index).map(AsRef::as_ref).unwrap_or("");
        let storage = source_field
            .record_storage(&report, name)
            .map_err(str::to_owned)?;
        field_storages.push(PreparedFieldStorage {
            declaration_position: source_field.declaration_position,
            storage,
        });
    }
    Ok(PreparedFixedLayoutEntry {
        layout_storage_type,
        value_symbol_id,
        policy_symbol_id,
        policy_const_args,
        target_name: Box::from(target.profile.as_ref()),
        pointer_size: target.pointer_size,
        pointer_alignment: target.pointer_alignment,
        case_tag_size: target.case_tag_size,
        case_tag_alignment: target.case_tag_alignment,
        little_endian: target.little_endian,
        policy_identity: policy_identity.into_boxed_str(),
        plan_identity: plan_identity.into_boxed_str(),
        schema_fields: layout_schema.fields.clone(),
        retired_field_identities: layout_schema.retired.clone(),
        byte_size: evaluated.byte_size,
        byte_alignment: evaluated.byte_alignment,
        field_storages,
        private_fields: Vec::new(),
        is_overlay: evaluated.is_overlay,
        overlay_members: evaluated.overlay_members,
        tagged: evaluated.tagged,
    })
}

// LayoutPlan deliberately has no visible entry for a private slot. Preserve
// the complete literal placement separately for later layout admission.
fn private_placement(
    syntax: &SyntaxTrees,
    argument: syntax_trees::expression::ExpressionHandle,
    whole: bool,
) -> Option<LayoutPlacementReport> {
    use syntax_trees::expression::ExpressionNode;
    let integer = |expr| match syntax.expressions.expression(expr) {
        ExpressionNode::Integer(literal) => literal.value_u64(),
        _ => None,
    };
    if whole {
        return Some(LayoutPlacementReport::At {
            offset: integer(argument)?,
        });
    }
    let ExpressionNode::StructLiteral(handle) = syntax.expressions.expression(argument) else {
        return None;
    };
    let literal = syntax.expressions.struct_literal(*handle);
    let fields = syntax.expressions.struct_fields(literal.fields);
    // Syntax preserves the qualified constructor. The evaluated FieldPlan
    // decoder takes the case name alone.
    let mut path = literal.constructor_name.as_str(syntax).rsplit("::");
    let case = path.next()?;
    if path.next().is_some_and(|owner| owner != "FieldPlan") {
        return None;
    }
    let value = BuildTimeValue::Case {
        variant: case.into(),
        payload: fields
            .iter()
            .map(|field| {
                Some((
                    field.name.as_str(syntax).into(),
                    BuildTimeValue::Int(integer(field.value)? as i64),
                ))
            })
            .collect::<Option<_>>()?,
    };
    match placements::field_plan(&value).ok()? {
        FieldPlan::Place(placement) => Some(placement),
        FieldPlan::CaseTag { .. } | FieldPlan::Overlay { .. } => None,
    }
}

fn collect_private_fields_in_expression(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    expression_handle: syntax_trees::expression::ExpressionHandle,
    out: &mut Vec<prepared_source::side_table::PreparedPrivateFieldStorage>,
) {
    use syntax_trees::expression::ExpressionNode;
    if !expression_handle.is_valid() {
        return;
    }
    match syntax.expressions.expression(expression_handle) {
        ExpressionNode::Call(call) => {
            let callee_name_and_arguments = if call.callee.is_valid()
                && let ExpressionNode::Name {
                    members,
                    application,
                } = syntax.expressions.expression(call.callee)
            {
                let name = syntax
                    .expressions
                    .identifier_path_members(*members)
                    .last()
                    .map(|id| id.as_str(syntax))
                    .unwrap_or("");
                let app_arguments = application
                    .as_deref()
                    .map(|app| &app.arguments[..])
                    .unwrap_or(&[]);
                (name, app_arguments)
            } else {
                ("", &[][..])
            };
            let target_name = if !call.target.as_str(syntax).is_empty() {
                call.target.as_str(syntax)
            } else {
                callee_name_and_arguments.0
            };
            let explicit_static_arguments = if !call.machine_arguments.is_empty() {
                &call.machine_arguments[..]
            } else {
                callee_name_and_arguments.1
            };
            let arguments = syntax.expressions.expression_handles(call.arguments);
            let bare_target_name = target_name.rsplit("::").next().unwrap_or(target_name);
            if matches!(
                bare_target_name,
                "layout_plan_place_private" | "layout_plan_place_private_field"
            ) && explicit_static_arguments.len() == 1
                && arguments.len() == 2
            {
                let slot_argument = &explicit_static_arguments[0];
                let slot_symbol_id = resolved
                    .static_argument_symbol(dense_index, slot_argument)
                    .filter(|slot| resolved.conformance_trait(*slot).is_some())
                    .map(|symbol| symbol.raw());
                let placement = private_placement(
                    syntax,
                    arguments[1],
                    bare_target_name == "layout_plan_place_private",
                );
                if let (Some(slot_symbol_id), Some(placement)) = (slot_symbol_id, placement) {
                    out.push(prepared_source::side_table::PreparedPrivateFieldStorage {
                        slot_symbol_id,
                        selection: None,
                        placement,
                    });
                }
            }
            collect_private_fields_in_expression(syntax, dense_index, resolved, call.callee, out);
            collect_private_fields_in_expression(syntax, dense_index, resolved, call.receiver, out);
            for &arg in arguments {
                collect_private_fields_in_expression(syntax, dense_index, resolved, arg, out);
            }
        }
        ExpressionNode::Block(block) => {
            collect_private_fields_in_statements(
                syntax,
                dense_index,
                resolved,
                block.statements,
                out,
            );
            if block.tail.is_valid() {
                collect_private_fields_in_expression(
                    syntax,
                    dense_index,
                    resolved,
                    block.tail,
                    out,
                );
            }
        }
        ExpressionNode::Match(match_expr) => {
            for arm in syntax.expressions.match_arms(match_expr.arms) {
                collect_private_fields_in_expression(syntax, dense_index, resolved, arm.value, out);
            }
        }
        ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Binary(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Cast(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Member(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
}

fn collect_private_fields_in_statements(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    statements: arena::HandleSpan<syntax_trees::statement::StatementHandle>,
    out: &mut Vec<prepared_source::side_table::PreparedPrivateFieldStorage>,
) {
    use syntax_trees::statement::StatementNode;
    for &stmt_handle in syntax.items.statements(statements) {
        match syntax.statements.statement(stmt_handle) {
            StatementNode::Transition(transition_handle) => {
                let transition = syntax.statements.transition(*transition_handle);
                if let syntax_trees::statement::TransitionTargetNode::Value(expr) =
                    syntax.statements.transition_target(transition.target)
                {
                    collect_private_fields_in_expression(syntax, dense_index, resolved, *expr, out);
                }
            }
            StatementNode::LocalData(local_handle) => {
                let local = syntax.statements.local_data(*local_handle);
                collect_private_fields_in_expression(
                    syntax,
                    dense_index,
                    resolved,
                    local.initial_value,
                    out,
                );
            }
            StatementNode::Assignment(assign) => {
                collect_private_fields_in_expression(
                    syntax,
                    dense_index,
                    resolved,
                    assign.value,
                    out,
                );
            }
            StatementNode::Expression(expr) => {
                collect_private_fields_in_expression(syntax, dense_index, resolved, *expr, out);
            }
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::Call(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::Dispatch(_)
            | StatementNode::AuthoredAssembly(_) => {}
        }
    }
}

// A private placement cannot cover a public field, another slot, or a
// second copy of its own bits. Geometry is independent of entry admission.
fn validate_private_fields(entry: &PreparedFixedLayoutEntry) -> Result<(), String> {
    if entry.private_fields.is_empty() {
        return Ok(());
    }
    let mut occupied = Vec::new();
    for (field, schema) in entry.field_storages.iter().zip(&entry.schema_fields) {
        occupied.extend(
            field
                .storage
                .occupied_bits(schema.byte_size, entry.little_endian)?,
        );
    }
    let mut placements = entry.private_fields.clone();
    placements.sort_unstable_by_key(|field| field.slot_symbol_id);
    let mut private = Vec::new();
    for group in placements.chunk_by(|a, b| a.slot_symbol_id == b.slot_symbol_id) {
        let slot: Vec<_> = group.iter().map(|field| field.placement).collect();
        let ranges = layout_plans::validate_private_callback_placements(
            &slot,
            entry.pointer_size,
            entry.pointer_alignment,
            entry.byte_size,
            entry.byte_alignment,
        )?;
        if ranges.iter().any(|&(start, end)| {
            occupied
                .iter()
                .any(|&(lo, hi)| lo < u128::from(end) && u128::from(start) < hi)
        }) {
            return Err("private callback overlaps a public layout field".into());
        }
        private.extend(ranges);
    }
    private.sort_unstable();
    if private.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return Err("private callback slots overlap in destination storage".into());
    }
    Ok(())
}

// Only an unconditional top-level call on the single path that returned
// this plan can supply installation evidence. A syntax walk through a
// match or a second state cannot establish that the placement ran.
fn direct_selection(
    context: &LayoutSettlementContext<'_>,
    expr: syntax_trees::expression::ExpressionHandle,
    slot: u32,
) -> Option<prepared_source::side_table::PreparedPrivateSelection> {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::types::TypeReferenceNode;
    let LayoutSettlementContext {
        syntax,
        dense_index,
        resolved,
        root_items_by_symbol,
        ..
    } = *context;
    if !expr.is_valid() || !matches!(syntax.expressions.expression(expr), ExpressionNode::Call(_)) {
        return None;
    }
    let placement_machine = resolved.expression_symbol(dense_index, expr)?;
    let index = root_items_by_symbol
        .binary_search_by_key(&slot, |row| row.0)
        .ok()?;
    let Item::Conformance(decl) = syntax.items.item(root_items_by_symbol[index].1) else {
        return None;
    };
    let &[_, _, requirement] = syntax
        .type_references
        .type_reference_handles(decl.trait_arguments)
    else {
        return None;
    };
    let TypeReferenceNode::ConstExpression(reflection) =
        syntax.type_references.type_reference(requirement)
    else {
        return None;
    };
    let ExpressionNode::Call(call) = syntax.expressions.expression(*reflection) else {
        return None;
    };
    let reflection_machine = resolved.expression_symbol(dense_index, *reflection)?;
    let &[operand] = syntax.expressions.expression_handles(call.arguments) else {
        return None;
    };
    let member = resolved.expression_symbol(dense_index, operand)?;
    let (owner, _) = resolved.trait_method(member)?;
    let receiver = resolved
        .inherited_expression_receivers
        .iter()
        .find_map(|&(handle, receiver)| (handle == operand).then_some(receiver))
        .unwrap_or(owner);
    Some(prepared_source::side_table::PreparedPrivateSelection {
        placement_machine: placement_machine.raw(),
        reflection_machine: reflection_machine.raw(),
        receiver: receiver.raw(),
        member: member.raw(),
    })
}

fn collect_private_fields_in_machine(
    context: &LayoutSettlementContext<'_>,
    machine: &syntax_trees::item::Machine,
    out: &mut Vec<prepared_source::side_table::PreparedPrivateFieldStorage>,
) {
    use syntax_trees::statement::{StatementNode, TransitionTargetNode};
    let LayoutSettlementContext {
        syntax,
        dense_index,
        resolved,
        ..
    } = *context;
    let states = syntax.items.state_handles(machine.states);
    for &state_handle in states {
        let state = syntax.items.state(state_handle);
        let statements = syntax.items.statements(state.statements);
        let mut linear = states.len() == 1;
        for &statement in statements {
            let expr = match syntax.statements.statement(statement) {
                StatementNode::LocalData(handle) => {
                    syntax.statements.local_data(*handle).initial_value
                }
                StatementNode::Assignment(assign) => assign.value,
                StatementNode::Expression(expr) => *expr,
                StatementNode::Transition(handle) => {
                    let transition = syntax.statements.transition(*handle);
                    linear &= statements.last() == Some(&statement);
                    let TransitionTargetNode::Value(expr) =
                        syntax.statements.transition_target(transition.target)
                    else {
                        linear = false;
                        continue;
                    };
                    *expr
                }
                StatementNode::Dispatch(_)
                | StatementNode::Assembly(_)
                | StatementNode::AuthoredAssembly(_)
                | StatementNode::RootBinding(_)
                | StatementNode::AssemblyFact(_)
                | StatementNode::Call(_)
                | StatementNode::ProofOutputBindingStatement(_) => {
                    linear = false;
                    continue;
                }
            };
            let start = out.len();
            collect_private_fields_in_expression(syntax, dense_index, resolved, expr, out);
            if linear && let [field] = &mut out[start..] {
                field.selection = direct_selection(context, expr, field.slot_symbol_id);
            }
        }
    }
}

/// Discovers and evaluates all closed `LayoutStorage<Value, Policy>` fixed-layout
/// policies in `typed.type_pool` in topological dependency order (nested
/// `LayoutStorage` fields first) and records validated [`PreparedFixedLayoutEntry`]
/// rows onto `prepared.fixed_layouts`.
pub fn settle_layout_storage_plans_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
    targets: &[LayoutTargetFacts],
) -> Result<(), Vec<Diagnostic>> {
    settle_demanded_layout_storage_plans_from_side_tables(
        syntax,
        dense_index,
        resolved,
        typed,
        prepared,
        targets,
        None,
    )
}

/// One concrete or const-overridden `LayoutStorage<Value, Policy>` demand.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DemandedLayoutStorage {
    pub layout_type_id: TypeId,
    pub policy_const_overrides: Vec<(usize, u64)>,
}

/// Returns the authored data name of a `LayoutStorage<Value, Policy>` type.
pub fn layout_storage_data_name(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    layout_type_id: TypeId,
) -> Option<String> {
    let row = typed.type_pool.row(layout_type_id)?;
    let &[value_raw, _] = typed
        .type_pool
        .arguments_slice(row.data_second, row.data_third)
    else {
        return None;
    };
    let value_row = typed.type_pool.row(TypeId::new(value_raw)?)?;
    let value_symbol_id = match value_row.kind {
        TypeKind::Data | TypeKind::GenericInstance => value_row.data_first,
        TypeKind::Unit
        | TypeKind::Bool
        | TypeKind::Never
        | TypeKind::Str
        | TypeKind::Int
        | TypeKind::Float
        | TypeKind::UntypedInt
        | TypeKind::UntypedFloat
        | TypeKind::GenericParam
        | TypeKind::Reference
        | TypeKind::Slice
        | TypeKind::Array
        | TypeKind::Tuple
        | TypeKind::Machine
        | TypeKind::MathematicalSort
        | TypeKind::MathematicalInteger
        | TypeKind::PolicyInteger
        | TypeKind::ConstInteger
        | TypeKind::ClassifiedScalar => return None,
    };
    syntax.roots.items.iter().copied().find_map(|item_handle| {
        let Item::Data(data) = syntax.items.item(item_handle) else {
            return None;
        };
        (resolved
            .item_symbol(dense_index, item_handle)
            .map(|sym| sym.raw())
            == Some(value_symbol_id))
        .then(|| data.name.as_str(syntax).to_owned())
    })
}

fn types_equal_with_policy_subst(
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    expected_type: TypeId,
    declared_type: TypeId,
    conformance_type_parameters: &[syntax_trees::item::TypeParameter],
    raw_policy_arguments: &[u32],
    depth: usize,
) -> bool {
    if depth > 16 {
        return true;
    }
    let Some(declared_row) = typed.type_pool.row(declared_type) else {
        return true;
    };
    let substituted_type = if declared_row.kind == TypeKind::GenericParam {
        let matched = conformance_type_parameters
            .iter()
            .enumerate()
            .find_map(|(param_index, param)| {
                let param_sym = resolved.parameter_symbol(param.name.source_span())?;
                (param_sym.raw() == declared_row.data_first)
                    .then(|| {
                        raw_policy_arguments
                            .get(param_index)
                            .copied()
                            .and_then(TypeId::new)
                    })
                    .flatten()
            })
            .or_else(|| {
                raw_policy_arguments
                    .get(declared_row.data_second as usize)
                    .copied()
                    .and_then(TypeId::new)
            });
        let Some(actual) = matched else {
            return true;
        };
        actual
    } else {
        declared_type
    };
    if substituted_type == expected_type {
        return true;
    }
    let (Some(exp_row), Some(sub_row)) = (
        typed.type_pool.row(expected_type),
        typed.type_pool.row(substituted_type),
    ) else {
        return true;
    };
    if exp_row.kind == TypeKind::GenericParam || sub_row.kind == TypeKind::GenericParam {
        return true;
    }
    match (exp_row.kind, sub_row.kind) {
        (TypeKind::Data, TypeKind::Data) => exp_row.data_first == sub_row.data_first,
        (TypeKind::GenericInstance, TypeKind::GenericInstance) => {
            if exp_row.data_first != sub_row.data_first {
                return false;
            }
            let exp_arguments = typed
                .type_pool
                .arguments_slice(exp_row.data_second, exp_row.data_third);
            let sub_arguments = typed
                .type_pool
                .arguments_slice(sub_row.data_second, sub_row.data_third);
            if exp_arguments.len() != sub_arguments.len() {
                return false;
            }
            exp_arguments
                .iter()
                .zip(sub_arguments)
                .all(|(&e_raw, &s_raw)| {
                    let (Some(e_id), Some(s_id)) = (TypeId::new(e_raw), TypeId::new(s_raw)) else {
                        return e_raw == s_raw;
                    };
                    types_equal_with_policy_subst(
                        resolved,
                        typed,
                        e_id,
                        s_id,
                        conformance_type_parameters,
                        raw_policy_arguments,
                        depth + 1,
                    )
                })
        }
        _ => {
            exp_row.kind == sub_row.kind
                && exp_row.data_first == sub_row.data_first
                && exp_row.data_second == sub_row.data_second
                && exp_row.data_third == sub_row.data_third
        }
    }
}

/// Validates that every `LayoutStorage<Value, Policy>` application in `typed`
/// pairs `Value` with a `Policy` conformance whose `Layout<Target>` application
/// matches `Value`, even when no target currently demands the layout's geometry.
pub fn validate_layout_storage_applications_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
) -> Result<(), Vec<Diagnostic>> {
    if resolved.layout_storage_symbols.is_empty() {
        return Ok(());
    }
    for row_index in 0..typed.type_pool.rows.len() {
        let row = typed.type_pool.rows[row_index];
        if row.kind != TypeKind::GenericInstance
            || !resolved
                .layout_storage_symbols
                .iter()
                .any(|sym| sym.raw() == row.data_first)
        {
            continue;
        }
        let &[value_raw, policy_raw] = typed
            .type_pool
            .arguments_slice(row.data_second, row.data_third)
        else {
            continue;
        };
        let (Some(value_ty), Some(policy_ty)) = (TypeId::new(value_raw), TypeId::new(policy_raw))
        else {
            continue;
        };
        let (Some(value_row), Some(policy_row)) = (
            typed.type_pool.row(value_ty),
            typed.type_pool.row(policy_ty),
        ) else {
            continue;
        };
        if value_row.kind == TypeKind::GenericParam || policy_row.kind == TypeKind::GenericParam {
            continue;
        }
        let (policy_symbol_id, raw_policy_args): (u32, Vec<u32>) = match policy_row.kind {
            TypeKind::Data => (policy_row.data_first, Vec::new()),
            TypeKind::GenericInstance => (
                policy_row.data_first,
                typed
                    .type_pool
                    .arguments_slice(policy_row.data_second, policy_row.data_third)
                    .to_vec(),
            ),
            TypeKind::Unit
            | TypeKind::Bool
            | TypeKind::Never
            | TypeKind::Str
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::GenericParam
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Array
            | TypeKind::Tuple
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => continue,
        };
        let Some(conformance) = syntax.roots.items.iter().copied().find_map(|item_handle| {
            let Item::Conformance(conformance) = syntax.items.item(item_handle) else {
                return None;
            };
            (resolved
                .item_symbol(dense_index, item_handle)
                .map(|sym| sym.raw())
                == Some(policy_symbol_id))
            .then_some(conformance)
        }) else {
            continue;
        };
        let trait_arguments = syntax
            .type_references
            .type_reference_handles(conformance.trait_arguments);
        let &[target_ref] = trait_arguments else {
            continue;
        };
        let Some(target_slot) = dense_index.type_reference_slot(target_ref) else {
            continue;
        };
        let Some(declared_target_ty) = typed.type_reference_type(target_slot) else {
            continue;
        };
        let type_parameters = syntax.items.type_parameters(conformance.type_parameters);
        if !types_equal_with_policy_subst(
            resolved,
            typed,
            value_ty,
            declared_target_ty,
            type_parameters,
            &raw_policy_args,
            0,
        ) {
            let policy_name = conformance
                .alias
                .as_ref()
                .map(|id| id.as_str(syntax))
                .unwrap_or("policy");
            return Err(vec![
                Diagnostic::error(format!(
                    "policy `{policy_name}` does not supply the declared `Layout` application of `LayoutStorage`"
                ))
                .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
            ]);
        }
    }
    Ok(())
}

/// Evaluates closed `LayoutStorage<Value, Policy>` fixed-layout policies in
/// topological dependency order, restricted to `demanded_types` when provided
/// (consumer builds) or all closed `LayoutStorage` types when `None` (library
/// validation / package review). Reuses compiled policy `plan` invocations
/// across structs so each distinct policy specialization is lowered and
/// proof-checked at most once.
pub fn settle_demanded_layout_storage_plans_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
    targets: &[LayoutTargetFacts],
    demanded_types: Option<&[TypeId]>,
) -> Result<(), Vec<Diagnostic>> {
    if resolved.layout_storage_symbols.is_empty() || targets.is_empty() {
        return Ok(());
    }
    let mut candidates = Vec::new();
    if let Some(demanded) = demanded_types {
        for &type_id in demanded {
            let Some(row) = typed.type_pool.row(type_id) else {
                continue;
            };
            if row.kind != TypeKind::GenericInstance
                || !resolved
                    .layout_storage_symbols
                    .iter()
                    .any(|sym| sym.raw() == row.data_first)
                || type_has_unresolved_generic_param(typed, type_id, 0)
            {
                continue;
            }
            let item = DemandedLayoutStorage {
                layout_type_id: type_id,
                policy_const_overrides: Vec::new(),
            };
            if !candidates.contains(&item) {
                candidates.push(item);
            }
        }
    } else {
        for row_index in 0..typed.type_pool.rows.len() {
            let row = typed.type_pool.rows[row_index];
            if row.kind != TypeKind::GenericInstance
                || !resolved
                    .layout_storage_symbols
                    .iter()
                    .any(|sym| sym.raw() == row.data_first)
            {
                continue;
            }
            let Some(type_id) = TypeId::new((row_index + 1) as u32) else {
                continue;
            };
            if type_has_unresolved_generic_param(typed, type_id, 0) {
                continue;
            }
            candidates.push(DemandedLayoutStorage {
                layout_type_id: type_id,
                policy_const_overrides: Vec::new(),
            });
        }
    }
    if candidates.is_empty() {
        return Ok(());
    }
    let inputs = crate::compile_time_invocations::TypedSideTableInputs {
        syntax,
        dense_index,
        resolved,
        typed,
    };
    let mut compiled_plans = CompiledLayoutPlans::default();
    for target in targets {
        settle_demanded_layout_storage_plans_for_target(
            inputs,
            prepared,
            target,
            &candidates,
            &mut compiled_plans,
        )?;
    }
    Ok(())
}

/// Reusable compiled `FixedLayout::plan` invocations retained across target
/// scopes within one compilation invocation so identical layout policy machines
/// are lowered and checked once per process run instead of once per target.
#[derive(Default)]
pub struct CompiledLayoutPlans {
    index: std::sync::OnceLock<(Box<[(u32, ItemHandle)]>, Box<[u32]>)>,
    plans: PlanInvocations,
}

#[derive(Default)]
struct PlanInvocations {
    by_symbol: std::sync::OnceLock<Box<[(u32, prepared_source::side_table::SpecId)]>>,
    compiled_plans: Box<[(PlanKey, CompiledSideTableInvocation)]>,
}

/// Evaluates demanded `LayoutStorage<Value, Policy>` plans (including const-generic
/// overrides from specialized provider calls) for one specific target profile,
/// reusing already-compiled policy invocations in `compiled_plans` across scopes.
pub fn settle_demanded_layout_storage_plans_for_target(
    inputs: crate::compile_time_invocations::TypedSideTableInputs<'_>,
    prepared: &mut PreparedSideTable,
    target: &LayoutTargetFacts,
    candidates: &[DemandedLayoutStorage],
    compiled_plans: &mut CompiledLayoutPlans,
) -> Result<(), Vec<Diagnostic>> {
    let crate::compile_time_invocations::TypedSideTableInputs {
        syntax,
        dense_index,
        resolved,
        typed,
    } = inputs;
    if resolved.layout_storage_symbols.is_empty() || candidates.is_empty() {
        return Ok(());
    }
    let (root_items_by_symbol, layout_storage_symbols_sorted) =
        compiled_plans.index.get_or_init(|| {
            let mut root_items_by_symbol: Vec<(u32, syntax_trees::item::ItemHandle)> =
                Vec::with_capacity(syntax.roots.items.len());
            for &item_handle in &syntax.roots.items {
                if let Some(symbol) = resolved.item_symbol(dense_index, item_handle) {
                    root_items_by_symbol.push((symbol.raw(), item_handle));
                }
            }
            root_items_by_symbol.sort_unstable_by_key(|&(symbol, _)| symbol);
            let mut layout_storage_symbols_sorted: Vec<u32> = resolved
                .layout_storage_symbols
                .iter()
                .map(|symbol| symbol.raw())
                .collect();
            layout_storage_symbols_sorted.sort_unstable();
            layout_storage_symbols_sorted.dedup();
            (
                root_items_by_symbol.into_boxed_slice(),
                layout_storage_symbols_sorted.into_boxed_slice(),
            )
        });
    let plans = &mut compiled_plans.plans;
    let mut visiting = Vec::new();
    let settlement_context = LayoutSettlementContext {
        syntax,
        dense_index,
        resolved,
        typed,
        target,
        root_items_by_symbol,
        layout_storage_symbols_sorted,
    };
    let mut jobs = Vec::with_capacity(candidates.len());
    let mut keys = Vec::new();
    // Discovery follows the original depth-first order. Even when it fails,
    // earlier invocations still own the first diagnostic and committed prefix.
    let discovery = candidates.iter().try_for_each(|demand| {
        collect_layout_jobs(
            &settlement_context,
            prepared,
            demand.layout_type_id,
            &demand.policy_const_overrides,
            &mut visiting,
            plans,
            &mut keys,
            &mut jobs,
        )
    });
    plans.settle(&settlement_context, prepared, keys, jobs)?;
    discovery
}

#[derive(Debug, PartialEq, Eq)]
struct PlanKey {
    symbol: u32,
    arguments: Box<[(Option<u64>, u32)]>,
}

impl PlanKey {
    fn new(symbol: u32, arguments: &[(Option<u64>, u32)], independent: bool) -> Self {
        Self {
            symbol,
            arguments: arguments
                .iter()
                .filter_map(|&(constant, raw)| {
                    if constant.is_some() {
                        Some((constant, 0))
                    } else if independent {
                        None
                    } else {
                        Some((None, raw))
                    }
                })
                .collect(),
        }
    }
}

// A closed forwarding body cannot pass a conformance parameter into its
// transitive callees. Require concrete signature types and ordinary calls
// to top-level, non-generic machines outside the conformance's lexical scope.
// Any other form keeps the complete specialization key.
fn plan_ignores_types(
    context: &LayoutSettlementContext<'_>,
    item: ItemHandle,
    ordinal: usize,
) -> bool {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::item::ConformanceMember;
    let syntax = context.syntax;
    let Item::Conformance(policy) = syntax.items.item(item) else {
        return false;
    };
    let Some(ConformanceMember::Machine(machine)) = syntax
        .items
        .conformance_members(policy.members)
        .get(ordinal)
    else {
        return false;
    };
    if syntax
        .items
        .type_parameters(policy.type_parameters)
        .iter()
        .any(|parameter| {
            !matches!(
                parameter.kind,
                syntax_trees::item::TypeParameterKind::Type
                    | syntax_trees::item::TypeParameterKind::Const { .. }
            )
        })
    {
        return false;
    }
    if !machine.type_parameters.is_empty()
        || !machine.nested_machines.is_empty()
        || !machine.contracts.is_empty()
        || !machine.satisfies.is_empty()
        || !machine.service_reaches.is_empty()
        || !machine.invokes.is_empty()
        || !machine.ranking_subjects.is_empty()
        || !machine.ranking_view.is_empty()
        || machine.ranking_range.is_valid()
    {
        return false;
    }
    let concrete = |reference| {
        context
            .dense_index
            .type_reference_slot(reference)
            .and_then(|slot| context.typed.type_reference_type(slot))
            .is_some_and(|ty| {
                context.typed.type_pool.row(ty).is_some()
                    && !type_has_unresolved_generic_param(context.typed, ty, 0)
            })
    };
    let [state] = syntax.items.state_handles(machine.states) else {
        return false;
    };
    let state = syntax.items.state(*state);
    if !state.contracts.is_empty()
        || !concrete(state.return_type)
        || !syntax
            .items
            .state_parameters(state.parameters)
            .iter()
            .all(|&parameter| concrete(syntax.items.state_parameter(parameter).type_reference))
        || !syntax
            .items
            .statements(state.statements)
            .iter()
            .all(|&statement| {
                use syntax_trees::statement::{StatementNode, TransitionGuardNode};
                let node = syntax.statements.statement(statement);
                if let StatementNode::Transition(handle) = node {
                    // The parser stores the final expression as a transition.
                    // Its target is visited by visit_machine_expressions below.
                    let transition = syntax.statements.transition(*handle);
                    return transition.patterns.is_empty()
                        && matches!(transition.guard, TransitionGuardNode::Always)
                        && !transition.continuation.is_valid()
                        && transition.proof_selectors.is_empty()
                        && transition.target.is_valid()
                        && syntax
                            .statements
                            .transition_target(transition.target)
                            .expression()
                            .is_some();
                }
                matches!(node, StatementNode::Expression(_) | StatementNode::Call(_))
            })
    {
        return false;
    }
    let mut independent = true;
    syntax_trees::visit::visit_machine_expressions(
        syntax,
        machine,
        None,
        &|_| None,
        &mut |handle| {
            if matches!(
                syntax.expressions.expression(handle),
                ExpressionNode::Boolean(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Name {
                        application: None,
                        ..
                    }
            ) {
                return;
            }
            if !matches!(
                syntax.expressions.expression(handle),
                ExpressionNode::Call(_)
            ) {
                independent = false;
                return;
            }
            let call = syntax.expressions.call(handle);
            let target = context
                .dense_index
                .expression_slot(handle)
                .and_then(|slot| context.typed.call_target_for_expression(slot));
            independent &= !call.is_runtime_invoke
                && call.machine_arguments.is_empty()
                && call.lifetime_arguments.is_empty()
                && call.evidence_arguments.is_empty()
                && target.is_some_and(|symbol| {
                    let Ok(slot) = context.root_items_by_symbol
                        .binary_search_by_key(&symbol, |&(raw, _)| raw) else {
                        return false;
                    };
                    matches!(syntax.items.item(context.root_items_by_symbol[slot].1),
                        Item::Machine(callee) if callee.type_parameters.is_empty() && !callee.boundary)
                });
        },
    );
    independent
}

struct LayoutSettlementContext<'a> {
    syntax: &'a SyntaxTrees,
    dense_index: &'a DenseSyntaxIndex,
    resolved: &'a ResolvedSideTable,
    typed: &'a TypedSideTable,
    target: &'a LayoutTargetFacts,
    root_items_by_symbol: &'a [(u32, syntax_trees::item::ItemHandle)],
    layout_storage_symbols_sorted: &'a [u32],
}

struct LayoutJob<'typed> {
    layout_type_id: TypeId,
    data_item: ItemHandle,
    value_symbol_id: u32,
    policy_symbol_id: u32,
    value_type_args: &'typed [u32],
    policy_const_arguments: Box<[u64]>,
    policy_name: Box<str>,
    conformance_item: ItemHandle,
    plan_member_index: usize,
    plan: usize,
}

impl PlanInvocations {
    fn register(
        &self,
        context: &LayoutSettlementContext<'_>,
        prepared: &mut PreparedSideTable,
        conformance_item: ItemHandle,
        plan_member_index: usize,
        plan_symbol_id: u32,
        expected_policy_arguments: &[(Option<u64>, u32)],
        keys: &mut Vec<(PlanKey, SpecId)>,
    ) -> Result<usize, Vec<Diagnostic>> {
        let LayoutSettlementContext {
            syntax,
            dense_index,
            ..
        } = *context;
        let independent = syntax
            .items
            .type_parameters(match syntax.items.item(conformance_item) {
                Item::Conformance(policy) => policy.type_parameters,
                _ => {
                    return Err(vec![Diagnostic::error(
                        "layout plan owner is not a conformance",
                    )]);
                }
            })
            .iter()
            .map(|parameter| parameter.kind.is_const_or_value())
            .eq(expected_policy_arguments
                .iter()
                .map(|(constant, _)| constant.is_some()))
            && plan_ignores_types(context, conformance_item, plan_member_index);
        let key = PlanKey::new(plan_symbol_id, expected_policy_arguments, independent);
        if let Some(slot) = self
            .compiled_plans
            .iter()
            .map(|row| &row.0)
            .chain(keys.iter().map(|row| &row.0))
            .position(|existing| existing == &key)
        {
            return Ok(slot);
        }
        let plan_spec_id = if expected_policy_arguments.is_empty() {
            prepared
                .find_monomorphic_specialization(plan_symbol_id)
                .or_else(|| {
                    let decl_index = dense_index.item_slot(conformance_item).unwrap_or(0);
                    prepared.register_specialization(plan_symbol_id, decl_index, false, &[], 0, 0)
                })
        } else {
            // Match const u64 arguments by value because `push_const_value` does
            // not deduplicate `PreparedConstValue::Uint`.
            let specs = self.by_symbol.get_or_init(|| {
                let mut rows: Vec<_> = prepared
                    .specs
                    .iter()
                    .enumerate()
                    .map(|(slot, spec)| (spec.declaration_symbol_id, SpecId::from_zero_based(slot)))
                    .collect();
                rows.sort_by_key(|&(symbol, _)| symbol);
                rows.into_boxed_slice()
            });
            let first = specs.partition_point(|&(symbol, _)| symbol < plan_symbol_id);
            specs[first..]
                .iter()
                .take_while(|&&(symbol, _)| symbol == plan_symbol_id)
                .find_map(|&(_, spec_id)| {
                    let spec_arguments = prepared.specialization_type_args(spec_id);
                    if spec_arguments.len() != expected_policy_arguments.len() {
                        return None;
                    }
                    let matches = spec_arguments.iter().zip(expected_policy_arguments).all(
                        |(&spec_arg, &(expected_const, raw_arg))| match expected_const {
                            Some(expected_u64) => {
                                decode_spec_const_value(spec_arg)
                                    .and_then(|cid| prepared.const_value(cid))
                                    == Some(PreparedConstValue::Uint(expected_u64))
                            }
                            None => spec_arg == raw_arg,
                        },
                    );
                    matches.then_some(spec_id)
                })
                .or_else(|| {
                    let mut encoded_arguments = Vec::with_capacity(expected_policy_arguments.len());
                    for &(expected_const, raw_arg) in expected_policy_arguments {
                        if let Some(const_u64) = expected_const {
                            let cid =
                                prepared.push_const_value(PreparedConstValue::Uint(const_u64));
                            encoded_arguments
                                .push(prepared_source::side_table::encode_spec_const_value(cid));
                        } else {
                            encoded_arguments.push(raw_arg);
                        }
                    }
                    let decl_index = dense_index.item_slot(conformance_item).unwrap_or(0);
                    prepared.register_specialization(
                        plan_symbol_id,
                        decl_index,
                        false,
                        &encoded_arguments,
                        0,
                        0,
                    )
                })
        };
        let Some(plan_spec_id) = plan_spec_id else {
            return Err(vec![
                Diagnostic::error("layout plan specialization could not be registered")
                    .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
            ]);
        };

        let slot = self.compiled_plans.len() + keys.len();
        keys.push((key, plan_spec_id));
        Ok(slot)
    }

    fn settle(
        &mut self,
        context: &LayoutSettlementContext<'_>,
        prepared: &mut PreparedSideTable,
        keys: Vec<(PlanKey, SpecId)>,
        mut jobs: Vec<LayoutJob<'_>>,
    ) -> Result<(), Vec<Diagnostic>> {
        if jobs.is_empty() {
            return Ok(());
        }
        let input = SideTableContext {
            syntax: context.syntax,
            dense_index: context.dense_index,
            resolved: context.resolved,
            typed: context.typed,
            prepared,
        };
        let compile = |(key, spec)| {
            compile_side_table_invocation(&input, spec).map(|compiled| (key, compiled))
        };
        let compiled: Vec<_> = if keys.len() > 1 && worker_budget::current_workers() > 1 {
            keys.into_par_iter().map(compile).collect()
        } else {
            keys.into_iter().map(compile).collect()
        };

        // A later lowering refusal cannot preempt an earlier schema or execution error.
        let mut retained = std::mem::take(&mut self.compiled_plans).into_vec();
        let mut compilation = Ok(());
        for result in compiled {
            match result {
                Ok(row) => retained.push(row),
                Err(errors) => {
                    jobs.truncate(
                        jobs.iter()
                            .position(|job| job.plan == retained.len())
                            .expect("each key has a demand"),
                    );
                    compilation = Err(errors);
                    break;
                }
            }
        }
        self.compiled_plans = retained.into_boxed_slice();
        let evaluate = |job: LayoutJob<'_>| {
            let plan = &self.compiled_plans[job.plan].1;
            evaluate_layout(context, prepared, job, plan)
        };
        let results: Vec<_> = if jobs.len() > 1 && worker_budget::current_workers() > 1 {
            jobs.into_par_iter().map(evaluate).collect()
        } else {
            jobs.into_iter().map(evaluate).collect()
        };
        for result in results {
            prepared.fixed_layouts.push(result?);
        }
        compilation
    }
}

// Scalar arrays are common in ABI records and can be reflected independently.
// Stop at nominal types, tuples and type parameters, whose fields or actual
// arguments may themselves use layout storage.
fn geometry_reads_layouts(typed: &TypedSideTable, mut field: TypeId) -> bool {
    for _ in 0..typed.type_pool.rows.len() {
        let Some(row) = typed.type_pool.row(field) else {
            return true;
        };
        match row.kind {
            TypeKind::Data
            | TypeKind::GenericInstance
            | TypeKind::GenericParam
            | TypeKind::Tuple => return true,
            TypeKind::Array
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => {
                let Some(inner) = TypeId::new(row.data_first) else {
                    return true;
                };
                field = inner;
            }
            TypeKind::Unit
            | TypeKind::Never
            | TypeKind::Bool
            | TypeKind::Int
            | TypeKind::Float
            | TypeKind::UntypedInt
            | TypeKind::UntypedFloat
            | TypeKind::Reference
            | TypeKind::Slice
            | TypeKind::Str
            | TypeKind::Machine
            | TypeKind::MathematicalSort
            | TypeKind::MathematicalInteger => return false,
        }
    }
    true
}

fn collect_layout_jobs<'typed>(
    context: &LayoutSettlementContext<'typed>,
    prepared: &mut PreparedSideTable,
    layout_type_id: TypeId,
    policy_const_overrides: &[(usize, u64)],
    visiting: &mut Vec<u32>,
    compiled_plans: &mut PlanInvocations,
    keys: &mut Vec<(PlanKey, SpecId)>,
    jobs: &mut Vec<LayoutJob<'typed>>,
) -> Result<(), Vec<Diagnostic>> {
    let LayoutSettlementContext {
        syntax,
        dense_index,
        resolved,
        typed,
        target,
        root_items_by_symbol,
        layout_storage_symbols_sorted,
    } = *context;
    if policy_const_overrides.is_empty()
        && (jobs.iter().any(|job| job.layout_type_id == layout_type_id)
            || prepared.fixed_layouts.iter().any(|entry| {
                entry.layout_storage_type == layout_type_id.raw()
                    && entry.target_name.as_ref() == target.profile.as_ref()
            }))
    {
        return Ok(());
    }
    if visiting.contains(&layout_type_id.raw()) {
        return Err(vec![
            Diagnostic::error("recursive LayoutStorage dependency cycle")
                .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
        ]);
    }
    let Some(row) = typed.type_pool.row(layout_type_id) else {
        return Ok(());
    };
    let &[value_raw, policy_raw] = typed
        .type_pool
        .arguments_slice(row.data_second, row.data_third)
    else {
        return Ok(());
    };
    let (Some(value_ty), Some(policy_ty)) = (TypeId::new(value_raw), TypeId::new(policy_raw))
    else {
        return Ok(());
    };
    let (Some(value_row), Some(policy_row)) = (
        typed.type_pool.row(value_ty),
        typed.type_pool.row(policy_ty),
    ) else {
        return Ok(());
    };
    let extract_nominal =
        |type_row: typed_trees::side_table::TypeRow| -> Option<(u32, &'typed [u32])> {
            match type_row.kind {
                TypeKind::Data => Some((type_row.data_first, &[])),
                TypeKind::GenericInstance => Some((
                    type_row.data_first,
                    typed
                        .type_pool
                        .arguments_slice(type_row.data_second, type_row.data_third),
                )),
                TypeKind::Unit
                | TypeKind::Bool
                | TypeKind::Never
                | TypeKind::Str
                | TypeKind::Int
                | TypeKind::Float
                | TypeKind::UntypedInt
                | TypeKind::UntypedFloat
                | TypeKind::GenericParam
                | TypeKind::Reference
                | TypeKind::Slice
                | TypeKind::Array
                | TypeKind::Tuple
                | TypeKind::Machine
                | TypeKind::MathematicalSort
                | TypeKind::MathematicalInteger
                | TypeKind::PolicyInteger
                | TypeKind::ConstInteger
                | TypeKind::ClassifiedScalar => None,
            }
        };
    let Some((value_symbol_id, value_type_args)) = extract_nominal(value_row) else {
        return Ok(());
    };
    let Some((policy_symbol_id, raw_policy_args)) = extract_nominal(policy_row) else {
        return Ok(());
    };
    let data_start = root_items_by_symbol.partition_point(|&(sym, _)| sym < value_symbol_id);
    let Some(data_item) = root_items_by_symbol[data_start..]
        .iter()
        .take_while(|&&(sym, _)| sym == value_symbol_id)
        .map(|&(_, handle)| handle)
        .find(|&item_handle| matches!(syntax.items.item(item_handle), Item::Data(_)))
    else {
        return Ok(());
    };

    // Recursively settle any nested LayoutStorage fields of `Value` first.
    visiting.push(layout_type_id.raw());
    let mut reads_layouts = false;
    if let Item::Data(data) = syntax.items.item(data_item) {
        for member in syntax.items.data_members(data.members) {
            reads_layouts |= matches!(member, DataMember::Variant(_));
            if let DataMember::Field(field) = member
                && !field.relevance.is_erased()
                && let Some(slot) = dense_index.type_reference_slot(field.type_reference)
                && let Some(field_ty) = typed.type_reference_type(slot)
                && let Some(field_row) = typed.type_pool.row(field_ty)
            {
                reads_layouts |= geometry_reads_layouts(typed, field_ty);
                if field_row.kind == TypeKind::GenericInstance
                    && layout_storage_symbols_sorted
                        .binary_search(&field_row.data_first)
                        .is_ok()
                    && !type_has_unresolved_generic_param(typed, field_ty, 0)
                {
                    collect_layout_jobs(
                        context,
                        prepared,
                        field_ty,
                        &[],
                        visiting,
                        compiled_plans,
                        keys,
                        jobs,
                    )?;
                }
            }
        }
    }

    // Find the conformance item and its `plan` machine symbol.
    let conf_start = root_items_by_symbol.partition_point(|&(sym, _)| sym < policy_symbol_id);
    let Some((conformance_item, plan_member_index, policy_name)) = root_items_by_symbol
        [conf_start..]
        .iter()
        .take_while(|&&(sym, _)| sym == policy_symbol_id)
        .find_map(|&(_, item_handle)| {
            let Item::Conformance(conformance) = syntax.items.item(item_handle) else {
                return None;
            };
            let plan_index = syntax
                .items
                .conformance_members(conformance.members)
                .iter()
                .position(|member| {
                    matches!(
                        member,
                        syntax_trees::item::ConformanceMember::Machine(machine)
                            if machine.name.as_str(syntax) == "plan"
                    )
                })?;
            let alias_name = conformance
                .alias
                .as_ref()
                .map(|id| id.as_str(syntax).to_owned())
                .unwrap_or_else(|| format!("policy@{policy_symbol_id}"));
            Some((item_handle, plan_index, alias_name))
        })
    else {
        visiting.pop();
        return Ok(());
    };

    let Some(plan_symbol_id) = resolved
        .conformance_member_symbol(policy_symbol_id, plan_member_index)
        .map(|sym| sym.raw())
    else {
        visiting.pop();
        return Ok(());
    };

    let mut policy_const_arguments = Vec::new();
    let mut expected_policy_arguments: Vec<(Option<u64>, u32)> =
        Vec::with_capacity(raw_policy_args.len());
    for (arg_index, &raw_arg) in raw_policy_args.iter().enumerate() {
        if let Some(&(_, override_u64)) = policy_const_overrides
            .iter()
            .find(|&&(idx, _)| idx == arg_index)
        {
            policy_const_arguments.push(override_u64);
            expected_policy_arguments.push((Some(override_u64), raw_arg));
        } else if let Some(arg_ty) = TypeId::new(raw_arg)
            && let Some(const_u64) = typed.type_pool.const_u64_value(arg_ty)
        {
            policy_const_arguments.push(const_u64);
            expected_policy_arguments.push((Some(const_u64), raw_arg));
        } else {
            if let Some(arg_ty) = TypeId::new(raw_arg)
                && type_has_unresolved_generic_param(typed, arg_ty, 0)
            {
                visiting.pop();
                return Ok(());
            }
            expected_policy_arguments.push((None, raw_arg));
        }
    }
    if jobs.iter().any(|job| {
        job.value_symbol_id == value_symbol_id
            && job.policy_symbol_id == policy_symbol_id
            && job.policy_const_arguments.as_ref() == policy_const_arguments
    }) || prepared.fixed_layouts.iter().any(|entry| {
        entry.value_symbol_id == value_symbol_id
            && entry.policy_symbol_id == policy_symbol_id
            && entry.policy_const_args == policy_const_arguments
            && entry.target_name.as_ref() == target.profile.as_ref()
    }) {
        visiting.pop();
        return Ok(());
    }

    // Both lowering and schema reflection can read previously settled layout
    // geometry. Publish the preceding batch before compiling a dependent plan.
    if reads_layouts && !jobs.is_empty() {
        compiled_plans.settle(
            context,
            prepared,
            std::mem::take(keys),
            std::mem::take(jobs),
        )?;
    }
    let plan = compiled_plans.register(
        context,
        prepared,
        conformance_item,
        plan_member_index,
        plan_symbol_id,
        &expected_policy_arguments,
        keys,
    )?;
    jobs.push(LayoutJob {
        layout_type_id,
        data_item,
        value_symbol_id,
        policy_symbol_id,
        value_type_args,
        policy_const_arguments: policy_const_arguments.into_boxed_slice(),
        policy_name: policy_name.into_boxed_str(),
        conformance_item,
        plan_member_index,
        plan,
    });
    visiting.pop();
    Ok(())
}

fn evaluate_layout(
    context: &LayoutSettlementContext<'_>,
    prepared: &PreparedSideTable,
    job: LayoutJob<'_>,
    plan: &CompiledSideTableInvocation,
) -> Result<PreparedFixedLayoutEntry, Vec<Diagnostic>> {
    let LayoutSettlementContext {
        syntax,
        dense_index,
        resolved,
        typed,
        target,
        ..
    } = *context;
    let LayoutJob {
        layout_type_id,
        data_item,
        value_symbol_id,
        policy_symbol_id,
        value_type_args,
        policy_const_arguments,
        policy_name,
        conformance_item,
        plan_member_index,
        ..
    } = job;
    let settlement = context;
    let context = SideTableContext {
        syntax,
        dense_index,
        resolved,
        typed,
        prepared,
    };
    let (schema, field_names) =
        reflect_data_layout_schema_with_args(&context, data_item, value_type_args, target)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                ]
            })?;
    let schema_argument = build_schema_argument_from_side_tables(&schema).map_err(|reason| {
        vec![
            Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
        ]
    })?;
    let returned = plan.execute(&[], &[schema_argument])?;
    let data_name = match syntax.items.item(data_item) {
        Item::Data(data) => data.name.as_str(syntax),
        _ => "",
    };
    let plan_identity = format!("{policy_name}::plan");
    let mut entry = validate_to_prepared_entry(
        layout_type_id.raw(),
        value_symbol_id,
        policy_symbol_id,
        policy_const_arguments.into_vec(),
        policy_name.into_string(),
        plan_identity,
        &schema,
        &field_names,
        target,
        &returned,
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(format!(
                "layout policy for `{data_name}` on `{}`: {reason}",
                target.profile
            ))
            .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
        ]
    })?;
    if let Item::Conformance(conformance) = syntax.items.item(conformance_item)
        && let Some(syntax_trees::item::ConformanceMember::Machine(plan_machine)) = syntax
            .items
            .conformance_members(conformance.members)
            .get(plan_member_index)
    {
        collect_private_fields_in_machine(settlement, plan_machine, &mut entry.private_fields);
        validate_private_fields(&entry).map_err(|reason| {
            vec![
                Diagnostic::error(format!(
                    "layout policy for `{data_name}` on `{}`: {reason}",
                    target.profile
                ))
                .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
            ]
        })?;
    }
    Ok(entry)
}

#[test]
fn private_gate_fragments_retain_source_and_destination_bits() {
    use source_text::SourceId;
    use syntax_trees::statement::StatementNode;
    let source = r#"machine gate() {
        let lo: FieldPlan = FieldPlan::Bits { container: 0, container_width: 16, destination_lsb: 0, source_lsb: 0, width: 16 };
        let mid: FieldPlan = |layout|::FieldPlan::Bits { width: 16, container: 6, container_width: 16, destination_lsb: 0, source_lsb: 16 };
        let hi: FieldPlan = FieldPlan::Bits { container: 8, container_width: 32, destination_lsb: 0, source_lsb: 32, width: 32 };
        let word: FieldPlan = FieldPlan::At { offset: 24 };
    }"#;
    let tokens = crate::test_support::frontend_fixture::Lexer::new(source)
        .tokenize()
        .unwrap();
    let mut syntax = SyntaxTrees::new(SourceId(1));
    source_parser::parse_with_shared_source(
        &mut syntax,
        SourceId(1),
        source_admission::SlabStr::from(source),
        &tokens,
    )
    .unwrap();
    let Item::Machine(machine) = syntax.items.item(syntax.roots.items[0]) else {
        panic!("expected gate fixture");
    };
    let state = syntax
        .items
        .state(syntax.items.state_handles(machine.states)[0]);
    let actual = syntax
        .items
        .statements(state.statements)
        .iter()
        .filter_map(|&statement| {
            let StatementNode::LocalData(local) = syntax.statements.statement(statement) else {
                return None;
            };
            let value = syntax.statements.local_data(*local).initial_value;
            Some(private_placement(&syntax, value, false).unwrap())
        })
        .collect::<Vec<_>>();
    let bits = |container, width, source_lsb| LayoutPlacementReport::Bits {
        container,
        container_width: width,
        destination_lsb: 0,
        source_lsb,
        width,
    };
    assert_eq!(
        actual,
        [
            bits(0, 16, 0),
            bits(6, 16, 16),
            bits(8, 32, 32),
            LayoutPlacementReport::At { offset: 24 }
        ]
    );
}

#[test]
fn reflects_fixed_width_fields_independently_of_pointer_size() {
    use typed_trees::side_table::{FixedArrayExtent, TypedSideTableCounts};
    use typed_trees_to_prepared_typed_trees::prepare_syntax_side_table;

    let syntax = SyntaxTrees::new(source_text::SourceId(1));
    let dense_index = syntax.dense_index();
    let resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let [bit, byte, flag, block, oversized] =
        [1, 8, 24, 128, (1 << 32) + 8].map(|width| typed.type_pool.intern_boolean(width).unwrap());
    let flags = typed
        .type_pool
        .intern_array(block, FixedArrayExtent::Literal(2))
        .unwrap();
    let packed = typed.type_pool.intern(TypeKind::Int, 0, 24, TypeId::NONE);
    let wide = typed.type_pool.intern(TypeKind::Int, 1, 65, TypeId::NONE);
    let triple = typed.type_pool.intern(TypeKind::Int, 0, 192, TypeId::NONE);
    let array = typed
        .type_pool
        .intern_array(triple, FixedArrayExtent::Literal(2))
        .unwrap();
    let nested = typed
        .type_pool
        .intern_array(array, FixedArrayExtent::Literal(3))
        .unwrap();
    let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);
    let context = SideTableContext {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
    };
    let target = LayoutTargetFacts {
        pointer_size: 4,
        pointer_alignment: 4,
        ..Default::default()
    };
    assert_eq!(representation_bits(&context, TypeId::BOOL, &target), None);
    assert!(side_table_type_geometry(&context, TypeId::BOOL, &target).is_err());
    for (id, width) in [
        (bit, 1),
        (byte, 8),
        (flag, 24),
        (block, 128),
        (oversized, (1 << 32) + 8),
    ] {
        assert_eq!(representation_bits(&context, id, &target), Some(width));
    }
    assert!(side_table_type_geometry(&context, oversized, &target).is_err());
    for (id, size, alignment) in [
        (bit, 1, 1),
        (byte, 1, 1),
        (flag, 3, 4),
        (block, 16, 16),
        (flags, 32, 8),
        (TypeId::ADDRESS, 4, 4),
        (packed, 3, 4),
        (TypeId::U64, 8, 8),
        (wide, 9, 16),
        (triple, 24, 16),
        (array, 48, 8),
        (nested, 144, 8),
    ] {
        let (geometry, _) = side_table_type_geometry(&context, id, &target).unwrap();
        assert_eq!(
            (geometry.byte_size, geometry.byte_alignment),
            (size, alignment)
        );
    }
}

#[test]
fn layout_policy_type_references_keep_distinct_compiled_plans() {
    for (local, expected) in [("", 1), ("mutable payload: T;", 2)] {
        let source = format!(
            "trait Layout<T> {{ machine plan(value: u32) -> u32 reaches none; }}
        machine forward(value: u32) -> u32 reaches none {{ value }}
        Policy<T> satisfies Layout<T> {{
            machine plan(value: u32) -> u32 reaches none {{ {local} forward(value) }}
        }}"
        );
        let tokens = crate::test_support::frontend_fixture::Lexer::new(&source)
            .tokenize()
            .unwrap();
        let mut syntax = SyntaxTrees::new(source_text::SourceId(99));
        source_parser::parse_with_shared_source(
            &mut syntax,
            source_text::SourceId(99),
            source_admission::SlabStr::from(source.as_str()),
            &tokens,
        )
        .unwrap();
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok());
        let mut program =
            symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(program.is_ok(), "{:?}", program.typing_diagnostics());
        let args =
            [8, 16].map(|width| program.typed.type_pool.intern_boolean(width).unwrap().raw());
        let mut prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
            &program.ast,
            &program.dense_index,
            &program.resolved,
            &program.typed,
        );
        let mut roots: Vec<_> = program
            .ast
            .root_item_handles()
            .iter()
            .filter_map(|&handle| {
                Some((
                    program
                        .resolved
                        .item_symbol(&program.dense_index, handle)?
                        .raw(),
                    handle,
                ))
            })
            .collect();
        roots.sort_by_key(|row| row.0);
        let &(owner, item) = roots
            .iter()
            .find(|&&(_, handle)| matches!(program.ast.root_item(handle), Item::Conformance(_)))
            .unwrap();
        let symbol = program
            .resolved
            .conformance_member_symbol(owner, 0)
            .unwrap()
            .raw();
        let target = LayoutTargetFacts {
            profile: "x86_64-unknown-linux".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        let context = LayoutSettlementContext {
            syntax: &program.ast,
            dense_index: &program.dense_index,
            resolved: &program.resolved,
            typed: &program.typed,
            target: &target,
            root_items_by_symbol: &roots,
            layout_storage_symbols_sorted: &[],
        };
        assert_eq!(plan_ignores_types(&context, item, 0), expected == 1);
        let plans = PlanInvocations::default();
        let mut keys = Vec::new();
        for raw in args {
            plans
                .register(
                    &context,
                    &mut prepared,
                    item,
                    0,
                    symbol,
                    &[(None, raw)],
                    &mut keys,
                )
                .unwrap();
        }
        assert_eq!(keys.len(), expected);
        for (_, spec) in keys {
            let input = SideTableContext {
                syntax: context.syntax,
                dense_index: context.dense_index,
                resolved: context.resolved,
                typed: context.typed,
                prepared: &prepared,
            };
            compile_side_table_invocation(&input, spec).unwrap();
        }
    }
}

#[cfg(test)]
fn settle_policy_fixture(
    workers: usize,
    alignment: u64,
) -> (Vec<PreparedFixedLayoutEntry>, Result<(), Vec<Diagnostic>>) {
    worker_budget::ExecutionBudget::with_workers(workers)
        .unwrap()
        .run(|| run_policy_fixture(alignment))
}

#[cfg(test)]
fn run_policy_fixture(
    alignment: u64,
) -> (Vec<PreparedFixedLayoutEntry>, Result<(), Vec<Diagnostic>>) {
    let mut source = String::from(
        r#"
        data LayoutStorage<Value, Policy> {}
        data First { field: u8; }
        data Second { field: u8; }
        data Third { field: u8; }
        data Identity { case None; case Some(value: u64); }
        data Kind { case Scalar; case Nested; case Default; }
        data Field { key: u64; size: u64; align: u64; identity: Identity; kind: Kind; layout_source: Kind; }
        data Payload { key: u64; identity: Identity; payload_fields: [Field; 32]; payload_field_count: u64;
            retired_payload_identities: [u64; 32]; retired_payload_identity_count: u64; }
        data Schema { fields: [Field; 64]; field_declaration_order: [u64; 64]; field_count: u64;
            retired_field_identities: [u64; 64]; retired_field_identity_count: u64; cases: [Payload; 32];
            case_count: u64; retired_case_identities: [u64; 32]; retired_case_identity_count: u64; }
        data Placement { case At(offset: u64); case Overlay(group: u64); }
        data Entry { key: u64; representation: Placement; }
        data Plan { entries: [Entry; 64]; entry_count: u64; size_fixed: u64; size_is_dynamic: bool8; align: u64; }
        trait Layout<T> { machine plan(schema: Schema) -> Plan reaches none; }
    "#,
    );
    {
        use std::fmt::Write;
        writeln!(source, r#"
        machine place(schema: Schema) -> Plan reaches none {{
                mutable entries: [Entry; 64];
                entries[0] = Entry {{ key: 1, representation: Placement::At {{ offset: 0 }} }};
                Plan {{ entries: entries, entry_count: 1, size_fixed: 1, size_is_dynamic: false, align: {alignment} }}
        }}
        LeftPolicy<T> satisfies Layout<T> {{
            machine plan(schema: Schema) -> Plan reaches none {{ place(schema) }}
        }}
        RightPolicy<T> satisfies Layout<T> {{
            machine plan(schema: Schema) -> Plan reaches none {{ place(schema) }}
        }}"#).unwrap();
    }
    let tokens = crate::test_support::frontend_fixture::Lexer::new(&source)
        .tokenize()
        .unwrap();
    let mut syntax = SyntaxTrees::new(source_text::SourceId(99));
    source_parser::parse_with_shared_source(
        &mut syntax,
        source_text::SourceId(99),
        source_admission::SlabStr::from(source.as_str()),
        &tokens,
    )
    .unwrap();
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
        syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
    );
    assert!(resolved.is_ok());
    let mut program = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
    assert!(program.is_ok(), "{:?}", program.typing_diagnostics());

    let symbol = |name: &str| {
        program
            .ast
            .root_item_handles()
            .iter()
            .find_map(|&handle| {
                let identifier = match program.ast.root_item(handle) {
                    Item::Data(data) => &data.name,
                    Item::Conformance(policy) => policy.alias.as_ref()?,
                    _ => return None,
                };
                (identifier.as_str(&program.ast) == name).then(|| {
                    program
                        .resolved
                        .item_symbol(&program.dense_index, handle)
                        .unwrap()
                })
            })
            .unwrap()
    };
    let storage = symbol("LayoutStorage");
    let left = symbol("LeftPolicy");
    let right = symbol("RightPolicy");
    let applications = [
        (symbol("Second"), left),
        (symbol("First"), right),
        (symbol("Third"), left),
    ];
    program.resolved.layout_storage_symbols.push(storage);
    let pool = &mut program.typed.type_pool;
    let demands = applications.map(|(data, policy)| {
        let value = pool.intern_data(data.raw());
        let policy = pool.intern_generic_instance(policy.raw(), &[value.raw()]);
        DemandedLayoutStorage {
            layout_type_id: pool
                .intern_generic_instance(storage.raw(), &[value.raw(), policy.raw()]),
            policy_const_overrides: Vec::new(),
        }
    });
    let mut prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
        &program.ast,
        &program.dense_index,
        &program.resolved,
        &program.typed,
    );
    let inputs = crate::compile_time_invocations::TypedSideTableInputs {
        syntax: &program.ast,
        dense_index: &program.dense_index,
        resolved: &program.resolved,
        typed: &program.typed,
    };
    let mut plans = CompiledLayoutPlans::default();
    for profile in ["linux_x86_64", "macos_arm64"] {
        let target = LayoutTargetFacts {
            profile: profile.into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
        };
        let result = settle_demanded_layout_storage_plans_for_target(
            inputs,
            &mut prepared,
            &target,
            &demands,
            &mut plans,
        );
        if result.is_err() {
            return (prepared.fixed_layouts, result);
        }
        assert_eq!(plans.plans.compiled_plans.len(), 2);
    }
    let schema = LayoutSchema {
        fields: Vec::new(),
        cases: Vec::new(),
        retired: Vec::new(),
    };
    let argument = build_schema_argument_from_side_tables(&schema).unwrap();
    for (_, plan) in &plans.plans.compiled_plans {
        let checked = plan.checked_program();
        for _ in 0..2 {
            plan.execute(&[], std::slice::from_ref(&argument)).unwrap();
        }
        assert!(std::ptr::eq(checked, plan.checked_program()));
    }
    (prepared.fixed_layouts, Ok(()))
}

#[test]
fn parallel_layout_settlement_preserves_entries_and_reuses_checked_program() {
    let serial = settle_policy_fixture(1, 1);
    assert_eq!(serial.1, Ok(()));
    assert_eq!(serial.0.len(), 6);
    assert_eq!(serial, settle_policy_fixture(16, 1));
}

#[test]
fn parallel_layout_settlement_reports_first_rejected_plan() {
    let serial = settle_policy_fixture(1, 0);
    let errors = serial.1.as_ref().unwrap_err();
    assert!(
        errors[0]
            .message
            .contains("layout policy for `Second` on `linux_x86_64`: layout size and alignment"),
        "{errors:?}"
    );
    assert!(serial.0.is_empty());
    assert_eq!(serial, settle_policy_fixture(16, 0));
}

#[test]
fn reflects_machine_and_rejects_unbounded_and_non_layout_types() {
    use typed_trees::side_table::{FixedArrayExtent, TypedSideTableCounts};
    use typed_trees_to_prepared_typed_trees::prepare_syntax_side_table;

    let syntax = SyntaxTrees::new(source_text::SourceId(1));
    let dense_index = syntax.dense_index();
    let resolved = ResolvedSideTable::from_dense_index(&dense_index);
    let mut typed = TypedSideTable::from_counts(TypedSideTableCounts::default());
    let callback = typed.type_pool.intern_machine(&[TypeId::U32], TypeId::U64);
    let callback_array = typed
        .type_pool
        .intern_array(callback, FixedArrayExtent::Literal(3))
        .unwrap();
    let unbounded_signed = typed.type_pool.intern(TypeKind::Int, 1, 0, 1);
    let unbounded_unsigned = typed.type_pool.intern(TypeKind::Int, 0, 0, 1);
    let generic_param = typed.type_pool.intern(TypeKind::GenericParam, 7, 0, 0);
    let math_sort = typed.type_pool.intern(TypeKind::MathematicalSort, 8, 0, 0);
    let math_int = typed
        .type_pool
        .intern(TypeKind::MathematicalInteger, 0, 0, 0);
    let prepared = prepare_syntax_side_table(&syntax, &dense_index, &resolved, &typed);
    let context = SideTableContext {
        syntax: &syntax,
        dense_index: &dense_index,
        resolved: &resolved,
        typed: &typed,
        prepared: &prepared,
    };

    for (pointer_size, pointer_alignment) in [(4u64, 4u64), (8u64, 8u64)] {
        let target = LayoutTargetFacts {
            pointer_size,
            pointer_alignment,
            ..Default::default()
        };
        assert_eq!(representation_bits(&context, callback, &target), None);
        let (cb_geom, cb_kind) = side_table_type_geometry(&context, callback, &target).unwrap();
        assert_eq!(
            (cb_geom.byte_size, cb_geom.byte_alignment, cb_kind),
            (
                pointer_size,
                pointer_alignment,
                PlanLaidSchemaFieldKind::Scalar
            )
        );
        let mut pool = ReflectedTypePool::new(&context.typed.type_pool);
        let (arr_geom, arr_kind, arr_src) =
            side_table_type_geometry_and_source(&context, &mut pool, callback_array, &target)
                .unwrap();
        assert_eq!(
            (
                arr_geom.byte_size,
                arr_geom.byte_alignment,
                arr_kind,
                arr_src
            ),
            (
                pointer_size * 3,
                pointer_alignment,
                PlanLaidSchemaFieldKind::Repeated,
                PlanLaidFieldLayoutSource::Scalar,
            )
        );

        // `address` retains pointer-sized geometry and representation bits.
        assert_eq!(
            representation_bits(&context, TypeId::ADDRESS, &target),
            Some(pointer_size * 8)
        );
        let (addr_geom, _) = side_table_type_geometry(&context, TypeId::ADDRESS, &target).unwrap();
        assert_eq!(
            (addr_geom.byte_size, addr_geom.byte_alignment),
            (pointer_size, pointer_alignment)
        );

        // Unbounded `i`/`u` must fail closed with an explicit non-layout error.
        for unbounded in [unbounded_signed, unbounded_unsigned] {
            assert_eq!(representation_bits(&context, unbounded, &target), None);
            let err = side_table_type_geometry(&context, unbounded, &target).unwrap_err();
            assert!(err.contains("unbounded"), "unexpected error: {err}");
        }

        // Explicit non-layout kinds must fail closed.
        for non_layout in [
            TypeId::UNTYPED_INT,
            TypeId::UNTYPED_FLOAT,
            generic_param,
            math_sort,
            math_int,
        ] {
            let err = side_table_type_geometry(&context, non_layout, &target).unwrap_err();
            assert!(err.contains("non-layout"), "unexpected error: {err}");
        }
    }
}

#[test]
fn reflects_nested_generic_compound_fields_recursively() {
    let source = r#"
        data Inner<U> { value: U; tag: u8; }
        data Holder<T> {
            ptr: @T;
            items: [T; 3];
            nested: Inner<T>;
        }
    "#;
    let tokens = crate::test_support::frontend_fixture::Lexer::new(source)
        .tokenize()
        .unwrap();
    let mut syntax = SyntaxTrees::new(source_text::SourceId(99));
    source_parser::parse_with_shared_source(
        &mut syntax,
        source_text::SourceId(99),
        source_admission::SlabStr::from(source),
        &tokens,
    )
    .unwrap();
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
        syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
    );
    assert!(resolved.is_ok());
    let mut program = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
    assert!(program.is_ok(), "{:?}", program.typing_diagnostics());

    let holder_item = program
        .ast
        .root_item_handles()
        .iter()
        .copied()
        .find(|&handle| {
            matches!(
                program.ast.root_item(handle),
                Item::Data(data) if data.name.as_str(&program.ast) == "Holder"
            )
        })
        .unwrap();
    let holder_param_sym = {
        let Item::Data(data) = program.ast.root_item(holder_item) else {
            unreachable!()
        };
        let tp = &program.ast.items.type_parameters(data.type_parameters)[0];
        program
            .resolved
            .parameter_symbol(tp.name.source_span())
            .unwrap()
            .raw()
    };
    let generic_param_ty =
        program
            .typed
            .type_pool
            .intern(TypeKind::GenericParam, holder_param_sym, 0, 0);
    let tuple_with_param = program
        .typed
        .type_pool
        .intern_tuple(&[generic_param_ty, TypeId::U8]);
    let ref_with_param = program.typed.type_pool.intern_reference(
        generic_param_ty,
        typed_trees::side_table::REFERENCE_ACCESS_SHARED,
    );

    let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
        &program.ast,
        &program.dense_index,
        &program.resolved,
        &program.typed,
    );
    let context = SideTableContext {
        syntax: &program.ast,
        dense_index: &program.dense_index,
        resolved: &program.resolved,
        typed: &program.typed,
        prepared: &prepared,
    };
    let target = LayoutTargetFacts {
        profile: "linux_x86_64".into(),
        pointer_size: 8,
        pointer_alignment: 8,
        case_tag_size: 4,
        case_tag_alignment: 4,
        little_endian: true,
    };

    // Positive: substituting `T = u64` reflects `@u64` (8,8), `[u64; 3]` (24,8), `Inner<u64>` (16,8).
    let (schema_u64, names) =
        reflect_data_layout_schema_with_args(&context, holder_item, &[TypeId::U64.raw()], &target)
            .unwrap();
    assert_eq!(names.len(), 3);
    assert_eq!(
        (
            schema_u64.fields[0].byte_size,
            schema_u64.fields[0].byte_alignment
        ),
        (8, 8)
    );
    assert_eq!(
        (
            schema_u64.fields[1].byte_size,
            schema_u64.fields[1].byte_alignment
        ),
        (24, 8)
    );
    assert_eq!(
        (
            schema_u64.fields[2].byte_size,
            schema_u64.fields[2].byte_alignment
        ),
        (16, 8)
    );

    // Positive: substituting `T = u16` inside `Tuple(T, u8)` and `Reference(T)` recursively.
    let Item::Data(holder_data) = program.ast.root_item(holder_item) else {
        unreachable!()
    };
    let holder_params = program
        .ast
        .items
        .type_parameters(holder_data.type_parameters);
    let mut pool = ReflectedTypePool::new(&context.typed.type_pool);
    let substituted_tuple = substitute_type_param(
        &context,
        &mut pool,
        tuple_with_param,
        holder_params,
        &[TypeId::U16.raw()],
        0,
    );
    let (tuple_geom, _) =
        side_table_type_geometry_in_pool(&context, &mut pool, substituted_tuple, &target).unwrap();
    assert_eq!((tuple_geom.byte_size, tuple_geom.byte_alignment), (4, 2));

    let substituted_ref = substitute_type_param(
        &context,
        &mut pool,
        ref_with_param,
        holder_params,
        &[TypeId::U16.raw()],
        0,
    );
    let ref_row = pool.row(substituted_ref).unwrap();
    assert_eq!(ref_row.kind, TypeKind::Reference);
    assert_eq!(ref_row.data_first, TypeId::U16.raw());

    // Negative: uninstantiated generic `Holder<T>` fails closed on unresolved `T`.
    assert!(reflect_data_layout_schema_with_args(&context, holder_item, &[], &target).is_err());
    // Negative: substituting `T = unbounded i` inside `Holder<T>` fails closed on `[i; 3]`.
    let mut typed_with_unbounded = program.typed.clone();
    let unbounded_i = typed_with_unbounded
        .type_pool
        .intern(TypeKind::Int, 1, 0, 1);
    let context_unbounded = SideTableContext {
        syntax: &program.ast,
        dense_index: &program.dense_index,
        resolved: &program.resolved,
        typed: &typed_with_unbounded,
        prepared: &prepared,
    };
    let err = reflect_data_layout_schema_with_args(
        &context_unbounded,
        holder_item,
        &[unbounded_i.raw()],
        &target,
    )
    .err()
    .unwrap();
    assert!(err.contains("unbounded"), "unexpected error: {err}");
}
