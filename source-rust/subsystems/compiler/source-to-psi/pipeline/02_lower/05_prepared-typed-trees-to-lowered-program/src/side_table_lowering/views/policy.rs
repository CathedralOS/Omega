use super::*;
use access_admission::{AccessFields, ValidatedPlacement};
use access_vocabulary::{BoundaryReach, ExternalRead, FieldAccess, StablePermissions};

pub(super) fn width(field: &RecordField) -> Option<u8> {
    scalar_width(field.value_type)
}

fn scalar_width(value_type: ValueType) -> Option<u8> {
    let ValueType::Scalar(scalar, qualification) = value_type else {
        return None;
    };
    if qualification != crate::body::Qualification::NONE {
        return None;
    }
    terminal_semantics::reference_storage_byte_width(scalar)
}

pub(super) fn layout_value_type(
    context: &SideTableContext<'_>,
    value_type: ValueType,
) -> Option<(u64, u64)> {
    if let Some(bytes) = scalar_width(value_type) {
        return Some((u64::from(bytes), u64::from(bytes)));
    }
    let ValueType::Record(owner, qualification, _) = value_type else {
        return None;
    };
    let record = context.records.get(owner)?;
    if qualification != crate::body::Qualification::NONE || record.authored_layout.is_some() {
        return None;
    }
    match &record.shape {
        StorageShape::Record(fields) => {
            let mut bytes = 0u64;
            let mut alignment = 1;
            for member in fields {
                let size = u64::from(width(member)?);
                if !bytes.is_multiple_of(size) {
                    return None;
                }
                alignment = alignment.max(size);
                bytes = bytes.checked_add(size)?;
            }
            (bytes > 0 && bytes.is_multiple_of(alignment)).then_some((bytes, alignment))
        }
        StorageShape::PrimitiveScalar {
            scalar_type,
            qualification,
        } => {
            if *qualification != crate::body::Qualification::NONE {
                return None;
            }
            let bytes = u64::from(terminal_semantics::reference_storage_byte_width(
                *scalar_type,
            )?);
            Some((bytes, bytes))
        }
        StorageShape::FixedArray {
            element,
            qualification,
            length,
        } => {
            if *qualification != crate::body::Qualification::NONE {
                return None;
            }
            let terminal_psi::ArrayExtent::Literal(len) = *length else {
                return None;
            };
            let (elem_bytes, elem_align) = layout_value_type(context, ValueType::record(*element))?;
            let total = elem_bytes.checked_mul(len)?;
            (total > 0 && total.is_multiple_of(elem_align)).then_some((total, elem_align))
        }
        _ => None,
    }
}

// A flat record of scalar leaves or fixed scalar array has a target-independent
// layout when each offset and the total width already meet natural alignment.
pub(super) fn layout(context: &SideTableContext<'_>, field: &RecordField) -> Option<(u64, u64)> {
    layout_value_type(context, field.value_type)
}

pub(super) fn leaf_layout(
    context: &SideTableContext<'_>,
    field: &RecordField,
) -> Option<(u64, u64)> {
    if let ValueType::Record(owner, qualification, _) = field.value_type
        && qualification == crate::body::Qualification::NONE
        && let Some(record) = context.records.get(owner)
        && let StorageShape::FixedArray { element, .. } = &record.shape
    {
        return layout_value_type(context, ValueType::record(*element));
    }
    layout(context, field)
}

/// Only an unchanged fresh plan is issuance-only. A plan with accessor
/// edits needs full placement and permission validation.
pub(in crate::side_table_lowering) fn issuer_plan(
    context: &SideTableContext<'_>,
    policy: &syntax_trees::expression::StaticMachineArgument,
) -> Option<super::super::access::Issuance> {
    let plan = policy_plan(context, policy)?;
    (plan.readers.is_empty()
        && plan.writers.is_empty()
        && plan.observations.is_empty()
        && !plan.has_field_entries)
        .then_some(plan.issuance)
}

pub(in crate::side_table_lowering) fn policy_plan(
    context: &SideTableContext<'_>,
    policy: &syntax_trees::expression::StaticMachineArgument,
) -> Option<super::super::access::AccessPolicyPlan> {
    prepared_policy(context, policy)?
        .plan
        .map_operands(|&slot| context.dense_index.expressions.handle_at(slot as usize))
}

use access_vocabulary::ObservationDemand;
use prepared_source::view_policies::{PolicyRegion, PreparedPolicy};
use syntax_trees::expression::StaticMachineArgument;

fn prepared_policy<'ctx>(
    context: &SideTableContext<'ctx>,
    policy: &StaticMachineArgument,
) -> Option<&'ctx PreparedPolicy> {
    policy.application.is_none().then_some(())?;
    let symbol = context
        .resolved
        .static_argument_symbol(context.dense_index, policy)?
        .raw();
    let rows = &context.prepared.access_policies;
    Some(&rows[rows.binary_search_by_key(&symbol, |row| row.symbol).ok()?])
}

// Bind the settled rows to lowered storage. Geometry depends on the actual
// scalar, record and array shapes chosen for this specialization.
pub(super) fn placement(
    context: &SideTableContext<'_>,
    layout_ref: TypeReferenceHandle,
    policy: &StaticMachineArgument,
    schema_ref: TypeReferenceHandle,
    fields: &[RecordField],
) -> Option<ValidatedPlacement> {
    let symbol = context
        .resolved
        .type_symbol(context.dense_index, layout_ref)?
        .raw();
    let rows = &context.prepared.view_layouts;
    let row = &rows[rows.binary_search_by_key(&symbol, |row| row.symbol).ok()?];
    if row.schema_symbol
        != context
            .resolved
            .type_symbol(context.dense_index, schema_ref)?
            .raw()
    {
        return None;
    }
    let report = &row.report;
    let size = report.size?;
    let align = report.align;
    let offsets = report.offsets.as_ref()?;
    if fields.len() != offsets.len() || fields.len() != report.entries.len() {
        return None;
    }
    let mut placed_ranges = Vec::new();
    for ((field, entry), &offset) in fields.iter().zip(&report.entries).zip(offsets) {
        if field.identity != entry.field {
            return None;
        }
        let (width, alignment) = layout(context, field)?;
        let field_end = offset.checked_add(width)?;
        if !offset.is_multiple_of(alignment)
            || align < alignment
            || field_end > size
            || placed_ranges
                .iter()
                .any(|&(start, end)| offset < end && field_end > start)
        {
            return None;
        }
        placed_ranges.push((offset, field_end));
    }
    let policy = prepared_policy(context, policy)?;
    if !policy.placed || policy.plan.observations.len() > fields.len() {
        return None;
    }
    let schema = context.format_schema_type_reference(schema_ref);
    let mut access = AccessFields::inaccessible(report).ok()?;
    let mut seen = vec![false; fields.len()];
    for (region, demand) in &policy.plan.observations {
        let PolicyRegion::Field {
            owner,
            field: member_name,
        } = region
        else {
            return None;
        };
        if owner != &schema {
            return None;
        }
        let slot = fields
            .iter()
            .position(|field| &field.identity == member_name)?;
        if std::mem::replace(&mut seen[slot], true) {
            return None;
        }
        let (byte_length, byte_alignment) = layout(context, &fields[slot])?;
        let is_fixed_array = matches!(
            fields[slot].value_type,
            ValueType::Record(owner, ..)
                if matches!(
                    context.records.get(owner).map(|r| &r.shape),
                    Some(StorageShape::FixedArray { .. })
                )
        );
        let structural = matches!(fields[slot].value_type, ValueType::Record(..));
        let transfer_bytes = if is_fixed_array {
            let (leaf_bytes, leaf_align) = leaf_layout(context, &fields[slot])?;
            let element_is_scalar = match fields[slot].value_type {
                ValueType::Record(owner, ..) => matches!(
                    context.records.get(owner).map(|r| &r.shape),
                    Some(StorageShape::FixedArray { element, .. })
                        if matches!(
                            context.records.get(*element).map(|e| &e.shape),
                            Some(StorageShape::PrimitiveScalar { .. })
                        )
                ),
                _ => false,
            };
            if element_is_scalar {
                leaf_bytes
            } else {
                leaf_align.min(8)
            }
        } else if structural {
            byte_alignment.min(8)
        } else {
            byte_length
        };
        let transfer_width_bits = u16::try_from(transfer_bytes.checked_mul(8)?).ok()?;
        let field_access = match *demand {
            None => FieldAccess::Inaccessible,
            Some((ObservationDemand::Atomic(_), _)) => return None,
            Some((
                ObservationDemand::Stable {
                    read,
                    take,
                    write,
                    swap,
                },
                exposure,
            )) => {
                let operations = StablePermissions {
                    read,
                    take,
                    write,
                    swap,
                };
                if structural {
                    FieldAccess::Region {
                        byte_length,
                        byte_alignment,
                        transfer_width_bits,
                        observation: access_vocabulary::ObservationModel::Stable,
                        permissions: operations.into(),
                        exposure,
                    }
                } else {
                    FieldAccess::Stable {
                        transfer_width_bits,
                        operations,
                        exposure,
                    }
                }
            }
            Some((ObservationDemand::External { read, write }, exposure)) => {
                if structural && !is_fixed_array {
                    return None;
                }
                if is_fixed_array {
                    FieldAccess::Region {
                        byte_length,
                        byte_alignment,
                        transfer_width_bits,
                        observation: access_vocabulary::ObservationModel::External,
                        permissions: access_vocabulary::AccessPermissions {
                            read: matches!(read, ExternalRead::Read),
                            take: matches!(read, ExternalRead::Take),
                            write,
                            swap: false,
                            atomic: Default::default(),
                        },
                        exposure,
                    }
                } else {
                    FieldAccess::External {
                        transfer_width_bits,
                        read,
                        write,
                        exposure,
                    }
                }
            }
        };
        let key = access
            .entries()
            .iter()
            .find(|entry| entry.field() == member_name)?
            .key();
        access.set(key, field_access).ok()?;
    }
    access_admission::validate_placement(report.clone(), access, BoundaryReach::from_services([]))
        .ok()
}
