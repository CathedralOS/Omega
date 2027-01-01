// We compute closed `StorageGeometry` for `size_of` and `align_of` queries over primitives, fixed arrays, and non-generic records using the same placement rules as storage, leaving target-dependent carriers deferred.
use super::{DeclarationIndex, unwrap_carrier_type_row};
use layout_plans::{LayoutSummary, StorageGeometry};
use prepared_source::side_table::{PreparedConstValue, PreparedSideTable};
use syntax_trees::expression::StaticMachineArgument;
use syntax_trees::item::{DataMember, Item};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{FixedArrayExtent, TypeId, TypeKind, TypedSideTable};

pub(super) fn geometry(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    expression_slot: u32,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &PreparedSideTable,
    argument: &StaticMachineArgument,
) -> Option<StorageGeometry> {
    let value_type = if argument.type_reference.is_valid() {
        typed.type_reference_type(dense.type_reference_slot(argument.type_reference)?)?
    } else {
        typed.applied_call_argument(expression_slot, 0)?
    };
    if value_type == TypeId::ADDRESS {
        return Some(word(8));
    }
    let row = typed.type_pool.row(value_type)?;
    if row.kind != TypeKind::Data {
        return primitive(
            typed,
            value_type,
            layout_planning::standalone_integer_geometry,
        );
    }
    let symbol = row.data_first;
    let [(_, handle)] = index.data_items_for_symbol(symbol) else {
        return None;
    };
    let Item::Data(data) = syntax.items.item(*handle) else {
        return None;
    };
    if !data.type_parameters.is_empty()
        || data.quotient.is_some()
        || data.generic_instance.is_some()
    {
        return None;
    }
    let mut fields = Vec::new();
    for member in syntax.items.data_members(data.members) {
        let DataMember::Field(field) = member else {
            return None;
        };
        if field.relevance == language_core::BindingRelevance::Erased {
            continue;
        }
        let value_type =
            typed.type_reference_type(dense.type_reference_slot(field.type_reference)?)?;
        fields.push(field_geometry(typed, prepared, value_type)?);
    }
    if fields.is_empty() {
        return None;
    }
    layout_planning::conventional_record_geometry(fields)
        .ok()
        .map(|(_, storage)| storage)
}

fn field_geometry(
    typed: &TypedSideTable,
    prepared: &PreparedSideTable,
    type_id: TypeId,
) -> Option<StorageGeometry> {
    let row = typed.type_pool.row(type_id)?;
    if row.kind != TypeKind::Array {
        return primitive(typed, type_id, layout_planning::field_integer_geometry);
    }
    let count = match typed.type_pool.array_extent(type_id) {
        FixedArrayExtent::Expression {
            expression_slot, ..
        } => {
            let PreparedConstValue::Uint(count) =
                prepared.expression_const_value(expression_slot)?
            else {
                return None;
            };
            count
        }
        FixedArrayExtent::Literal(count) => count,
        FixedArrayExtent::Missing | FixedArrayExtent::ConstParameter { .. } => return None,
    };
    let element = primitive(
        typed,
        TypeId::new(row.data_first)?,
        layout_planning::standalone_integer_geometry,
    )?;
    LayoutSummary::fixed_array(LayoutSummary::primitive(element, false), count)
        .ok()
        .map(|array| array.geometry)
}

pub(super) fn primitive(
    typed: &TypedSideTable,
    type_id: TypeId,
    integer: fn(u16) -> Option<StorageGeometry>,
) -> Option<StorageGeometry> {
    let row = unwrap_carrier_type_row(type_id, typed)?;
    match row.kind {
        TypeKind::Unit => Some(unit()),
        TypeKind::Bool => integer(u16::try_from(row.boolean_width()?).ok()?),
        TypeKind::Int => integer(u16::try_from(row.data_second).ok()?),
        TypeKind::Float if matches!(row.data_first, 32 | 64) => {
            Some(word(u64::from(row.data_first) / 8))
        }
        TypeKind::ClassifiedScalar => {
            let carrier = TypeId::new(row.data_first)?;
            primitive(typed, carrier, integer)
        }
        TypeKind::Never
        | TypeKind::Str
        | TypeKind::Float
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
        | TypeKind::MathematicalInteger
        | TypeKind::PolicyInteger
        | TypeKind::ConstInteger => None,
    }
}

fn unit() -> StorageGeometry {
    StorageGeometry {
        byte_size: 0,
        byte_alignment: 1,
    }
}

fn word(bytes: u64) -> StorageGeometry {
    StorageGeometry {
        byte_size: bytes,
        byte_alignment: bytes,
    }
}
