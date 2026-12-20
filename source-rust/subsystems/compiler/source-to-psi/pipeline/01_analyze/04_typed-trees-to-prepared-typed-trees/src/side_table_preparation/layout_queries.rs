// We compute closed `StorageGeometry` for `size_of` and `align_of` queries over primitives, fixed arrays, and non-generic records using the same placement rules as storage, leaving target-dependent carriers deferred.
use super::{DeclarationIndex, unwrap_carrier_type_row};
use layout_plans::{LayoutSummary, StorageGeometry};
use numerics::integer_carrier::{FixedInteger, positive_decimal_width};
use prepared_source::side_table::{PreparedConstValue, PreparedSideTable};
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::expression::StaticMachineArgument;
use syntax_trees::item::{DataMember, Item};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::{FixedArrayExtent, TypeId, TypeKind, TypedSideTable};

pub(super) fn geometry(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &PreparedSideTable,
    argument: &StaticMachineArgument,
) -> Option<StorageGeometry> {
    let symbol = if argument.type_reference.is_valid() {
        let ty = typed.type_reference_type(dense.type_reference_slot(argument.type_reference)?)?;
        let row = typed.type_pool.row(ty)?;
        if row.kind != TypeKind::Data {
            return primitive(typed, ty, layout_planning::standalone_integer_geometry);
        }
        row.data_first
    } else {
        let [name] = argument.path.as_ref() else {
            return None;
        };
        if argument.application.is_some() {
            return None;
        }
        // A bare path has no type-reference slot. Use the declaration
        // selected at this occurrence, including qualified names.
        if let Some(symbol) = resolved.static_data_argument(name.source_span()) {
            symbol.raw()
        } else {
            return match name.as_str(syntax) {
                "unit" | "Unit" => Some(unit()),
                "bool" => Some(word(1)),
                "f32" | "char" => Some(word(4)),
                "f64" | "address" | "usize" | "isize" => Some(word(8)),
                name => {
                    let width = match name.strip_prefix("bool") {
                        Some(digits) => positive_decimal_width(digits)?.get(),
                        None => FixedInteger::from_decimal_spelling(name)?.width(),
                    };
                    layout_planning::standalone_integer_geometry(u16::try_from(width).ok()?)
                }
            };
        }
    };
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
        let ty = typed.type_reference_type(dense.type_reference_slot(field.type_reference)?)?;
        fields.push(field_geometry(typed, prepared, ty)?);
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
    ty: TypeId,
) -> Option<StorageGeometry> {
    let row = typed.type_pool.row(ty)?;
    if row.kind != TypeKind::Array {
        return primitive(typed, ty, layout_planning::field_integer_geometry);
    }
    let count = match typed.type_pool.array_extent(ty) {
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
    ty: TypeId,
    integer: fn(u16) -> Option<StorageGeometry>,
) -> Option<StorageGeometry> {
    let row = unwrap_carrier_type_row(ty, typed)?;
    match row.kind {
        TypeKind::Unit => Some(unit()),
        TypeKind::Bool if row.is_truth_only_boolean() => Some(word(1)),
        TypeKind::Bool => integer(u16::try_from(row.boolean_width()?).ok()?),
        TypeKind::Int => integer(u16::try_from(row.data_second).ok()?),
        TypeKind::Float if matches!(row.data_first, 32 | 64) => {
            Some(word(u64::from(row.data_first) / 8))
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
