// Check stored function domains before proof-only declarations lose their runtime layout.
// Enforces strict positivity across direct recursion, mutual recursion between data
// declarations, and contravariant generic type parameters (e.g. `Contra<Bad>` where
// `Contra<T>` places `T` in a stored machine input).
use super::*;
use syntax_trees::item::{DataDefinition, DataMember, Item};
use typed_trees::side_table::TypeKind;

pub(in super::super) fn check(
    context: &SideTableContext<'_>,
    machine: MachineId,
    owner: u32,
    definition: &DataDefinition,
) -> Checked<bool> {
    let mut recursive_result = false;
    let pool = &context.typed.type_pool;
    let mut pending = Vec::new();
    // Visited `(data_symbol, in_domain)` states prevent infinite walks over
    // mutually recursive data declarations while preserving domain polarity.
    let mut visited_data: Vec<(u32, bool)> = Vec::new();
    for member in context.syntax.items.data_members(definition.members) {
        let fields = match member {
            DataMember::Field(field) => std::slice::from_ref(field),
            DataMember::Variant(variant) => {
                context.syntax.items.data_payload_fields(variant.payload)
            }
            DataMember::Retired(_) => continue,
        };
        for field in fields {
            let Some(root) = context.type_reference_type(field.type_reference) else {
                continue;
            };
            visited_data.clear();
            pending.clear();
            pending.push((root.raw(), false));
            // Strict positivity forbids *any* occurrence below a function domain.
            // Crossing a second domain cannot restore positivity.
            while let Some((raw, in_domain)) = pending.pop() {
                let row = TypeId::new(raw)
                    .and_then(|id| pool.row(id))
                    .ok_or_else(|| {
                        refuse(
                            machine,
                            Construct::Machine,
                            Unserved::Type("missing inductive field type"),
                        )
                    })?;
                if in_domain
                    && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    && row.data_first == owner
                {
                    let mut error = refuse(
                        machine,
                        Construct::Machine,
                        Unserved::Type(
                            "recursive occurrence in a stored function input is not strictly positive",
                        ),
                    );
                    error.source_span = Some(field.name.source_span());
                    return Err(error);
                }
                match row.kind {
                    TypeKind::Machine | TypeKind::Tuple => {
                        let callable = row.kind == TypeKind::Machine;
                        if callable && row.data_third != 0 {
                            if let Some(result) =
                                TypeId::new(row.data_third).and_then(|id| pool.row(id))
                                && result.kind == TypeKind::Data
                                && result.data_first == owner
                            {
                                recursive_result = true;
                            }
                            pending.push((row.data_third, in_domain));
                        }
                        for &argument in pool.arguments_slice(row.data_first, row.data_second) {
                            pending.push((argument, callable || in_domain));
                        }
                    }
                    TypeKind::Data => {
                        let target_symbol = row.data_first;
                        if target_symbol != owner
                            && !visited_data.contains(&(target_symbol, in_domain))
                            && let Some(item_handle) = context.item_for_symbol(target_symbol)
                            && let Item::Data(target_def) = context.syntax.items.item(item_handle)
                        {
                            visited_data.push((target_symbol, in_domain));
                            enqueue_data_fields(context, target_def, in_domain, &mut pending);
                        }
                    }
                    TypeKind::GenericInstance => {
                        let target_symbol = row.data_first;
                        let args = pool.arguments_slice(row.data_second, row.data_third);
                        let negative_params =
                            generic_data_negative_params(context, target_symbol, args.len());
                        for (index, &argument) in args.iter().enumerate() {
                            let arg_in_domain =
                                in_domain || negative_params.get(index).copied().unwrap_or(false);
                            pending.push((argument, arg_in_domain));
                        }
                        if target_symbol != owner
                            && !visited_data.contains(&(target_symbol, in_domain))
                            && let Some(item_handle) = context.item_for_symbol(target_symbol)
                            && let Item::Data(target_def) = context.syntax.items.item(item_handle)
                        {
                            visited_data.push((target_symbol, in_domain));
                            enqueue_data_fields(context, target_def, in_domain, &mut pending);
                        }
                    }
                    TypeKind::Array | TypeKind::Reference | TypeKind::Slice => {
                        pending.push((row.data_first, in_domain));
                    }
                    TypeKind::Unit
                    | TypeKind::Bool
                    | TypeKind::Never
                    | TypeKind::Str
                    | TypeKind::Int
                    | TypeKind::Float
                    | TypeKind::UntypedInt
                    | TypeKind::UntypedFloat
                    | TypeKind::GenericParam
                    | TypeKind::MathematicalSort
                    | TypeKind::MathematicalInteger
                    | TypeKind::PolicyInteger
                    | TypeKind::ConstInteger => continue,
                }
            }
        }
    }
    Ok(recursive_result)
}

fn enqueue_data_fields(
    context: &SideTableContext<'_>,
    definition: &DataDefinition,
    in_domain: bool,
    pending: &mut Vec<(u32, bool)>,
) {
    for member in context.syntax.items.data_members(definition.members) {
        let fields = match member {
            DataMember::Field(field) => std::slice::from_ref(field),
            DataMember::Variant(variant) => {
                context.syntax.items.data_payload_fields(variant.payload)
            }
            DataMember::Retired(_) => continue,
        };
        for field in fields {
            if let Some(field_ty) = context.type_reference_type(field.type_reference) {
                pending.push((field_ty.raw(), in_domain));
            }
        }
    }
}

/// Returns a per-argument boolean vector where `true` means that generic type
/// parameter of `data_symbol` occurs inside a stored function input domain.
fn generic_data_negative_params(
    context: &SideTableContext<'_>,
    data_symbol: u32,
    arg_count: usize,
) -> Vec<bool> {
    let mut negative = vec![false; arg_count];
    if arg_count == 0 {
        return negative;
    }
    let Some(item_handle) = context.item_for_symbol(data_symbol) else {
        return negative;
    };
    let Item::Data(definition) = context.syntax.items.item(item_handle) else {
        return negative;
    };
    let pool = &context.typed.type_pool;
    let mut pending = Vec::new();
    enqueue_data_fields(context, definition, false, &mut pending);
    let mut visited_nested: Vec<(u32, bool)> = Vec::new();
    while let Some((raw, in_domain)) = pending.pop() {
        let Some(row) = TypeId::new(raw).and_then(|id| pool.row(id)) else {
            continue;
        };
        match row.kind {
            TypeKind::GenericParam => {
                if in_domain && row.data_first == data_symbol {
                    let param_index = row.data_second as usize;
                    if let Some(slot) = negative.get_mut(param_index) {
                        *slot = true;
                    }
                }
            }
            TypeKind::Machine | TypeKind::Tuple => {
                let callable = row.kind == TypeKind::Machine;
                if callable && row.data_third != 0 {
                    pending.push((row.data_third, in_domain));
                }
                for &argument in pool.arguments_slice(row.data_first, row.data_second) {
                    pending.push((argument, callable || in_domain));
                }
            }
            TypeKind::GenericInstance => {
                let nested_symbol = row.data_first;
                let nested_args = pool.arguments_slice(row.data_second, row.data_third);
                let nested_neg = if nested_symbol != data_symbol
                    && !visited_nested.contains(&(nested_symbol, true))
                {
                    visited_nested.push((nested_symbol, true));
                    generic_data_negative_params(context, nested_symbol, nested_args.len())
                } else {
                    Vec::new()
                };
                for (index, &argument) in nested_args.iter().enumerate() {
                    let arg_in_domain =
                        in_domain || nested_neg.get(index).copied().unwrap_or(false);
                    pending.push((argument, arg_in_domain));
                }
            }
            TypeKind::Array | TypeKind::Reference | TypeKind::Slice => {
                pending.push((row.data_first, in_domain));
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
            | TypeKind::MathematicalInteger
            | TypeKind::PolicyInteger
            | TypeKind::ConstInteger => continue,
        }
    }
    negative
}
