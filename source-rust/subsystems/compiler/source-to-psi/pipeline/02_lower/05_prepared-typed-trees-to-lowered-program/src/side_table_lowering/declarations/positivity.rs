// Check stored function domains before proof-only declarations lose their runtime layout.
// Enforces strict positivity across direct recursion, mutual recursion between data
// declarations, and contravariant generic type parameters (e.g. `Contra<Bad>` where
// `Contra<T>` places `T` in a stored machine input).
use super::*;
use syntax_trees::item::{
    DataDefinition, DataMember, Item, MathematicalTypeHandle, MathematicalTypeNode,
};
use typed_trees::side_table::TypeKind;

fn collect_mathematical_type_occurrences(
    context: &SideTableContext<'_>,
    handle: MathematicalTypeHandle,
    in_domain: bool,
    pending: &mut Vec<(u32, bool)>,
) {
    if !handle.is_valid() {
        return;
    }
    match context.syntax.items.mathematical_type(handle) {
        MathematicalTypeNode::Ordinary(reference) => {
            if let Some(ty) = context.type_reference_type(*reference) {
                pending.push((ty.raw(), in_domain));
            } else if let Some(sym) = context
                .resolved
                .type_symbol(context.dense_index, *reference)
            {
                // When Stage 03 left a mathematical type reference unlowered, inspect its resolved data symbol directly.
                if let Some(item_handle) = context.item_for_symbol(sym.raw())
                    && matches!(context.syntax.items.item(item_handle), Item::Data(_))
                {
                    let synthetic =
                        context
                            .typed
                            .type_pool
                            .rows
                            .iter()
                            .enumerate()
                            .find_map(|(idx, row)| {
                                (row.kind == TypeKind::Data && row.data_first == sym.raw())
                                    .then(|| TypeId::new(idx as u32 + 1))
                                    .flatten()
                            });
                    if let Some(ty) = synthetic {
                        pending.push((ty.raw(), in_domain));
                    }
                }
            }
        }
        MathematicalTypeNode::Arrow {
            domain, codomain, ..
        } => {
            collect_mathematical_type_occurrences(context, *domain, true, pending);
            collect_mathematical_type_occurrences(context, *codomain, in_domain, pending);
        }
        MathematicalTypeNode::Application { callee, .. } => {
            collect_mathematical_type_occurrences(context, *callee, in_domain, pending);
        }
    }
}

fn mathematical_type_reaches_symbol_negatively(
    context: &SideTableContext<'_>,
    handle: MathematicalTypeHandle,
    owner: u32,
    in_domain: bool,
    visited_data: &mut Vec<(u32, bool)>,
) -> bool {
    if !handle.is_valid() {
        return false;
    }
    match context.syntax.items.mathematical_type(handle) {
        MathematicalTypeNode::Ordinary(reference) => {
            type_ref_reaches_symbol_negatively(context, *reference, owner, in_domain, visited_data)
        }
        MathematicalTypeNode::Arrow {
            domain, codomain, ..
        } => {
            mathematical_type_reaches_symbol_negatively(context, *domain, owner, true, visited_data)
                || mathematical_type_reaches_symbol_negatively(
                    context,
                    *codomain,
                    owner,
                    in_domain,
                    visited_data,
                )
        }
        MathematicalTypeNode::Application { callee, .. } => {
            mathematical_type_reaches_symbol_negatively(
                context,
                *callee,
                owner,
                in_domain,
                visited_data,
            )
        }
    }
}

fn type_ref_reaches_symbol_negatively(
    context: &SideTableContext<'_>,
    reference: syntax_trees::types::TypeReferenceHandle,
    owner: u32,
    in_domain: bool,
    visited_data: &mut Vec<(u32, bool)>,
) -> bool {
    if !reference.is_valid() {
        return false;
    }
    let Some(symbol) = context.resolved.type_symbol(context.dense_index, reference) else {
        return false;
    };
    let target = symbol.raw();
    if in_domain && target == owner {
        return true;
    }
    if target != owner
        && !visited_data.contains(&(target, in_domain))
        && let Some(item_handle) = context.item_for_symbol(target)
        && let Item::Data(target_def) = context.syntax.items.item(item_handle)
    {
        visited_data.push((target, in_domain));
        for member in context.syntax.items.data_members(target_def.members) {
            let fields = match member {
                DataMember::Field(field) => std::slice::from_ref(field),
                DataMember::Variant(variant) => {
                    context.syntax.items.data_payload_fields(variant.payload)
                }
                DataMember::Retired(_) => continue,
            };
            for field in fields {
                if let Some(math_ty) = field.mathematical_type
                    && mathematical_type_reaches_symbol_negatively(
                        context,
                        math_ty,
                        owner,
                        in_domain,
                        visited_data,
                    )
                {
                    return true;
                }
                if field.type_reference.is_valid()
                    && type_ref_reaches_symbol_negatively(
                        context,
                        field.type_reference,
                        owner,
                        in_domain,
                        visited_data,
                    )
                {
                    return true;
                }
            }
        }
    }
    if let syntax_trees::types::TypeReferenceNode::Generic { arguments, .. } =
        context.syntax.type_references.type_reference(reference)
    {
        for &arg in context
            .syntax
            .type_references
            .type_reference_handles(*arguments)
        {
            if type_ref_reaches_symbol_negatively(context, arg, owner, in_domain, visited_data) {
                return true;
            }
        }
    }
    false
}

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
            if let Some(math_ty) = field.mathematical_type {
                visited_data.clear();
                if mathematical_type_reaches_symbol_negatively(
                    context,
                    math_ty,
                    owner,
                    false,
                    &mut visited_data,
                ) {
                    let mut error = Unserved::Type(
                        "recursive occurrence in a stored function input is not strictly positive",
                    )
                    .at_machine(machine);
                    error.source_span = Some(field.name.source_span());
                    return Err(error);
                }
            }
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
                        Unserved::Type("missing inductive field type").at_machine(machine)
                    })?;
                if in_domain
                    && matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    && row.data_first == owner
                {
                    let mut error = Unserved::Type(
                        "recursive occurrence in a stored function input is not strictly positive",
                    )
                    .at_machine(machine);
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
                        let arguments = pool.arguments_slice(row.data_second, row.data_third);
                        let negative_parameters =
                            generic_data_negative_params(context, target_symbol, arguments.len());
                        for (index, &argument) in arguments.iter().enumerate() {
                            let argument_in_domain = in_domain
                                || negative_parameters.get(index).copied().unwrap_or(false);
                            pending.push((argument, argument_in_domain));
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
                    | TypeKind::ConstInteger
                    | TypeKind::ClassifiedScalar => continue,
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
            if let Some(math_ty) = field.mathematical_type {
                collect_mathematical_type_occurrences(context, math_ty, in_domain, pending);
            }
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
    argument_count: usize,
) -> Vec<bool> {
    let mut negative = vec![false; argument_count];
    if argument_count == 0 {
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
                    let parameter_index = row.data_second as usize;
                    if let Some(slot) = negative.get_mut(parameter_index) {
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
                let nested_arguments = pool.arguments_slice(row.data_second, row.data_third);
                let nested_neg = if nested_symbol != data_symbol
                    && !visited_nested.contains(&(nested_symbol, true))
                {
                    visited_nested.push((nested_symbol, true));
                    generic_data_negative_params(context, nested_symbol, nested_arguments.len())
                } else {
                    Vec::new()
                };
                for (index, &argument) in nested_arguments.iter().enumerate() {
                    let argument_in_domain =
                        in_domain || nested_neg.get(index).copied().unwrap_or(false);
                    pending.push((argument, argument_in_domain));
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
            | TypeKind::ConstInteger
            | TypeKind::ClassifiedScalar => continue,
        }
    }
    negative
}
