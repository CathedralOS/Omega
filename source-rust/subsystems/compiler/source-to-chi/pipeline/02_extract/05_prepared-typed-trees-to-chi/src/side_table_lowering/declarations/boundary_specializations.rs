// Structural type-argument inference for generic boundaries, generic boundary machine specialization (including `Run` custody checks), and static callback reach-bound verification.

use super::*;
use syntax_trees::types::TypeReferenceHandle;
use typed_trees::side_table::TypeKind;

// Structurally matches `param_ty` against `actual_ty` (capped at depth 16) to fill
// omitted generic boundary arguments. We match `GenericParam` by symbol ID before
// falling back to `data_second` so multi-parameter boundaries do not alias onto slot 0.
pub(super) fn infer_generic_boundary_type_args(
    typed: &typed_trees::side_table::TypedSideTable,
    parameter_symbols: &[u32],
    parameter_type: TypeId,
    actual_type: TypeId,
    caller_spec_arguments: &[u32],
    type_arguments: &mut [u32],
    const_overrides: &mut Vec<(usize, u64)>,
    depth: usize,
) {
    if depth >= 16 {
        return;
    }
    let parameter_inner = unwrap_reference_type_id(typed, parameter_type);
    let actual_inner = unwrap_reference_type_id(
        typed,
        substitute_caller_generic_param(typed, actual_type, caller_spec_arguments),
    );
    let Some(param_row) = typed.type_pool.row(parameter_inner) else {
        return;
    };
    match param_row.kind {
        typed_trees::side_table::TypeKind::GenericParam => {
            let index = parameter_symbols
                .iter()
                .position(|&sym| sym != 0 && sym == param_row.data_first)
                .unwrap_or(param_row.data_second as usize);
            if index < type_arguments.len()
                && (type_arguments[index] == 0
                    || TypeId::new(type_arguments[index])
                        .is_some_and(|existing| type_contains_generic_param(typed, existing)))
                && !type_contains_generic_param(typed, actual_inner)
            {
                type_arguments[index] = actual_inner.raw();
            }
        }
        typed_trees::side_table::TypeKind::Slice => {
            if let Some(actual_row) = typed.type_pool.row(actual_inner)
                && actual_row.kind == typed_trees::side_table::TypeKind::Slice
                && let Some(param_elem) = TypeId::new(param_row.data_first)
                && let Some(actual_elem) = TypeId::new(actual_row.data_first)
            {
                infer_generic_boundary_type_args(
                    typed,
                    parameter_symbols,
                    param_elem,
                    actual_elem,
                    caller_spec_arguments,
                    type_arguments,
                    const_overrides,
                    depth + 1,
                );
            }
        }
        typed_trees::side_table::TypeKind::Array => {
            if let Some(actual_row) = typed.type_pool.row(actual_inner)
                && actual_row.kind == typed_trees::side_table::TypeKind::Array
            {
                if let Some(param_elem) = TypeId::new(param_row.data_first)
                    && let Some(actual_elem) = TypeId::new(actual_row.data_first)
                {
                    infer_generic_boundary_type_args(
                        typed,
                        parameter_symbols,
                        param_elem,
                        actual_elem,
                        caller_spec_arguments,
                        type_arguments,
                        const_overrides,
                        depth + 1,
                    );
                }
                if matches!(
                    typed.type_pool.array_extent(parameter_inner),
                    typed_trees::side_table::FixedArrayExtent::ConstParameter { .. }
                ) && let typed_trees::side_table::FixedArrayExtent::Literal(len) =
                    typed.type_pool.array_extent(actual_inner)
                    && let Some(const_slot) = (0..type_arguments.len()).find(|&param_index| {
                        type_arguments[param_index] == 0
                            && !const_overrides.iter().any(|&(ci, _)| ci == param_index)
                    })
                {
                    if let Some(const_ty) = find_interned_const_u64(typed, len) {
                        type_arguments[const_slot] = const_ty;
                    }
                    const_overrides.push((const_slot, len));
                }
            }
        }
        typed_trees::side_table::TypeKind::Tuple => {
            if let Some(actual_row) = typed.type_pool.row(actual_inner)
                && actual_row.kind == typed_trees::side_table::TypeKind::Tuple
            {
                let parameter_elems = typed
                    .type_pool
                    .arguments_slice(param_row.data_first, param_row.data_second);
                let actual_elems = typed
                    .type_pool
                    .arguments_slice(actual_row.data_first, actual_row.data_second);
                for (&param_elem_raw, &actual_elem_raw) in
                    parameter_elems.iter().zip(actual_elems.iter())
                {
                    if let (Some(param_elem), Some(actual_elem)) =
                        (TypeId::new(param_elem_raw), TypeId::new(actual_elem_raw))
                    {
                        infer_generic_boundary_type_args(
                            typed,
                            parameter_symbols,
                            param_elem,
                            actual_elem,
                            caller_spec_arguments,
                            type_arguments,
                            const_overrides,
                            depth + 1,
                        );
                    }
                }
            }
        }
        typed_trees::side_table::TypeKind::GenericInstance => {
            if let Some(actual_row) = typed.type_pool.row(actual_inner)
                && actual_row.kind == typed_trees::side_table::TypeKind::GenericInstance
                && param_row.data_first == actual_row.data_first
            {
                let parameter_arguments = typed
                    .type_pool
                    .arguments_slice(param_row.data_second, param_row.data_third);
                let actual_arguments = typed
                    .type_pool
                    .arguments_slice(actual_row.data_second, actual_row.data_third);
                for (&param_arg_raw, &actual_arg_raw) in
                    parameter_arguments.iter().zip(actual_arguments.iter())
                {
                    if let (Some(param_arg), Some(actual_arg)) =
                        (TypeId::new(param_arg_raw), TypeId::new(actual_arg_raw))
                    {
                        infer_generic_boundary_type_args(
                            typed,
                            parameter_symbols,
                            param_arg,
                            actual_arg,
                            caller_spec_arguments,
                            type_arguments,
                            const_overrides,
                            depth + 1,
                        );
                    }
                }
            }
        }
        typed_trees::side_table::TypeKind::Unit
        | typed_trees::side_table::TypeKind::Bool
        | typed_trees::side_table::TypeKind::Never
        | typed_trees::side_table::TypeKind::Str
        | typed_trees::side_table::TypeKind::Int
        | typed_trees::side_table::TypeKind::Float
        | typed_trees::side_table::TypeKind::UntypedInt
        | typed_trees::side_table::TypeKind::UntypedFloat
        | typed_trees::side_table::TypeKind::Data
        | typed_trees::side_table::TypeKind::Reference
        | typed_trees::side_table::TypeKind::Machine
        | typed_trees::side_table::TypeKind::MathematicalSort
        | typed_trees::side_table::TypeKind::MathematicalInteger
        | typed_trees::side_table::TypeKind::PolicyInteger
        | typed_trees::side_table::TypeKind::ConstInteger
        | typed_trees::side_table::TypeKind::ClassifiedScalar => {}
    }
}

// Structural inference sees only the type pool. Keep the syntax of an
// inferred argument too, so e.g. borrowing a Run retains its placement.
fn boundary_argument_reference(
    context: &SideTableContext<'_>,
    mut expression: syntax_trees::expression::ExpressionHandle,
) -> Option<TypeReferenceHandle> {
    use syntax_trees::expression::ExpressionNode;
    loop {
        match context.syntax.expressions.expression(expression) {
            ExpressionNode::Borrow(borrow) => expression = borrow.target,
            ExpressionNode::Unary(unary) => expression = unary.operand,
            ExpressionNode::Member(_) | ExpressionNode::Name { .. } => {
                let slot = context.dense_index.expression_slot(expression)?;
                let reference = context.typed.binding_reference(slot)?;
                return context
                    .dense_index
                    .type_references
                    .handle_at(reference as usize);
            }
            _ => return None,
        }
    }
}

fn infer_boundary_argument_refs(
    context: &SideTableContext<'_>,
    parameter_type: TypeId,
    mut actual: TypeReferenceHandle,
    parameter_symbols: &[u32],
    explicit_count: usize,
    caller_refs: &[TypeReferenceHandle],
    type_arg_refs: &mut [TypeReferenceHandle],
) {
    use syntax_trees::types::TypeReferenceNode;
    let pool = &context.typed.type_pool;
    let Some(row) = pool.row(unwrap_reference_type_id(context.typed, parameter_type)) else {
        return;
    };
    if row.kind != TypeKind::GenericInstance {
        return;
    }
    let types = &context.syntax.type_references;
    for _ in 0..16 {
        if !actual.is_valid() {
            return;
        }
        match types.type_reference(actual) {
            TypeReferenceNode::Reference { referee, .. } => actual = *referee,
            TypeReferenceNode::Constrained { base_type, .. } => actual = *base_type,
            TypeReferenceNode::Named(_) => {
                let Some(item) = context
                    .resolved
                    .type_symbol(context.dense_index, actual)
                    .and_then(|symbol| context.item_for_symbol(symbol.raw()))
                else {
                    return;
                };
                let Item::TypeAlias(alias) = context.syntax.items.item(item) else {
                    return;
                };
                actual = if alias.expansion.is_valid() {
                    alias.expansion
                } else {
                    alias.authored_expansion
                };
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                let Some(source) = context
                    .type_reference_type(actual)
                    .and_then(|ty| pool.row(ty))
                else {
                    return;
                };
                if source.kind != TypeKind::GenericInstance || source.data_first != row.data_first {
                    return;
                }
                let args = pool.arguments_slice(row.data_second, row.data_third);
                for (&raw, &reference) in args.iter().zip(types.type_reference_handles(*arguments))
                {
                    let Some(param) = TypeId::new(raw).and_then(|id| pool.row(id)) else {
                        continue;
                    };
                    if param.kind != TypeKind::GenericParam {
                        continue;
                    }
                    let index = parameter_symbols
                        .iter()
                        .position(|&symbol| symbol != 0 && symbol == param.data_first)
                        .unwrap_or(param.data_second as usize);
                    if index < explicit_count
                        || index >= type_arg_refs.len()
                        || type_arg_refs[index].is_valid()
                    {
                        continue;
                    }
                    if context.type_reference_has_constrained_descendant(reference) {
                        type_arg_refs[index] = reference;
                    } else if let Some(arg) = context
                        .type_reference_type(reference)
                        .and_then(|id| pool.row(id))
                        && arg.kind == TypeKind::GenericParam
                        && let Some(&forwarded) = caller_refs.get(arg.data_second as usize)
                    {
                        type_arg_refs[index] = forwarded;
                    }
                }
                return;
            }
            _ => return,
        }
    }
}

fn validate_core_resident_access(
    context: &SideTableContext<'_>,
    bootstrap_machine: MachineId,
    call_source: crate::SourceOrigin,
    machine_declaration: &syntax_trees::item::Machine,
    type_arguments: &[u32],
    parameter_name: &str,
) -> Checked<()> {
    let type_parameters = context
        .syntax
        .items
        .type_parameters(machine_declaration.type_parameters);
    let Some(access_idx) = type_parameters
        .iter()
        .position(|param| param.name.as_str(context.syntax) == parameter_name)
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "core memory resident operation lost its access parameter",
        ));
    };
    let selected = type_arguments.get(access_idx).and_then(|&argument| {
        let (super::super::context::CanonicalGenericArg::Raw(raw), _) =
            context.canonicalize_generic_arg(argument, &[], 0)
        else {
            return None;
        };
        context.nullary_index_case(raw)
    });
    let Some((owner, case)) = selected else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "core memory resident operation requires a closed access case",
        ));
    };
    // The sealed resident intrinsics can address only mapped core storage.
    // Resolve the actual case declaration, including forwarded constants.
    let is_core_region = context
        .sources
        .and_then(|sources| sources.bundled_core_file(owner.name.source_span().source_id))
        == Some(language_core::bundled_files::BundledFile::CoreRegion);
    if !is_core_region || !matches!(case.name.as_str(context.syntax), "ReadOnly" | "ReadWrite") {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "core memory resident operation requires ReadOnly or ReadWrite access; Unmapped or foreign access cannot be dereferenced",
        ));
    }
    Ok(())
}

fn value_type_is_zero_valid(
    context: &SideTableContext<'_>,
    value_type: &crate::body::ValueType,
    allow_address_and_sum: bool,
    visiting: &mut Vec<semantic_vocabulary::StructuralTypeId>,
) -> bool {
    match value_type {
        crate::body::ValueType::Scalar(scalar, qual) => {
            if !qual.domains.is_empty() {
                return false;
            }
            match scalar {
                semantic_vocabulary::ScalarType::Integer(int) => {
                    int.bits().is_some() && (allow_address_and_sum || !int.is_address())
                }
                semantic_vocabulary::ScalarType::BooleanBits(_)
                | semantic_vocabulary::ScalarType::IeeeFloat(_) => true,
                semantic_vocabulary::ScalarType::UnsizedBoolean
                | semantic_vocabulary::ScalarType::Callable(_) => false,
            }
        }
        crate::body::ValueType::Record(record_id, qual, _) => {
            if !qual.domains.is_empty() {
                return false;
            }
            record_is_zero_valid(context, *record_id, allow_address_and_sum, visiting)
        }
    }
}

fn record_is_zero_valid(
    context: &SideTableContext<'_>,
    record_id: semantic_vocabulary::StructuralTypeId,
    allow_address_and_sum: bool,
    visiting: &mut Vec<semantic_vocabulary::StructuralTypeId>,
) -> bool {
    if visiting.contains(&record_id) {
        return false;
    }
    let Some(record) = context.records.get(record_id) else {
        return false;
    };
    if record.multiplicity == terminal_psi::StructuralMultiplicity::Linear
        || record.cleanup.is_some()
        || record.has_erased_lifetimes
        || !record.requires.is_empty()
        || !record.erased.is_empty()
    {
        return false;
    }
    visiting.push(record_id);
    let ok = match &record.shape {
        crate::body::StorageShape::Record(fields) => fields.iter().all(|field| {
            field.byte_predicates.is_empty()
                && value_type_is_zero_valid(
                    context,
                    &field.value_type,
                    allow_address_and_sum,
                    visiting,
                )
        }),
        crate::body::StorageShape::FixedArray {
            element,
            qualification,
            ..
        } => {
            qualification.domains.is_empty()
                && record_is_zero_valid(context, *element, allow_address_and_sum, visiting)
        }
        crate::body::StorageShape::PrimitiveScalar {
            scalar_type,
            qualification,
        } => {
            qualification.domains.is_empty()
                && match scalar_type {
                    semantic_vocabulary::ScalarType::Integer(int) => {
                        int.bits().is_some() && (allow_address_and_sum || !int.is_address())
                    }
                    semantic_vocabulary::ScalarType::BooleanBits(_)
                    | semantic_vocabulary::ScalarType::IeeeFloat(_) => true,
                    semantic_vocabulary::ScalarType::UnsizedBoolean
                    | semantic_vocabulary::ScalarType::Callable(_) => false,
                }
        }
        crate::body::StorageShape::Sum(cases) => cases.first().is_some_and(|zero_case| {
            zero_case.fields.iter().all(|field| {
                field.byte_predicates.is_empty()
                    && value_type_is_zero_valid(
                        context,
                        &field.value_type,
                        allow_address_and_sum,
                        visiting,
                    )
            })
        }),
        crate::body::StorageShape::Opaque
        | crate::body::StorageShape::BorrowingOpaque { .. }
        | crate::body::StorageShape::Reference { .. }
        | crate::body::StorageShape::ByteSequence(_)
        | crate::body::StorageShape::ElementView { .. }
        | crate::body::StorageShape::AtomicCell(_, _) => false,
    };
    visiting.pop();
    ok
}

fn validate_core_resident_zero_valid_value(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    call_source: crate::SourceOrigin,
    machine_declaration: &syntax_trees::item::Machine,
    type_arguments: &[u32],
    allow_address_and_sum: bool,
) -> Checked<()> {
    let type_parameters = context
        .syntax
        .items
        .type_parameters(machine_declaration.type_parameters);
    let Some(value_idx) = type_parameters
        .iter()
        .position(|param| param.name.as_str(context.syntax) == "Value")
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "core memory zero-initialization lost its Value type parameter",
        ));
    };
    let Some(value_type_id) = type_arguments.get(value_idx).copied().and_then(TypeId::new) else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "core memory zero-initialization requires a closed Value type argument",
        ));
    };
    let Some(lowered_value) =
        context.lower_type(bootstrap_machine, value_type_id, type_arguments)?
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "core memory zero-initialization requires a concrete Value type",
        ));
    };
    if !value_type_is_zero_valid(
        context,
        &lowered_value,
        allow_address_and_sum,
        &mut Vec::new(),
    ) {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "core memory zero-initialization requires a plain zero-valid Value type without domains, addresses, erased fields, linearity, cleanup, or requires clauses",
        ));
    }
    Ok(())
}

fn validate_core_resident_plain_value(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    call_source: crate::SourceOrigin,
    machine_declaration: &syntax_trees::item::Machine,
    type_arguments: &[u32],
) -> Checked<()> {
    let type_parameters = context
        .syntax
        .items
        .type_parameters(machine_declaration.type_parameters);
    let Some(value_idx) = type_parameters
        .iter()
        .position(|param| param.name.as_str(context.syntax) == "Value")
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "retire_plain lost its Value type parameter",
        ));
    };
    let Some(value_type_id) = type_arguments.get(value_idx).copied().and_then(TypeId::new) else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "retire_plain requires a closed Value type argument",
        ));
    };
    if let Some(crate::body::ValueType::Record(element_id, _, _)) =
        context.lower_type(bootstrap_machine, value_type_id, type_arguments)?
        && record_requires_explicit_disposal(context, element_id, &mut Vec::new())
    {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "retire_plain cannot retire a linear or cleanup-bearing Value type without explicit extraction or teardown",
        ));
    }
    Ok(())
}

fn validate_core_resident_destroy_context(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    call_source: crate::SourceOrigin,
    machine_declaration: &syntax_trees::item::Machine,
    type_arguments: &[u32],
) -> Checked<()> {
    let type_parameters = context
        .syntax
        .items
        .type_parameters(machine_declaration.type_parameters);
    let Some(context_idx) = type_parameters
        .iter()
        .position(|param| param.name.as_str(context.syntax) == "Context")
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "destroy_take_raw declaration lost its Context type parameter",
        ));
    };
    let Some(context_type_id) = type_arguments
        .get(context_idx)
        .copied()
        .and_then(TypeId::new)
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "destroy_in_place requires a closed Context type argument",
        ));
    };
    let Some(lowered_context) =
        context.lower_type(bootstrap_machine, context_type_id, type_arguments)?
    else {
        // Unit `()` context has no writable escape channels.
        return Ok(());
    };
    let crate::body::ValueType::Record(root_id, _, _) = lowered_context else {
        // Scalar context has no mutable/write references.
        return Ok(());
    };
    let mut stack = vec![root_id];
    let mut visited = Vec::new();
    while let Some(structural_id) = stack.pop() {
        if visited.contains(&structural_id) {
            continue;
        }
        visited.push(structural_id);
        let Some(record) = context.records.get(structural_id) else {
            return Err(crate::reject(
                bootstrap_machine,
                call_source,
                "destroy_in_place Context structural type is missing a closed declaration",
            ));
        };
        if record.has_erased_lifetimes {
            return Err(crate::reject(
                bootstrap_machine,
                call_source,
                "destroy_in_place Context cannot carry lifetime-bearing handles or mutable views",
            ));
        }
        match &record.shape {
            crate::body::StorageShape::BorrowingOpaque { .. } => {
                return Err(crate::reject(
                    bootstrap_machine,
                    call_source,
                    "destroy_in_place Context cannot carry borrowing opaque handles",
                ));
            }
            crate::body::StorageShape::Reference { access, .. } => {
                if *access != terminal_psi::StructuralAccess::SharedBorrow {
                    return Err(crate::reject(
                        bootstrap_machine,
                        call_source,
                        "destroy_in_place Context cannot contain mutable or write references",
                    ));
                }
            }
            crate::body::StorageShape::ElementView { access, .. } => {
                if *access != Some(terminal_psi::StructuralAccess::SharedBorrow) {
                    return Err(crate::reject(
                        bootstrap_machine,
                        call_source,
                        "destroy_in_place Context cannot contain mutable slice views",
                    ));
                }
            }
            crate::body::StorageShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { access },
            ) => {
                if *access == Some(terminal_psi::StructuralAccess::MutableBorrow)
                    || *access == Some(terminal_psi::StructuralAccess::WriteOnlyBorrow)
                {
                    return Err(crate::reject(
                        bootstrap_machine,
                        call_source,
                        "destroy_in_place Context cannot contain writable byte views",
                    ));
                }
            }
            crate::body::StorageShape::Record(fields) => {
                for field in fields.iter() {
                    if let crate::body::ValueType::Record(child, _, _) = field.value_type {
                        stack.push(child);
                    }
                }
            }
            crate::body::StorageShape::Sum(cases) => {
                for case in cases.iter() {
                    for field in case.fields.iter() {
                        if let crate::body::ValueType::Record(child, _, _) = field.value_type {
                            stack.push(child);
                        }
                    }
                }
            }
            crate::body::StorageShape::FixedArray { element, .. } => {
                stack.push(*element);
            }
            crate::body::StorageShape::ByteSequence(_)
            | crate::body::StorageShape::Opaque
            | crate::body::StorageShape::AtomicCell(_, _)
            | crate::body::StorageShape::PrimitiveScalar { .. } => {}
        }
    }
    Ok(())
}

fn resolve_pinned_field_mut_field(
    context: &mut SideTableContext<'_>,
    bootstrap_machine: MachineId,
    call_source: crate::SourceOrigin,
    machine_declaration: &syntax_trees::item::Machine,
    type_arguments: &[u32],
    argument_handles: &[syntax_trees::expression::ExpressionHandle],
    spec_opt: Option<prepared_source::side_table::SpecId>,
) -> Checked<(
    semantic_vocabulary::StructuralTypeId,
    semantic_vocabulary::StructuralFieldId,
)> {
    let type_parameters = context
        .syntax
        .items
        .type_parameters(machine_declaration.type_parameters);
    let Some(value_idx) = type_parameters
        .iter()
        .position(|param| param.name.as_str(context.syntax) == "Value")
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut declaration lost its Value type parameter",
        ));
    };
    let Some(field_idx) = type_parameters
        .iter()
        .position(|param| param.name.as_str(context.syntax) == "Field")
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut declaration lost its Field type parameter",
        ));
    };
    let Some(value_type_id) = type_arguments.get(value_idx).copied().and_then(TypeId::new) else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut requires a closed Value type argument",
        ));
    };
    let Some(field_type_id) = type_arguments.get(field_idx).copied().and_then(TypeId::new) else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut requires a closed Field type argument",
        ));
    };
    let Some(crate::body::ValueType::Record(value_record_id, _, _)) =
        context.lower_type(bootstrap_machine, value_type_id, type_arguments)?
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut requires a structural record Value type",
        ));
    };
    let Some(expected_field_type) =
        context.lower_type(bootstrap_machine, field_type_id, type_arguments)?
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut requires a concrete non-unit Field type",
        ));
    };
    let value_owner_symbol = context
        .typed
        .type_pool
        .row(value_type_id)
        .filter(|row| {
            matches!(
                row.kind,
                typed_trees::side_table::TypeKind::Data
                    | typed_trees::side_table::TypeKind::GenericInstance
            )
        })
        .map(|row| row.data_first)
        .ok_or_else(|| {
            crate::reject(
                bootstrap_machine,
                call_source,
                "pinned_field_mut Value type has no nominal data declaration",
            )
        })?;
    let Some(Item::Data(value_data_def)) = context
        .item_for_symbol(value_owner_symbol)
        .map(|handle| context.syntax.items.item(handle))
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut Value type must name a data record",
        ));
    };
    let value_data_name = value_data_def.name.as_str(context.syntax).to_owned();
    let value_data_source = value_data_def.name.source_span().source_id;

    let Some(&field_arg) = argument_handles.get(1) else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut requires a compile-time `|reflect|::field(Owner::member)` argument",
        ));
    };
    let syntax_trees::expression::ExpressionNode::Call(reflect_call) =
        context.syntax.expressions.expression(field_arg)
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut field argument must be a compile-time `|reflect|::field(Owner::member)` call",
        ));
    };
    let reflect_callee_sym = context
        .effective_expression_symbol(spec_opt, reflect_call.callee)
        .or_else(|| {
            context
                .resolved
                .expression_symbol(context.dense_index, reflect_call.callee)
        });
    let is_reflect_field = reflect_callee_sym
        .and_then(|sym| context.item_for_symbol(sym.raw()))
        .is_some_and(|handle| {
            let Item::Machine(decl) = context.syntax.items.item(handle) else {
                return false;
            };
            decl.name.as_str(context.syntax) == "field"
                && context.sources.and_then(|sources| {
                    sources.bundled_core_file(decl.name.source_span().source_id)
                }) == Some(language_core::bundled_files::BundledFile::CoreReflect)
        });
    if !is_reflect_field {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut field argument must call `|reflect|::field(Owner::member)`",
        ));
    }
    let reflect_arguments = context
        .syntax
        .expressions
        .expression_handles(reflect_call.arguments);
    let [selector_expr] = reflect_arguments else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut `|reflect|::field(...)` expects one field selector",
        ));
    };
    let syntax_trees::expression::ExpressionNode::Name {
        members,
        application,
        ..
    } = context.syntax.expressions.expression(*selector_expr)
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut `|reflect|::field(...)` expects `Owner::member`",
        ));
    };
    let caller_source_id = context
        .syntax
        .expressions
        .source_span(*selector_expr)
        .source_id;
    let base: Vec<&str> = context
        .syntax
        .expressions
        .identifier_path_members(*members)
        .iter()
        .map(|seg| seg.as_str(context.syntax))
        .collect();
    let (selector_owner_source, rest) = if let [qualifier, tail @ ..] = base.as_slice()
        && let Some(alias) = semantic_vocabulary::SourceLocator::alias_component(qualifier)
    {
        let mut targets = context
            .resolved
            .file_alias_spellings
            .iter()
            .filter(|(importer, name, _)| *importer == caller_source_id && name.as_ref() == alias)
            .map(|(_, _, target)| *target);
        let Some(target) = targets.next() else {
            return Err(crate::reject(
                bootstrap_machine,
                call_source,
                "pinned_field_mut selector names an unknown module alias",
            ));
        };
        if targets.any(|other| other != target) {
            return Err(crate::reject(
                bootstrap_machine,
                call_source,
                "pinned_field_mut selector names an ambiguous module alias",
            ));
        }
        (target, tail)
    } else {
        (caller_source_id, base.as_slice())
    };
    let mut member_segments: Vec<&str> = Vec::new();
    let owner_name = match rest {
        [owner, members @ ..] => {
            member_segments.extend_from_slice(members);
            *owner
        }
        _ => {
            return Err(crate::reject(
                bootstrap_machine,
                call_source,
                "pinned_field_mut selector must name `Owner::member`",
            ));
        }
    };
    if let Some(app) = application {
        let mut next = app.member;
        while let Some(member) = context.syntax.expressions.static_member(next) {
            member_segments.extend(member.path.iter().map(|seg| seg.as_str(context.syntax)));
            next = member
                .application
                .as_ref()
                .map_or(Default::default(), |nested| nested.member);
        }
    }
    let [member_name] = member_segments.as_slice() else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut requires a direct record field selector `Owner::member`",
        ));
    };
    if owner_name != value_data_name || selector_owner_source != value_data_source {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut field selector owner does not match PinnedMut Value type",
        ));
    }
    let Some(record) = context.records.get(value_record_id) else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut lost its lowered Value record",
        ));
    };
    let crate::body::StorageShape::Record(fields) = &record.shape else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut requires a record Value type with named fields",
        ));
    };
    let Some(field) = fields
        .iter()
        .find(|field| field.identity.as_ref() == *member_name)
    else {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut selector does not name a runtime field of Value",
        ));
    };
    if field.value_type.erased() != expected_field_type.erased() {
        return Err(crate::reject(
            bootstrap_machine,
            call_source,
            "pinned_field_mut Field type argument does not match the selected field's type",
        ));
    }
    Ok((value_record_id, field.id))
}

pub(super) fn register_specialized_generic_boundary_machines(
    context: &mut SideTableContext<'_>,
    signatures: &arena::IdTable<MachineId, Signature>,
    bootstrap_machine: MachineId,
    root_items: &[ItemHandle],
    boundary_items: &[(u32, ItemHandle)],
    in_scope: impl Fn(source_text::SourceId) -> bool,
) -> Checked<()> {
    let mut generic_machines: Vec<(u32, ItemHandle, usize)> = Vec::new();
    for &(symbol_id, item_handle) in boundary_items {
        let Item::Machine(machine_decl) = context.syntax.items.item(item_handle) else {
            continue;
        };
        if !context.allow_external_chi_boundaries
            && is_standalone_mathematical_assumption(context, symbol_id, machine_decl)
        {
            continue;
        }
        if machine_decl.type_parameters.is_empty()
            || !in_scope(machine_decl.name.source_span().source_id)
        {
            continue;
        }
        if SymbolId::new(symbol_id)
            .and_then(|symbol| context.resolved.core_observation(symbol))
            .is_some_and(|operation| {
                !matches!(
                    operation,
                    symbol_resolved_trees::side_table::CoreObservation::Collection(_)
                )
            })
        {
            continue;
        }
        if machine_decl.boundary
            && super::super::structural_laws::recursive_result(context, machine_decl).is_some()
        {
            continue;
        }
        let total_parameters = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters)
            .len();
        if total_parameters == 0 {
            continue;
        }
        generic_machines.push((symbol_id, item_handle, total_parameters));
    }
    if generic_machines.is_empty() {
        return Ok(());
    }

    let mut callers = Vec::new();
    let mut live = vec![false; context.prepared.specialization_count()];
    for spec in context.machine_plans.iter().filter_map(|plan| plan.spec_id) {
        live[spec.zero_based_index()] = true;
    }
    if live.is_empty() {
        for (handle, node) in context.syntax.expressions.iter_expressions() {
            if matches!(node, syntax_trees::expression::ExpressionNode::Call(_))
                && let Some(slot) = context.dense_index.expression_slot(handle)
            {
                callers.push((slot, None));
            }
        }
    } else {
        use prepared_source::side_table::PreparedCallTarget;
        for site in &context.prepared.closed_calls {
            if !matches!(
                site.target,
                PreparedCallTarget::Boundary { .. } | PreparedCallTarget::Provider { .. }
            ) || live.get(site.caller_spec.zero_based_index()) != Some(&true)
            {
                continue;
            }
            let Some(caller) = context.prepared.specialization(site.caller_spec) else {
                continue;
            };
            if site.local_expression_index < caller.body_expression_count
                && let Some(slot) = caller
                    .body_expression_base
                    .checked_add(site.local_expression_index)
            {
                callers.push((slot, Some(site.caller_spec)));
            }
        }
        let mut keyed_callers: Vec<(
            u32,
            Option<(u64, usize)>,
            Option<prepared_source::side_table::SpecId>,
        )> = callers
            .drain(..)
            .map(|(slot, spec)| {
                let key = spec.map(|spec_id| {
                    (
                        context
                            .machine_for_spec(spec_id)
                            .map_or(u64::MAX, semantic_vocabulary::MachineId::get),
                        spec_id.zero_based_index(),
                    )
                });
                (slot, key, spec)
            })
            .collect();
        keyed_callers.sort_unstable_by_key(|&(slot, key, _)| (slot, key));
        callers.extend(
            keyed_callers
                .into_iter()
                .map(|(slot, _, spec)| (slot, spec)),
        );
    }

    let mut generic_machine_index: arena::FlatFnvMap<u32, usize> =
        arena::FlatFnvMap::with_capacity(generic_machines.len());
    for (slot, &(symbol_id, _, _)) in generic_machines.iter().enumerate() {
        if generic_machine_index.get(symbol_id).is_none() {
            generic_machine_index.insert(symbol_id, slot);
        }
    }
    let fnv_mix = |hash: &mut u64, value: u64| {
        *hash ^= value;
        *hash = hash.wrapping_mul(0x100000001b3);
    };
    let hash_source_name = |source_id: source_text::SourceId, name: &str| -> u64 {
        let mut h = 0xcbf29ce484222325u64;
        fnv_mix(&mut h, source_id.0 as u64);
        for &byte in name.as_bytes() {
            fnv_mix(&mut h, u64::from(byte));
        }
        h
    };
    let mut monomorphic_data_by_source_name: Option<
        arena::FlatFnvMap<u64, Vec<(source_text::SourceId, &str, Option<TypeId>)>>,
    > = None;
    let mut application_counts = vec![0usize; generic_machines.len()];
    // Lowered carriers erase domain qualifications on generic type arguments.
    // Canonicalize repeated syntax for the same `(carrier, domain)` pair so
    // matching call sites reuse one boundary specialization while distinct
    // domains on the same carrier remain distinct.
    let mut constrained_arg_refs: arena::FlatFnvMap<
        (u32, u32),
        syntax_trees::types::TypeReferenceHandle,
    > = arena::FlatFnvMap::new();
    let mut registered_specializations: Vec<(
        u32,
        Vec<u32>,
        Vec<u32>,
        Vec<syntax_trees::types::TypeReferenceHandle>,
        Vec<(usize, u64)>,
        Option<(
            semantic_vocabulary::StructuralTypeId,
            semantic_vocabulary::StructuralFieldId,
        )>,
        semantic_vocabulary::BoundaryMachineId,
    )> = Vec::new();
    let mut registered_spec_buckets: arena::FlatFnvMap<u64, Vec<usize>> = arena::FlatFnvMap::new();

    for sites in callers.chunk_by(|left_site, right_site| left_site.0 == right_site.0) {
        let call_slot = sites[0].0;
        let Some(call_handle) = context
            .dense_index
            .expressions
            .handle_at(call_slot as usize)
        else {
            continue;
        };
        if !in_scope(
            context
                .syntax
                .expressions
                .source_span(call_handle)
                .source_id,
        ) {
            continue;
        }
        let syntax_trees::expression::ExpressionNode::Call(call) =
            context.syntax.expressions.expression(call_handle)
        else {
            continue;
        };
        // Placed borrows lower directly to checked access views. They do not
        // call a placement primitive on external storage.
        if super::super::views::is_placed_borrow(context, bootstrap_machine, call)? {
            continue;
        }
        let call = call.clone();
        let call_target_symbol = context
            .typed
            .call_target_for_expression(call_slot)
            .or_else(|| {
                context
                    .resolved
                    .expression_symbol(context.dense_index, call_handle)
                    .map(SymbolId::raw)
            })
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        context
                            .resolved
                            .expression_symbol(context.dense_index, call.callee)
                            .map(SymbolId::raw)
                    })
                    .flatten()
            });
        let Some(target_symbol) = call_target_symbol else {
            continue;
        };
        let Some(&machine_slot) = generic_machine_index.get(target_symbol) else {
            continue;
        };
        let (symbol_id, item_handle, total_parameters) = generic_machines[machine_slot];
        let Item::Machine(machine_decl) = context.syntax.items.item(item_handle) else {
            continue;
        };
        let machine_decl = machine_decl.clone();
        let states = context.syntax.items.state_handles(machine_decl.states);
        let first_state_handle = states.first().copied();
        let parameter_handles: Vec<syntax_trees::item::StateParameterHandle> = first_state_handle
            .map(|handle| {
                context
                    .syntax
                    .items
                    .state_parameters(context.syntax.items.state(handle).parameters)
                    .to_vec()
            })
            .unwrap_or_default();
        let return_type_ref = first_state_handle
            .map(|handle| context.syntax.items.state(handle).return_type)
            .unwrap_or_else(syntax_trees::types::TypeReferenceHandle::invalid);
        let argument_handles: Vec<syntax_trees::expression::ExpressionHandle> = context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .to_vec();
        let machine_tparam_nodes = context
            .syntax
            .items
            .type_parameters(machine_decl.type_parameters);
        let machine_type_parameters: Vec<bool> = machine_tparam_nodes
            .iter()
            .map(|tp| matches!(tp.kind, syntax_trees::item::TypeParameterKind::Const { .. }))
            .collect();
        let machine_value_parameters: Vec<bool> = machine_tparam_nodes
            .iter()
            .map(|tp| matches!(tp.kind, syntax_trees::item::TypeParameterKind::Value { .. }))
            .collect();
        let machine_type_param_symbols: Vec<u32> = machine_tparam_nodes
            .iter()
            .map(|tp| {
                context
                    .resolved
                    .parameter_symbol(tp.name.source_span())
                    .map(SymbolId::raw)
                    .unwrap_or(0)
            })
            .collect();

        let explicit_static_arguments: Vec<syntax_trees::expression::StaticMachineArgument> =
            if !call.machine_arguments.is_empty() {
                call.machine_arguments.to_vec()
            } else if call.callee.is_valid()
                && let syntax_trees::expression::ExpressionNode::Name {
                    application: Some(app),
                    ..
                } = context.syntax.expressions.expression(call.callee)
            {
                app.arguments.to_vec()
            } else {
                Vec::new()
            };

        for &(_, spec_opt) in sites {
            let caller_spec_args: Vec<u32> = spec_opt
                .map(|spec_id| context.prepared.specialization_type_args(spec_id).to_vec())
                .unwrap_or_default();
            let caller_spec_arg_refs = context.spec_type_arg_refs_for(spec_opt);

            let mut type_args: Vec<u32> = vec![0; total_parameters];
            let mut type_arg_refs: Vec<syntax_trees::types::TypeReferenceHandle> =
                vec![syntax_trees::types::TypeReferenceHandle::invalid(); total_parameters];
            let mut const_overrides: Vec<(usize, u64)> = Vec::new();
            let mut satisfied_erased_const: Vec<bool> = vec![false; total_parameters];

            let caller_tparams_span = spec_opt
                .and_then(|spec_id| context.prepared.specs.get(spec_id.zero_based_index()))
                .and_then(|entry| context.machine_source_for_symbol(entry.declaration_symbol_id))
                .and_then(|source| context.machine_decl(source))
                .map(|decl| decl.type_parameters)
                .filter(|span| !span.is_empty());
            let caller_type_param_names: Vec<(String, bool)> = caller_tparams_span
                .map(|span| {
                    context
                        .syntax
                        .items
                        .type_parameters(span)
                        .iter()
                        .map(|tp| {
                            let is_const = matches!(
                                tp.kind,
                                syntax_trees::item::TypeParameterKind::Const { .. }
                            );
                            (tp.name.as_str(context.syntax).to_owned(), is_const)
                        })
                        .collect()
                })
                .unwrap_or_default();

            let decode_caller_const = |caller_raw: u32| -> Option<u64> {
                if let Some(const_id) =
                    prepared_source::side_table::decode_spec_const_value(caller_raw)
                {
                    match context.prepared.const_value(const_id) {
                        Some(prepared_source::side_table::PreparedConstValue::Uint(unsigned)) => {
                            Some(unsigned)
                        }
                        Some(prepared_source::side_table::PreparedConstValue::Int(signed))
                            if signed >= 0 =>
                        {
                            Some(signed as u64)
                        }
                        _ => None,
                    }
                } else if let Some(cid) = TypeId::new(caller_raw)
                    && let Some(crow) = context.typed.type_pool.row(cid)
                    && crow.kind == typed_trees::side_table::TypeKind::ConstInteger
                {
                    Some(u64::from(crow.data_second) | (u64::from(crow.data_third) << 32))
                } else if (caller_raw & 0x4000_0000) == 0 {
                    Some(u64::from(caller_raw))
                } else {
                    None
                }
            };

            // 1. Collect explicit static arguments (`Run::initialize_zeroed::<P, T>`).
            for (parameter_index, static_argument) in explicit_static_arguments.iter().enumerate() {
                if parameter_index >= total_parameters {
                    break;
                }
                if machine_value_parameters
                    .get(parameter_index)
                    .copied()
                    .unwrap_or(false)
                {
                    satisfied_erased_const[parameter_index] = true;
                    continue;
                }
                let is_const_parameter = machine_type_parameters
                    .get(parameter_index)
                    .copied()
                    .unwrap_or(false);
                // A forwarded enum constant denotes its selected case, not
                // the parameter symbol. Keep its prepared value (including
                // the case owner) for both signature and body lowering.
                if is_const_parameter
                    && let Some(parameters) = caller_tparams_span
                    && let Some(symbol) = context
                        .resolved
                        .static_argument_symbol(context.dense_index, static_argument)
                    && let Some(slot) = context.spec_index_in_params(
                        parameters,
                        symbol.raw(),
                        caller_spec_args.len(),
                    )
                    && let Some(&argument) = caller_spec_args.get(slot)
                    && let Some(id) = prepared_source::side_table::decode_spec_const_value(argument)
                    && matches!(
                        context.prepared.const_value(id),
                        Some(prepared_source::side_table::PreparedConstValue::NullaryCase { .. })
                    )
                {
                    type_args[parameter_index] = argument;
                    satisfied_erased_const[parameter_index] = true;
                    continue;
                }
                if let Some(lit) = &static_argument.const_literal
                    && let Some(const_value) = lit.value_u64()
                {
                    if let Some(const_ty) = find_interned_const_u64(context.typed, const_value) {
                        type_args[parameter_index] = const_ty;
                    }
                    const_overrides.push((parameter_index, const_value));
                    continue;
                }
                if static_argument.type_reference.is_valid()
                    && let Some(raw_ty) =
                        context.type_reference_type(static_argument.type_reference)
                {
                    if is_const_parameter
                        && let Some(row) = context.typed.type_pool.row(raw_ty)
                        && row.kind == typed_trees::side_table::TypeKind::GenericParam
                        && let Some(&caller_raw) = caller_spec_args.get(row.data_second as usize)
                        && let Some(const_value) = decode_caller_const(caller_raw)
                    {
                        if let Some(const_ty) = find_interned_const_u64(context.typed, const_value)
                        {
                            type_args[parameter_index] = const_ty;
                        }
                        const_overrides.push((parameter_index, const_value));
                        continue;
                    }
                    let concrete =
                        substitute_caller_generic_param(context.typed, raw_ty, &caller_spec_args);
                    if !matches!(
                        context.typed.type_pool.kind(concrete),
                        Some(typed_trees::side_table::TypeKind::GenericParam)
                    ) {
                        type_args[parameter_index] = concrete.raw();
                        if context.type_reference_has_constrained_descendant(
                            static_argument.type_reference,
                        ) {
                            type_arg_refs[parameter_index] = static_argument.type_reference;
                        } else if let Some(row) = context.typed.type_pool.row(raw_ty)
                            && row.kind == typed_trees::side_table::TypeKind::GenericParam
                            && let Some(&forwarded) =
                                caller_spec_arg_refs.get(row.data_second as usize)
                            && forwarded.is_valid()
                        {
                            type_arg_refs[parameter_index] = forwarded;
                        }
                        continue;
                    }
                }
                let argument_ident_name: Option<&str> = if static_argument.path.len() == 1 {
                    Some(static_argument.path[0].as_str(context.syntax))
                } else if static_argument.type_reference.is_valid()
                    && let syntax_trees::types::TypeReferenceNode::Named(name) = context
                        .syntax
                        .type_references
                        .type_reference(static_argument.type_reference)
                {
                    Some(name.as_str(context.syntax))
                } else {
                    None
                };
                if let Some(name) = argument_ident_name
                    && let Some(caller_idx) = caller_type_param_names
                        .iter()
                        .position(|(param_name, _)| param_name == name)
                    && let Some(&caller_raw) = caller_spec_args.get(caller_idx)
                {
                    if is_const_parameter {
                        if let Some(const_value) = decode_caller_const(caller_raw) {
                            if let Some(const_ty) =
                                find_interned_const_u64(context.typed, const_value)
                            {
                                type_args[parameter_index] = const_ty;
                            }
                            const_overrides.push((parameter_index, const_value));
                            continue;
                        }
                        if prepared_source::side_table::decode_spec_callable(caller_raw).is_some()
                            || (caller_raw & 0x4000_0000) != 0
                        {
                            type_args[parameter_index] = caller_raw;
                            satisfied_erased_const[parameter_index] = true;
                            continue;
                        }
                    } else if let Some(cid) = TypeId::new(caller_raw)
                        && !matches!(
                            context.typed.type_pool.kind(cid),
                            Some(typed_trees::side_table::TypeKind::GenericParam)
                        )
                    {
                        type_args[parameter_index] = cid.raw();
                        if let Some(&forwarded) = caller_spec_arg_refs.get(caller_idx)
                            && forwarded.is_valid()
                        {
                            type_arg_refs[parameter_index] = forwarded;
                        }
                        continue;
                    }
                }
                if !is_const_parameter
                    && static_argument.application.is_none()
                    && let Some(symbol) = context
                        .resolved
                        .static_argument_symbol(context.dense_index, static_argument)
                {
                    if let Some(concrete) =
                        context.typed.symbol_type(symbol.zero_based_index() as u32)
                        && !matches!(
                            context.typed.type_pool.kind(concrete),
                            Some(typed_trees::side_table::TypeKind::GenericParam)
                        )
                    {
                        type_args[parameter_index] = concrete.raw();
                        continue;
                    }
                    if let Some(handle) = context.item_for_symbol(symbol.raw())
                        && let Item::TypeAlias(alias) = context.syntax.items.item(handle)
                        && alias.type_parameters.is_empty()
                    {
                        let target = if alias.expansion.is_valid() {
                            alias.expansion
                        } else {
                            alias.authored_expansion
                        };
                        if let Some(concrete) = context.type_reference_type(target) {
                            type_args[parameter_index] = concrete.raw();
                            if context.type_reference_has_constrained_descendant(target) {
                                type_arg_refs[parameter_index] = target;
                            }
                            continue;
                        }
                    }
                }
                if !is_const_parameter && let [name] = static_argument.path.as_ref() {
                    let data_index = monomorphic_data_by_source_name.get_or_insert_with(|| {
                        let mut map: arena::FlatFnvMap<
                            u64,
                            Vec<(source_text::SourceId, &str, Option<TypeId>)>,
                        > = arena::FlatFnvMap::new();
                        for &handle in root_items {
                            let Item::Data(data) = context.syntax.items.item(handle) else {
                                continue;
                            };
                            if !data.type_parameters.is_empty() {
                                continue;
                            }
                            let Some(symbol) =
                                context.resolved.item_symbol(context.dense_index, handle)
                            else {
                                continue;
                            };
                            let Some(ty) =
                                context.typed.symbol_type(symbol.zero_based_index() as u32)
                            else {
                                continue;
                            };
                            let src_id = data.name.source_span().source_id;
                            let data_name = data.name.as_str(context.syntax);
                            let h = hash_source_name(src_id, data_name);
                            if let Some(bucket) = map.get_mut(h) {
                                if let Some(entry) = bucket
                                    .iter_mut()
                                    .find(|entry| entry.0 == src_id && entry.1 == data_name)
                                {
                                    entry.2 = None;
                                } else {
                                    bucket.push((src_id, data_name, Some(ty)));
                                }
                            } else {
                                map.insert(h, vec![(src_id, data_name, Some(ty))]);
                            }
                        }
                        map
                    });
                    let q_src = name.source_span().source_id;
                    let q_name = name.as_str(context.syntax);
                    let q_hash = hash_source_name(q_src, q_name);
                    if let Some(Some(concrete)) = data_index.get(q_hash).and_then(|bucket| {
                        bucket
                            .iter()
                            .find(|entry| entry.0 == q_src && entry.1 == q_name)
                            .map(|entry| entry.2)
                    }) {
                        type_args[parameter_index] = concrete.raw();
                        continue;
                    }
                    let mut aliases = context.local_alias_targets(name).filter_map(|target| {
                        let ty = context.type_reference_type(target)?;
                        Some((ty, target))
                    });
                    if let Some((concrete, target)) = aliases.next()
                        && aliases.next().is_none()
                    {
                        type_args[parameter_index] = concrete.raw();
                        if context.type_reference_has_constrained_descendant(target) {
                            type_arg_refs[parameter_index] = target;
                        }
                        continue;
                    }
                }
                if is_const_parameter
                    && let Some(symbol) = context
                        .resolved
                        .static_argument_symbol(context.dense_index, static_argument)
                    && let Some(argument) =
                        prepared_source::side_table::encode_spec_symbol(symbol.raw())
                {
                    type_args[parameter_index] = argument;
                    satisfied_erased_const[parameter_index] = true;
                }
            }

            // 2. Infer omitted type/const arguments from call actuals and expected result type.
            for (&param_handle, &actual_expr) in
                parameter_handles.iter().zip(argument_handles.iter())
            {
                let parameter = context.syntax.items.state_parameter(param_handle);
                let Some(param_ty) = context.type_reference_type(parameter.type_reference) else {
                    continue;
                };
                let Some(actual_ty) = context.effective_expression_type(spec_opt, actual_expr)
                else {
                    continue;
                };
                infer_generic_boundary_type_args(
                    context.typed,
                    &machine_type_param_symbols,
                    param_ty,
                    actual_ty,
                    &caller_spec_args,
                    &mut type_args,
                    &mut const_overrides,
                    0,
                );
                if explicit_static_arguments.len() < total_parameters
                    && context
                        .typed
                        .type_pool
                        .kind(unwrap_reference_type_id(context.typed, param_ty))
                        == Some(TypeKind::GenericInstance)
                    && let Some(reference) = boundary_argument_reference(context, actual_expr)
                {
                    infer_boundary_argument_refs(
                        context,
                        param_ty,
                        reference,
                        &machine_type_param_symbols,
                        explicit_static_arguments.len(),
                        &caller_spec_arg_refs,
                        &mut type_arg_refs,
                    );
                }
            }
            if return_type_ref.is_valid()
                && let Some(param_return_ty) = context.type_reference_type(return_type_ref)
                && let Some(actual_return_ty) =
                    context.effective_expression_type(spec_opt, call_handle)
            {
                infer_generic_boundary_type_args(
                    context.typed,
                    &machine_type_param_symbols,
                    param_return_ty,
                    actual_return_ty,
                    &caller_spec_args,
                    &mut type_args,
                    &mut const_overrides,
                    0,
                );
            }

            // Value parameters (`addr: address`, `length: u64`) are lowered as
            // erased runtime formals rather than compile-time specialization keys.
            for (parameter_index, &is_value_param) in machine_value_parameters.iter().enumerate() {
                if is_value_param {
                    type_args[parameter_index] = 0;
                    const_overrides.retain(|&(ci, _)| ci != parameter_index);
                    satisfied_erased_const[parameter_index] = true;
                }
            }

            // Fail closed: every generic parameter must be concretely resolved.
            let all_resolved = (0..total_parameters).all(|parameter_index| {
                type_args[parameter_index] != 0
                    || const_overrides.iter().any(|&(ci, _)| ci == parameter_index)
                    || satisfied_erased_const[parameter_index]
            });
            if !all_resolved {
                continue;
            }

            let intrinsic = SymbolId::new(symbol_id)
                .and_then(|symbol| context.resolved.sealed_boundary_intrinsic(symbol));
            let call_source =
                crate::SourceOrigin::of(context.syntax.expressions.source_span(call_handle));

            for (&carrier, reference) in type_args.iter().zip(type_arg_refs.iter_mut()) {
                if reference.is_valid()
                    && let syntax_trees::types::TypeReferenceNode::Constrained {
                        base_type,
                        constraints,
                    } = context.syntax.type_references.type_reference(*reference)
                    && !context.type_reference_has_constrained_descendant(*base_type)
                    && let [constraint] = context.syntax.type_references.constraints(*constraints)
                    && constraint.arguments.is_empty()
                    && let Some(domain) =
                        context
                            .resolved
                            .constraint_domain(context.dense_index, *reference, 0)
                {
                    if let Some(&canonical) = constrained_arg_refs.get((carrier, domain.raw())) {
                        *reference = canonical;
                    } else {
                        constrained_arg_refs.insert((carrier, domain.raw()), *reference);
                    }
                }
            }

            use symbol_resolved_trees::side_table::SealedBoundaryIntrinsic as Intrinsic;
            let pinned_field = if matches!(intrinsic, Some(Intrinsic::CoreResidentPinnedFieldMut)) {
                Some(resolve_pinned_field_mut_field(
                    context,
                    bootstrap_machine,
                    call_source,
                    &machine_decl,
                    &type_args,
                    &argument_handles,
                    spec_opt,
                )?)
            } else {
                None
            };

            let needs_caller_frame = !caller_spec_args.is_empty()
                && type_args.iter().any(|&raw_arg| {
                    TypeId::new(raw_arg)
                        .is_some_and(|ty| type_contains_generic_param(context.typed, ty))
                });
            let fallback_caller_arguments: Vec<u32> = if needs_caller_frame {
                caller_spec_args.clone()
            } else {
                Vec::new()
            };

            let mut spec_hash = 0xcbf29ce484222325u64;
            fnv_mix(&mut spec_hash, u64::from(symbol_id));
            fnv_mix(&mut spec_hash, type_args.len() as u64);
            for &arg in &type_args {
                fnv_mix(&mut spec_hash, u64::from(arg));
            }
            fnv_mix(&mut spec_hash, fallback_caller_arguments.len() as u64);
            for &arg in &fallback_caller_arguments {
                fnv_mix(&mut spec_hash, u64::from(arg));
            }
            fnv_mix(&mut spec_hash, type_arg_refs.len() as u64);
            for r in &type_arg_refs {
                fnv_mix(&mut spec_hash, u64::from(r.arena_index()));
                fnv_mix(&mut spec_hash, u64::from(r.generation()));
            }
            fnv_mix(&mut spec_hash, const_overrides.len() as u64);
            for &(idx, val) in &const_overrides {
                fnv_mix(&mut spec_hash, idx as u64);
                fnv_mix(&mut spec_hash, val);
            }
            if let Some((ty_id, field_id)) = pinned_field {
                fnv_mix(&mut spec_hash, ty_id.get());
                fnv_mix(&mut spec_hash, field_id.get());
            }
            let existing_boundary = registered_spec_buckets.get(spec_hash).and_then(|bucket| {
                bucket.iter().find_map(|&idx| {
                    let (
                        entry_sym,
                        entry_args,
                        entry_caller_args,
                        entry_refs,
                        entry_consts,
                        entry_field,
                        existing,
                    ) = &registered_specializations[idx];
                    (*entry_sym == symbol_id
                        && *entry_args == type_args
                        && *entry_caller_args == fallback_caller_arguments
                        && *entry_refs == type_arg_refs
                        && *entry_consts == const_overrides
                        && *entry_field == pinned_field)
                        .then_some(*existing)
                })
            });
            let boundary_id = if let Some(existing) = existing_boundary {
                existing
            } else {
                // Validate compiler-owned CoreResident custody soundness before publishing.
                if let Some(intrinsic_kind) = intrinsic {
                    match intrinsic_kind {
                        Intrinsic::CoreResidentBorrowShared
                        | Intrinsic::CoreResidentBorrowSlice => {
                            validate_core_resident_access(
                                context,
                                bootstrap_machine,
                                call_source,
                                &machine_decl,
                                &type_args,
                                "Mode",
                            )?;
                        }
                        Intrinsic::CoreResidentAdoptZeroed => {
                            validate_core_resident_access(
                                context,
                                bootstrap_machine,
                                call_source,
                                &machine_decl,
                                &type_args,
                                "Mode",
                            )?;
                            validate_core_resident_zero_valid_value(
                                context,
                                bootstrap_machine,
                                call_source,
                                &machine_decl,
                                &type_args,
                                true,
                            )?;
                        }
                        Intrinsic::CoreResidentZeroInitialize => {
                            validate_core_resident_zero_valid_value(
                                context,
                                bootstrap_machine,
                                call_source,
                                &machine_decl,
                                &type_args,
                                false,
                            )?;
                        }
                        Intrinsic::CoreResidentRetirePlain => {
                            validate_core_resident_access(
                                context,
                                bootstrap_machine,
                                call_source,
                                &machine_decl,
                                &type_args,
                                "Mode",
                            )?;
                            validate_core_resident_plain_value(
                                context,
                                bootstrap_machine,
                                call_source,
                                &machine_decl,
                                &type_args,
                            )?;
                        }
                        Intrinsic::CoreResidentRelocate => {
                            validate_core_resident_access(
                                context,
                                bootstrap_machine,
                                call_source,
                                &machine_decl,
                                &type_args,
                                "SrcAccess",
                            )?;
                        }
                        Intrinsic::CoreResidentDestroyTake => {
                            validate_core_resident_destroy_context(
                                context,
                                bootstrap_machine,
                                call_source,
                                &machine_decl,
                                &type_args,
                            )?;
                        }
                        Intrinsic::ActivationPrepare
                        | Intrinsic::ActivationStepFixed
                        | Intrinsic::ActivationStepFixedProgress
                        | Intrinsic::ActivationStepSplit
                        | Intrinsic::ActivationStepSplitProgress
                        | Intrinsic::ActivationPark
                        | Intrinsic::ActivationResume
                        | Intrinsic::ActivationParkShared
                        | Intrinsic::ActivationParkMutable
                        | Intrinsic::ActivationOpenLease
                        | Intrinsic::ActivationLeaseGet
                        | Intrinsic::ActivationLeaseGetMutable
                        | Intrinsic::ActivationResumeLease
                        | Intrinsic::LayoutTargetFacts
                        | Intrinsic::StaticInterruptInstall
                        | Intrinsic::StaticInterruptContext
                        | Intrinsic::StaticInterruptBeginCompletion
                        | Intrinsic::StaticInterruptFinishCompletion
                        | Intrinsic::StaticInterruptArrivalFrame
                        | Intrinsic::AccessView
                        | Intrinsic::AlphaConsoleReadByte
                        | Intrinsic::AlphaConsoleWriteByte
                        | Intrinsic::NumericPrimitive
                        | Intrinsic::ActivationTryClaim
                        | Intrinsic::ActivationClaimBytes
                        | Intrinsic::ActivationClaimRelease
                        | Intrinsic::NativeBorrowSharedAt
                        | Intrinsic::NativeBorrowMutableAt
                        | Intrinsic::NativeBorrowSharedSliceAt
                        | Intrinsic::NativeBorrowMutableSliceAt
                        | Intrinsic::NativeBorrowUpgrade
                        | Intrinsic::CoreResidentInitialize
                        | Intrinsic::CoreResidentInitializePinned
                        | Intrinsic::CoreResidentMoveOut
                        | Intrinsic::CoreResidentBorrowMut
                        | Intrinsic::CoreResidentBorrowPinnedMut
                        | Intrinsic::CoreResidentPinnedAsRef
                        | Intrinsic::CoreResidentPinnedFieldMut
                        | Intrinsic::CoreResidentStackBackingOpen
                        | Intrinsic::CoreResidentStackBackingClose
                        | Intrinsic::CoreResidentBorrowSliceMut
                        | Intrinsic::CoreEach(_) => {}
                    }
                }

                if needs_caller_frame {
                    context
                        .outer_spec_type_args
                        .push(&caller_spec_args, caller_tparams_span);
                }
                context.active_const_overrides = const_overrides.clone();
                let prev_arg_refs = std::mem::replace(
                    &mut context.active_spec_type_arg_refs,
                    type_arg_refs.clone(),
                );
                let first_state =
                    first_state_handle.map(|handle| context.syntax.items.state(handle).clone());
                context.last_boundary_delegation = None;
                let signature_result = lower_machine_signature(
                    context,
                    MachineSignatureRequest {
                        signatures: Some(signatures),
                        explicit_type_args: Some(&type_args),
                        ..MachineSignatureRequest::new(
                            bootstrap_machine,
                            symbol_id,
                            &machine_decl,
                            first_state.as_ref(),
                        )
                    },
                );
                context.active_spec_type_arg_refs = prev_arg_refs;
                context.active_const_overrides.clear();
                let mut signature = match signature_result {
                    Ok(sig) => sig,
                    Err(error) => {
                        if needs_caller_frame {
                            context.outer_spec_type_args.pop();
                        }
                        return Err(error);
                    }
                };
                if let Some(Intrinsic::CoreEach(each_op)) = intrinsic {
                    let each_result = validate_and_constrain_core_each(
                        context,
                        CoreEachCallSite {
                            bootstrap_machine,
                            call_source,
                            machine_decl: &machine_decl,
                            type_args: &type_args,
                            type_arg_refs: &type_arg_refs,
                            caller_spec_args: &caller_spec_args,
                            caller_tparams_span,
                            each_op,
                        },
                        &mut signature,
                    );
                    if let Err(error) = each_result {
                        if needs_caller_frame {
                            context.outer_spec_type_args.pop();
                        }
                        return Err(error);
                    }
                }
                if needs_caller_frame {
                    context.outer_spec_type_args.pop();
                }
                // Collection primitives use the instantiated signature for proof, but
                // their implementation is a place operation, never an external provider.
                if let Some(symbol_resolved_trees::side_table::CoreObservation::Collection(
                    primitive,
                )) = SymbolId::new(symbol_id)
                    .and_then(|symbol| context.resolved.core_observation(symbol))
                {
                    if !signature.membership_requires.is_empty()
                        || !signature.membership_ensures.is_empty()
                        || !signature.content_ensures.is_empty()
                        || !signature.termination_premises.is_empty()
                    {
                        return Err(crate::reject(
                            bootstrap_machine,
                            call_source,
                            "unsupported collection contract qualification",
                        ));
                    }
                    let scope = spec_opt.map_or(
                        super::super::context::BoundaryCallSiteScope::Unspecialized,
                        super::super::context::BoundaryCallSiteScope::Spec,
                    );
                    context.collection_contracts.push((
                        scope,
                        call_slot,
                        crate::body::CollectionContract {
                            primitive,
                            // A single terminal obligation must cover the entire bound.
                            // Restore the conjunction flattened by signature lowering.
                            requires: if signature.requires.len() > 1 {
                                std::sync::Arc::from([
                                    semantic_vocabulary::Proposition::Conjunction(
                                        signature.requires.to_vec(),
                                    ),
                                ])
                            } else {
                                signature.requires
                            },
                            ensures: signature.ensures,
                            extent: None,
                        },
                    ));
                    continue;
                }
                if matches!(signature.crashes, CrashCeiling::Inferred) {
                    signature.crashes = CrashCeiling::DeclaredNone;
                }
                let boundary_name = machine_decl.name.as_str(context.syntax).to_owned();
                let lifecycle_op = match intrinsic {
                    Some(Intrinsic::AccessView) => {
                        Some(terminal_psi::TerminalAccessLifecycleOperation::View)
                    }
                    _ => None,
                };
                let lifecycle_carriers = if let Some(operation) = lifecycle_op
                    && let Some(crate::body::ValueType::Record(profile_carrier, ..)) =
                        signature.parameters.last().copied()
                {
                    let profile_carrier =
                        match context.records.get(profile_carrier).map(|row| &row.shape) {
                            Some(crate::body::StorageShape::Reference { referent, .. }) => {
                                *referent
                            }
                            _ => profile_carrier,
                        };
                    if let Some(crate::body::ValueType::Record(extent_carrier, ..)) =
                        signature.parameters.first().copied()
                    {
                        let extent_carrier =
                            match context.records.get(extent_carrier).map(|row| &row.shape) {
                                Some(crate::body::StorageShape::Reference { referent, .. }) => {
                                    *referent
                                }
                                _ => extent_carrier,
                            };
                        let view_ref = type_arg_refs.first().copied().unwrap_or_default();
                        if matches!(type_args.len(), 2 | 3)
                            && let Some(view_ty_id) =
                                typed_trees::side_table::TypeId::new(type_args[0])
                            && let Some(crate::body::ValueType::Record(view_carrier, ..)) = context
                                .lower_type_for_reference(
                                    bootstrap_machine,
                                    view_ref,
                                    view_ty_id,
                                    &[],
                                )?
                        {
                            Some((
                                operation,
                                crate::read::access_views::ReadAccessLifecycleTarget::Resident {
                                    extent_carrier,
                                    schema: view_carrier,
                                },
                                profile_carrier,
                                vec![type_args[1]],
                            ))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                let boundary_id = context.allocate_boundary(
                    &boundary_name,
                    signature,
                    crate::declare::boundary_sources::BoundaryOrigin::Authored(
                        machine_decl.name.source_span(),
                    ),
                );
                let has_lifecycle_plan = lifecycle_carriers.is_some();
                if let Some((operation, target, profile_carrier, role_types)) = lifecycle_carriers
                    && !context
                        .access_lifecycles
                        .iter()
                        .any(|existing| existing.boundary == boundary_id)
                {
                    context.access_lifecycles.push(
                        crate::read::access_views::ReadAccessLifecycle {
                            boundary: boundary_id,
                            operation,
                            target,
                            profile_carrier,
                            role_types,
                        },
                    );
                }
                if let Some(state) = first_state.as_ref() {
                    let syntax = context.syntax;
                    let lifetime_inputs = boundary_result_lifetime_inputs(
                        syntax,
                        syntax.items.state_parameters(state.parameters),
                        state.return_type,
                    );
                    if let Some(boundary) = context.boundaries.rows.get_mut(boundary_id) {
                        boundary.result_lifetime_inputs = lifetime_inputs;
                    }
                }
                if let Some(intrinsic_kind) = intrinsic
                    && let Some(execution) =
                        checked_boundary_execution_from_intrinsic(intrinsic_kind, pinned_field)
                    && (has_lifecycle_plan || execution.placement_operation().is_none())
                    && let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
                {
                    boundary.execution = Some(execution);
                    if matches!(
                        execution,
                        terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall
                            | terminal_psi::CheckedBoundaryExecution::StaticInterruptBeginCompletion
                    ) {
                        // Static selections hold their applied member in the expression
                        // arena, which the product driver releases after Stage 05a.
                        // Retain the exact declaration handles before that handoff.
                        let requirements =
                            context
                                .syntax
                                .items
                                .type_parameters(machine_decl.type_parameters)
                                .iter()
                                .enumerate()
                                .filter_map(|(index, parameter)| {
                                    let syntax_trees::item::TypeParameterKind::Const {
                                        type_reference,
                                    } = parameter.kind
                                    else {
                                        return None;
                                    };
                                    Some((index, context.callback_requirement(type_reference)?))
                                })
                                .collect();
                        context
                            .interrupt_applications
                            .push(super::super::context::InterruptApplication {
                            install: execution
                                == terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall,
                            boundary: boundary_id,
                            arguments: type_args.clone().into_boxed_slice(),
                            requirements,
                        });
                    }
                    if matches!(
                        execution,
                        terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                    ) {
                        context.activation_applications.push((
                            boundary_id,
                            super::super::context::ActivationApplicationArgs::from_slice(
                                &type_args,
                            ),
                        ));
                    }
                }
                if let Some(boundary) = context.boundaries.rows.get_mut(boundary_id)
                    && matches!(boundary.signature.termination, Termination::Promised)
                {
                    boundary.envelope.termination =
                        terminal_psi::TerminalCallableTermination::Terminates {
                            premises: Vec::new(),
                        };
                }
                if let Some(evaluation) = context.last_boundary_delegation.take() {
                    context.delegated_boundaries.push(
                        super::super::contracts::DelegatedBoundaryRecord {
                            boundary_id,
                            evaluation,
                        },
                    );
                }
                // Keep the template owner and entry for access checks. Only the callable
                // distinguishes closed applications, in deterministic call-site order.
                // Repeated uses of an existing specialization reuse its boundary above.
                application_counts[machine_slot] += 1;
                let ordinal = application_counts[machine_slot];
                if ordinal > 1 {
                    let declaration = &mut context
                        .boundaries
                        .rows
                        .get_mut(boundary_id)
                        .expect("just allocated boundary")
                        .declaration;
                    declaration.callable =
                        std::sync::Arc::from(format!("{}#{ordinal}", declaration.callable));
                }
                let new_idx = registered_specializations.len();
                registered_specializations.push((
                    symbol_id,
                    type_args,
                    fallback_caller_arguments,
                    type_arg_refs,
                    const_overrides,
                    pinned_field,
                    boundary_id,
                ));
                if let Some(bucket) = registered_spec_buckets.get_mut(spec_hash) {
                    bucket.push(new_idx);
                } else {
                    registered_spec_buckets.insert(spec_hash, vec![new_idx]);
                }
                boundary_id
            };
            let call_site_scope = spec_opt.map_or(
                super::super::context::BoundaryCallSiteScope::Unspecialized,
                super::super::context::BoundaryCallSiteScope::Spec,
            );
            context.bind_call_site_boundary(call_site_scope, call_slot, boundary_id);
            // The installed handlers are static binders of the selected
            // provider's registrar. Never infer their owner from a name,
            // a matching signature or the order of provider declarations.
            if context.boundaries.rows.get(boundary_id).is_some_and(|row| {
                row.execution
                    == Some(terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall)
            }) && let Some(spec) = spec_opt
                && let Some(caller) = context.machine_for_spec(spec)
                && let Some(owner) = context
                    .machine_plan(caller)
                    .and_then(|plan| plan.synthetic_spec)
                && let Some(registrar) = context
                    .synthetic_conformance_specs
                    .get(owner)
                    .and_then(|provider| provider.boundary_id)
                && let Some(method) = context
                    .specialized_boundary_methods
                    .iter()
                    .find(|method| method.boundary_id == registrar)
            {
                let signature = method.requirement.signature;
                super::boundary_methods::ensure_callback_inbound_boundaries(
                    context,
                    bootstrap_machine,
                    signature,
                    super::boundary_methods::CallbackDestination::InstalledField,
                );
            }
        }
    }
    Ok(())
}

pub(in super::super) fn resolve_callback_bound_signature_handle(
    context: &SideTableContext<'_>,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<syntax_trees::item::StateSignatureHandle> {
    if !type_reference.is_valid() {
        return None;
    }
    match context
        .syntax
        .type_references
        .type_reference(type_reference)
    {
        syntax_trees::types::TypeReferenceNode::Callable { signature } => Some(*signature),
        syntax_trees::types::TypeReferenceNode::Named(_)
        | syntax_trees::types::TypeReferenceNode::Generic { .. }
        | syntax_trees::types::TypeReferenceNode::StaticSelection(_) => {
            let symbol = context
                .resolved
                .type_symbol(context.dense_index, type_reference)?;
            if let Some(requirement) = context.callback_requirement(type_reference) {
                return Some(requirement.signature);
            }
            let handle = context.item_for_symbol(symbol.raw())?;
            let target = match context.syntax.items.item(handle) {
                syntax_trees::item::Item::Data(data) => data.generic_instance?,
                syntax_trees::item::Item::TypeAlias(alias) if alias.expansion.is_valid() => {
                    alias.expansion
                }
                syntax_trees::item::Item::TypeAlias(alias) => alias.authored_expansion,
                _ => return None,
            };
            resolve_callback_bound_signature_handle(context, target)
        }
        _ => None,
    }
}

pub(in super::super) fn resolve_callback_bound_signature<'a>(
    context: &'a SideTableContext<'a>,
    type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<&'a syntax_trees::item::StateSignature> {
    resolve_callback_bound_signature_handle(context, type_reference)
        .map(|handle| context.syntax.items.state_signature(handle))
}

pub(super) fn service_display_name_in_context(
    context: &SideTableContext<'_>,
    service_id: semantic_vocabulary::ServiceId,
) -> String {
    context
        .service_keys
        .get((service_id.get() as usize).saturating_sub(1))
        .and_then(|key| match key {
            super::super::context::ServiceKey::Declaration(owner)
            | super::super::context::ServiceKey::Applied(owner, _) => {
                let item = context.item_for_symbol(owner.raw())?;
                match context.syntax.items.item(item) {
                    syntax_trees::item::Item::Trait(definition) => {
                        Some(definition.name.as_str(context.syntax).to_owned())
                    }
                    _ => None,
                }
            }
            super::super::context::ServiceKey::Intrinsic(service) => {
                Some(service.name().to_owned())
            }
            super::super::context::ServiceKey::Unresolved(_) => None,
        })
        .unwrap_or_else(|| format!("service#{}", service_id.get()))
}

// Verifies that each tagged static callback (`raw_arg & 0x4000_0000 != 0`) does
// not exceed its parameter's authored `reaches` bound; violations are recorded on
// `context.callback_bound_violations` so Stage 06 refuses them with full context.
pub(super) fn check_static_callback_reach_bounds(
    context: &mut SideTableContext<'_>,
    machine_id: MachineId,
    machine_declaration: &Machine,
    spec_type_arguments: &[u32],
) {
    if spec_type_arguments.is_empty() || machine_declaration.type_parameters.is_empty() {
        return;
    }
    let type_parameters: Vec<_> = context
        .syntax
        .items
        .type_parameters(machine_declaration.type_parameters)
        .to_vec();
    for (param, &raw_arg) in type_parameters.iter().zip(spec_type_arguments.iter()) {
        if (raw_arg & 0x4000_0000) == 0 {
            continue;
        }
        let syntax_trees::item::TypeParameterKind::Const { type_reference } = param.kind else {
            continue;
        };
        let Some(callback) = super::super::contracts::static_callback(context, raw_arg) else {
            continue;
        };
        let Some(bound_sig) = resolve_callback_bound_signature(context, type_reference) else {
            continue;
        };
        let bound_crashes =
            super::callback_dependencies::state_signature_crash_causes(context.syntax, bound_sig);
        let bound_terminates = bound_sig.terminates_guarantee;
        let bound_suspends = bound_sig.suspends;
        let bound_blocks = bound_sig.blocks;
        let has_authored_bound = !bound_sig.service_reaches.is_empty()
            || !bound_sig.service_reach_keyword_source_spans.is_empty();
        let bound_reaches = bound_sig.service_reaches;
        let callback_reaches = callback.service_reaches;
        let callback_terminates = callback.terminates_guarantee;
        let callback_suspends = callback.suspends;
        let callback_blocks = callback.blocks;
        let mut callback_crashes = [false, false];
        for contract in context
            .syntax
            .items
            .capability_contracts(callback.contracts)
        {
            if let syntax_trees::item::CapabilityContractKind::Crashes { cause, .. } = contract.kind
            {
                match cause {
                    syntax_trees::item::CrashCause::Trap => callback_crashes[0] = true,
                    syntax_trees::item::CrashCause::Abort => callback_crashes[1] = true,
                }
            }
        }
        if let Some(&first_state) = context.syntax.items.state_handles(callback.states).first() {
            let state = context.syntax.items.state(first_state);
            for contract in context.syntax.items.capability_contracts(state.contracts) {
                if let syntax_trees::item::CapabilityContractKind::Crashes { cause, .. } =
                    contract.kind
                {
                    match cause {
                        syntax_trees::item::CrashCause::Trap => callback_crashes[0] = true,
                        syntax_trees::item::CrashCause::Abort => callback_crashes[1] = true,
                    }
                }
            }
        }
        let mut violations: Vec<String> = Vec::new();
        if bound_terminates && !callback_terminates {
            violations.push(
                "selected callback omits `terminates`, and its requirement promises termination"
                    .to_owned(),
            );
        }
        if callback_suspends && !bound_suspends {
            violations.push(
                "selected callback operational contract exceeds its requirement bound: `suspends?`"
                    .to_owned(),
            );
        }
        if callback_blocks && !bound_blocks {
            violations.push(
                "selected callback operational contract exceeds its requirement bound: `blocks?`"
                    .to_owned(),
            );
        }
        let callback_name = callback.name.as_str(context.syntax);
        if bound_sig.type_parameters.is_empty() || !bound_sig.contracts.is_empty() {
            for (cause_index, cause_name) in [(0, "Trap"), (1, "Abort")] {
                if callback_crashes[cause_index] && !bound_crashes[cause_index] {
                    violations.push(format!(
                        "cannot prove the crash guarantee of `{callback_name}`: selected callback crash routes exceed its requirement bound: `crashes? {cause_name}`"
                    ));
                }
            }
        }
        if has_authored_bound && !callback_reaches.is_empty() {
            let upper = context.lower_service_reaches(bound_reaches);
            let actual = context.lower_service_reaches(callback_reaches);
            if let Some(&exceeding) = actual.iter().find(|service| !upper.contains(service)) {
                let service_name = service_display_name_in_context(context, exceeding);
                let limit = if upper.is_empty() {
                    "none".to_owned()
                } else {
                    upper
                        .iter()
                        .map(|&svc| service_display_name_in_context(context, svc))
                        .collect::<Vec<_>>()
                        .join(" + ")
                };
                violations.push(format!(
                    "a selected static callback exceeds its authored reach bound: it reaches `{service_name}` but the requirement permits `{limit}`"
                ));
            }
        }
        for statement in violations {
            if !context
                .callback_bound_violations
                .iter()
                .any(|(_, _, existing)| existing.as_ref() == statement.as_str())
            {
                context.callback_bound_violations.push((
                    machine_id,
                    Some(machine_declaration.name.source_span()),
                    std::sync::Arc::from(statement),
                ));
            }
        }
    }
}

/// Validates every `CoreEach` obligation type argument as a linear `[erased]`
/// structural record and synthesizes affine value-index equations connecting
/// indexed elements (`ElementObligation`) to `(base, stride, index)` on `Each`,
/// `EachAt`, `SparseEach`, and `SparseEachAt`.
#[derive(Clone, Copy)]
struct CoreEachCallSite<'a> {
    bootstrap_machine: MachineId,
    call_source: crate::SourceOrigin,
    machine_decl: &'a Machine,
    type_args: &'a [u32],
    type_arg_refs: &'a [TypeReferenceHandle],
    caller_spec_args: &'a [u32],
    caller_tparams_span: Option<arena::HandleSpan<syntax_trees::item::TypeParameter>>,
    each_op: language_core::sealed_intrinsics::CoreEachOperation,
}

fn validate_and_constrain_core_each(
    context: &mut SideTableContext<'_>,
    site: CoreEachCallSite<'_>,
    signature: &mut crate::body::Signature,
) -> Checked<()> {
    let CoreEachCallSite {
        bootstrap_machine,
        call_source,
        machine_decl,
        type_args,
        type_arg_refs,
        caller_spec_args,
        caller_tparams_span,
        each_op,
    } = site;
    use language_core::sealed_intrinsics::CoreEachOperation as Op;
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, ContentPlaceVersion, IntegerMathTerm, IntegerSign, PlaceId,
        Proposition, ScalarTerm, ScalarType, StructuralFieldId, StructuralTypeId, ValueId,
    };

    let type_parameters: Vec<_> = context
        .syntax
        .items
        .type_parameters(machine_decl.type_parameters)
        .to_vec();
    let find_param_slot = |param_name: &str| -> Option<usize> {
        type_parameters
            .iter()
            .position(|param| param.name.as_str(context.syntax) == param_name)
    };
    let lower_linear_erased_obligation = |context: &mut SideTableContext<'_>,
                                          param_name: &str|
     -> Checked<(
        StructuralTypeId,
        crate::body::Qualification,
    )> {
        let slot = find_param_slot(param_name).ok_or_else(|| {
            crate::reject(
                bootstrap_machine,
                call_source,
                "internal compiler error: CoreEach declaration is missing its obligation parameter",
            )
        })?;
        let type_id = type_args
            .get(slot)
            .copied()
            .and_then(TypeId::new)
            .ok_or_else(|| {
                crate::reject(
                    bootstrap_machine,
                    call_source,
                    "CoreEach obligation type argument is missing",
                )
            })?;
        let type_ref = type_arg_refs
            .get(slot)
            .copied()
            .unwrap_or_else(TypeReferenceHandle::invalid);
        let prev_tparams = context.active_type_parameters;
        context.active_type_parameters = caller_tparams_span;
        let lowered_result = if type_ref.is_valid() {
            context.lower_type_for_reference(bootstrap_machine, type_ref, type_id, caller_spec_args)
        } else {
            context.lower_type(bootstrap_machine, type_id, caller_spec_args)
        };
        context.active_type_parameters = prev_tparams;
        let lowered = lowered_result?;
        let Some(crate::body::ValueType::Record(record_id, qualification, _)) = lowered else {
            return Err(crate::reject(
                bootstrap_machine,
                call_source,
                "Each custody requires a linear `[erased]` data type as its obligation",
            ));
        };
        let Some(record) = context.records.get(record_id) else {
            return Err(crate::reject(
                bootstrap_machine,
                call_source,
                "Each custody obligation record is absent",
            ));
        };
        if record.multiplicity != terminal_psi::StructuralMultiplicity::Linear
            || !context.is_erased_structural_record(record_id)
        {
            return Err(crate::reject(
                bootstrap_machine,
                call_source,
                "Each custody requires a linear `[erased]` data type as its obligation",
            ));
        }
        Ok((record_id, qualification))
    };

    // Determine value-parameter ValueIds and ScalarTypes in declaration order.
    // Every `CoreEach` boundary has only structural explicit formals, followed by
    // its `TypeParameterKind::Value` binders as runtime scalar formals `ValueId(1)..`.
    let value_param_binding = |param_name: &str| -> Option<(ValueId, ScalarType)> {
        let mut scalar_ordinal = 0u64;
        for type_param in &type_parameters {
            if !matches!(
                type_param.kind,
                syntax_trees::item::TypeParameterKind::Value { .. }
            ) {
                continue;
            }
            scalar_ordinal += 1;
            if type_param.name.as_str(context.syntax) == param_name {
                let value_id = ValueId::new(scalar_ordinal)?;
                let formal_slot = signature
                    .parameters
                    .iter()
                    .enumerate()
                    .filter(|(_, value_type)| value_type.declared().is_some())
                    .nth((scalar_ordinal - 1) as usize)
                    .map(|(position, _)| position)?;
                let crate::body::ValueType::Scalar(scalar_type, _) =
                    signature.parameters.get(formal_slot).copied()?
                else {
                    return None;
                };
                return Some((value_id, scalar_type));
            }
        }
        None
    };

    match each_op {
        Op::EmptyQuantity
        | Op::RetireEmptyQuantity
        | Op::FromOneQuantity
        | Op::IntoOneQuantity
        | Op::SplitQuantity
        | Op::MergeQuantity
        | Op::Empty
        | Op::RetireEmpty
        | Op::Split
        | Op::Merge
        | Op::SparseEmpty
        | Op::SparseRetireEmpty
        | Op::SparseFromRange
        | Op::SparseIntoRange
        | Op::SparseMerge => {
            let _ = lower_linear_erased_obligation(context, "Obligation")?;
        }
        Op::ShiftLeft | Op::ShiftRight => {
            let (old_id, old_qual) = lower_linear_erased_obligation(context, "OldObligation")?;
            let (new_id, new_qual) = lower_linear_erased_obligation(context, "NewObligation")?;
            if old_id != new_id || old_qual != new_qual {
                return Err(crate::reject(
                    bootstrap_machine,
                    call_source,
                    "Each shift requires identical obligation carrier and domain qualifications",
                ));
            }
        }
        Op::FromOne
        | Op::IntoOne
        | Op::BorrowOne
        | Op::BorrowOneMut
        | Op::SparseFromOne
        | Op::SparseSplitOne
        | Op::SparseBorrowOne
        | Op::SparseBorrowOneMut => {
            let (base_id, base_qual) = lower_linear_erased_obligation(context, "BaseObligation")?;
            let (elem_id, elem_qual) =
                lower_linear_erased_obligation(context, "ElementObligation")?;
            if base_id != elem_id || base_qual != elem_qual {
                return Err(crate::reject(
                    bootstrap_machine,
                    call_source,
                    "Each element obligation must match the base obligation carrier and domain qualifications",
                ));
            }
            let Some(elem_record) = context.records.get(elem_id) else {
                return Err(crate::reject(
                    bootstrap_machine,
                    call_source,
                    "Each element obligation record is absent",
                ));
            };
            let value_index_fields: Vec<(StructuralFieldId, ScalarType)> = elem_record
                .erased
                .iter()
                .filter(|field| field.value_parameter.is_some())
                .map(|field| match field.value_type {
                    crate::body::ValueType::Scalar(scalar_type, ..) => Ok((field.id, scalar_type)),
                    crate::body::ValueType::Record(..) => Err(crate::reject(
                        bootstrap_machine,
                        call_source,
                        "Each element obligation value index must be a scalar integer or address",
                    )),
                })
                .collect::<Checked<Vec<_>>>()?;
            if value_index_fields.is_empty() {
                return Ok(());
            }
            if value_index_fields.len() > 2 {
                return Err(crate::reject(
                    bootstrap_machine,
                    call_source,
                    "Each indexed custody supports element obligations with at most two value indices (position and stride)",
                ));
            }
            let (
                Some((base_vid, base_scalar)),
                Some((stride_vid, stride_scalar)),
                Some((index_vid, index_scalar)),
            ) = (
                value_param_binding("base"),
                value_param_binding("stride"),
                value_param_binding("index"),
            )
            else {
                return Err(crate::reject(
                    bootstrap_machine,
                    call_source,
                    "internal compiler error: CoreEach indexed operation is missing base, stride, or index value parameter",
                ));
            };
            let (vi0_field, vi0_scalar) = value_index_fields[0];
            let ScalarType::Integer(vi0_int) = vi0_scalar else {
                return Err(crate::reject(
                    bootstrap_machine,
                    call_source,
                    "Each element obligation first value index must be an integer or address",
                ));
            };
            if vi0_scalar != base_scalar {
                return Err(crate::reject(
                    bootstrap_machine,
                    call_source,
                    "Each element obligation position index must match the custody base type (`u64` for Each, `address` for EachAt)",
                ));
            }
            let (target_place, mut path_prefix, push_to_requires) = match each_op {
                Op::FromOne | Op::SparseFromOne => (
                    PlaceId::new(1).expect("first structural formal place is 1"),
                    Vec::new(),
                    true,
                ),
                Op::IntoOne => {
                    let result_place = signature.structural_result_place().ok_or_else(|| {
                        crate::reject(
                            bootstrap_machine,
                            call_source,
                            "internal compiler error: into_one is missing its structural result place",
                        )
                    })?;
                    (result_place, Vec::new(), false)
                }
                Op::BorrowOne | Op::BorrowOneMut | Op::SparseBorrowOne | Op::SparseBorrowOneMut => {
                    let result_place = signature.structural_result_place().ok_or_else(|| {
                        crate::reject(
                            bootstrap_machine,
                            call_source,
                            "internal compiler error: borrow_one is missing its structural result place",
                        )
                    })?;
                    (
                        result_place,
                        vec![CanonicalStructuralPathSegment::Referent],
                        false,
                    )
                }
                Op::SparseSplitOne => {
                    let result_place = signature.structural_result_place().ok_or_else(|| {
                        crate::reject(
                            bootstrap_machine,
                            call_source,
                            "internal compiler error: sparse_split_one is missing its structural result place",
                        )
                    })?;
                    let Some(crate::body::ValueType::Record(split_record_id, ..)) =
                        signature.result
                    else {
                        return Err(crate::reject(
                            bootstrap_machine,
                            call_source,
                            "internal compiler error: sparse_split_one result is not a record",
                        ));
                    };
                    let element_field = context
                        .records
                        .get(split_record_id)
                        .and_then(|record| match &record.shape {
                            crate::body::StorageShape::Record(fields) => fields
                                .iter()
                                .find(|field| field.identity.as_ref() == "element")
                                .map(|field| field.id),
                            crate::body::StorageShape::Opaque
                            | crate::body::StorageShape::BorrowingOpaque { .. }
                            | crate::body::StorageShape::Sum(_)
                            | crate::body::StorageShape::ByteSequence(_)
                            | crate::body::StorageShape::Reference { .. }
                            | crate::body::StorageShape::ElementView { .. }
                            | crate::body::StorageShape::FixedArray { .. }
                            | crate::body::StorageShape::AtomicCell(..)
                            | crate::body::StorageShape::PrimitiveScalar { .. } => None,
                        })
                        .ok_or_else(|| {
                            crate::reject(
                                bootstrap_machine,
                                call_source,
                                "internal compiler error: SparseEachSplit is missing its `element` field",
                            )
                        })?;
                    (
                        result_place,
                        vec![CanonicalStructuralPathSegment::Field(element_field)],
                        false,
                    )
                }
                Op::EmptyQuantity
                | Op::RetireEmptyQuantity
                | Op::FromOneQuantity
                | Op::IntoOneQuantity
                | Op::SplitQuantity
                | Op::MergeQuantity
                | Op::Empty
                | Op::RetireEmpty
                | Op::Split
                | Op::Merge
                | Op::ShiftLeft
                | Op::ShiftRight
                | Op::SparseEmpty
                | Op::SparseRetireEmpty
                | Op::SparseFromRange
                | Op::SparseIntoRange
                | Op::SparseMerge => unreachable!(),
            };

            let mut vi0_path = path_prefix.clone();
            vi0_path.push(CanonicalStructuralPathSegment::Field(vi0_field));
            let vi0_field_term = ScalarTerm::IntegerField {
                version: ContentPlaceVersion::Current,
                root: target_place,
                path: vi0_path,
                scalar_type: vi0_int,
            };
            let embed_term = |term: ScalarTerm| -> Checked<IntegerMathTerm> {
                IntegerMathTerm::embed(term).ok_or_else(|| {
                    crate::reject(
                        bootstrap_machine,
                        call_source,
                        "internal compiler error: CoreEach position term is not an integer scalar",
                    )
                })
            };
            let position_clause = Proposition::IntegerMathEqual(
                embed_term(vi0_field_term.clone())?,
                IntegerMathTerm::Add(
                    Box::new(embed_term(ScalarTerm::value(base_vid, base_scalar))?),
                    Box::new(IntegerMathTerm::Multiply(
                        Box::new(embed_term(ScalarTerm::value(index_vid, index_scalar))?),
                        Box::new(embed_term(ScalarTerm::value(stride_vid, stride_scalar))?),
                    )),
                ),
            );
            let target_clauses = if push_to_requires {
                &mut signature.requires
            } else {
                &mut signature.ensures
            };
            let mut updated_clauses = target_clauses.to_vec();
            if !push_to_requires
                && let Some((element_base_vid, element_base_scalar)) =
                    value_param_binding("element_base")
                && element_base_scalar == vi0_scalar
            {
                updated_clauses.push(crate::canonical::equal(
                    vi0_field_term,
                    ScalarTerm::value(element_base_vid, element_base_scalar),
                    bootstrap_machine,
                )?);
            }
            updated_clauses.push(position_clause);

            if let Some(&(vi1_field, vi1_scalar)) = value_index_fields.get(1) {
                let ScalarType::Integer(vi1_int) = vi1_scalar else {
                    return Err(crate::reject(
                        bootstrap_machine,
                        call_source,
                        "Each element obligation second value index must be `u64` matching stride",
                    ));
                };
                if vi1_int.is_address()
                    || vi1_int.sign() != IntegerSign::Unsigned
                    || vi1_int.bits() != Some(64)
                {
                    return Err(crate::reject(
                        bootstrap_machine,
                        call_source,
                        "Each element obligation second value index must be `u64` matching stride",
                    ));
                }
                path_prefix.push(CanonicalStructuralPathSegment::Field(vi1_field));
                let stride_clause = crate::canonical::equal(
                    ScalarTerm::IntegerField {
                        version: ContentPlaceVersion::Current,
                        root: target_place,
                        path: path_prefix,
                        scalar_type: vi1_int,
                    },
                    ScalarTerm::value(stride_vid, stride_scalar),
                    bootstrap_machine,
                )?;
                updated_clauses.push(stride_clause);
            }
            *target_clauses = std::sync::Arc::from(updated_clauses);
        }
    }
    Ok(())
}
