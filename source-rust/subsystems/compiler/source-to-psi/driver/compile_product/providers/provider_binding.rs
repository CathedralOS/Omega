use super::super::Diagnostic;
use super::super::package_selections::SelectionRootIndex;
use super::super::root_selection::is_subject_root_file;

pub(in crate::driver) fn collect_user_providers(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    review_all: bool,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    provider_conformance_symbols: &mut Vec<(u32, bool)>,
    prepared_provider_selections: &mut Vec<
        prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection,
    >,
) -> Result<(), Vec<Diagnostic>> {
    use prepared_typed_trees_to_lowered_program::side_table_lowering::{
        DeclaredBoundaryMethod, PreparedProviderSelection,
    };
    let mut boundary_trait_by_symbol: Option<
        arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle>,
    > = None;
    // Unselected monomorphic boundary-trait conformances in user product sources
    // must still be statically checked against their requirement contracts in Stage 06.
    for &handle in typed.ast.root_item_handles() {
        let syntax_trees::item::Item::Conformance(conformance) = typed.ast.root_item(handle) else {
            continue;
        };
        if !conformance.type_parameters.is_empty() {
            continue;
        }
        let source_id = conformance.trait_name.source_span().source_id;
        let is_user_product = files
            .get(source_id)
            .is_some_and(|file| is_subject_root_file(file, subject, review_all));
        if !is_user_product {
            continue;
        }
        let Some(conf_sym) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
            continue;
        };
        if provider_conformance_symbols
            .iter()
            .any(|&(symbol, _)| symbol == conf_sym.raw())
        {
            continue;
        }
        let Some(trait_sym) = typed.resolved.conformance_trait(conf_sym) else {
            continue;
        };
        let boundary_traits = boundary_trait_by_symbol.get_or_insert_with(|| {
            let mut map = arena::FlatFnvMap::new();
            for &item_handle in typed.ast.root_item_handles() {
                if let syntax_trees::item::Item::Trait(trait_def) = typed.ast.root_item(item_handle)
                    && trait_def.is_boundary
                    && let Some(sym) = typed.resolved.item_symbol(&typed.dense_index, item_handle)
                    && !map.contains_key(sym.raw())
                {
                    map.insert(sym.raw(), item_handle);
                }
            }
            map
        });
        let Some(trait_def) =
            boundary_traits
                .get(trait_sym.raw())
                .copied()
                .and_then(|item_handle| {
                    let syntax_trees::item::Item::Trait(trait_def) =
                        typed.ast.root_item(item_handle)
                    else {
                        return None;
                    };
                    Some(trait_def)
                })
        else {
            continue;
        };
        let methods = DeclaredBoundaryMethod::for_trait_with_parents(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            trait_sym,
            trait_def,
        )
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
        if methods.is_empty() {
            continue;
        }
        let schema_name = trait_def.name.as_str(&typed.ast).to_owned();
        let provider_name = conformance
            .alias
            .as_ref()
            .map(|alias| alias.as_str(&typed.ast))
            .unwrap_or(conformance.trait_name.as_str(&typed.ast))
            .to_owned();
        let package = files
            .get(source_id)
            .and_then(|file| file.package_identity)
            .or(subject);
        let custody = match package {
            Some(pkg) => semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(pkg),
            None => semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
        };
        provider_conformance_symbols.push((conf_sym.raw(), true));
        prepared_provider_selections.push(PreparedProviderSelection {
            composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
            target_name: std::sync::Arc::from(""),
            schema_name: std::sync::Arc::from(schema_name),
            schema_application: None,
            trait_symbol_id: trait_sym.raw(),
            provider_name: std::sync::Arc::from(provider_name),
            provider_application: None,
            conformance_symbol_id: conf_sym.raw(),
            subject_type_args: Vec::new(),
            subject_type_arg_domains: Vec::new(),
            provider_type_args: Vec::new(),
            provider_type_arg_refs: Vec::new(),
            package,
            custody,
            selected: false,
            physical_entry: None,
            exported: false,
            methods,
            member_overrides: Vec::new(),
        });
    }
    Ok(())
}

pub(in super::super) fn resolve_provider_application_type_args(
    typed: &mut symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    root_index: &SelectionRootIndex,
    graph: &crate::declaration_selection::product_operands::ProductStaticOperandGraph,
) -> (
    Vec<u32>,
    Vec<syntax_trees::types::TypeReferenceHandle>,
    Vec<Vec<u32>>,
) {
    let Some(root_op) = graph.operands.try_get(graph.root) else {
        return (Vec::new(), Vec::new(), Vec::new());
    };
    let Some(app) = graph.applications.try_get(root_op.application) else {
        return (Vec::new(), Vec::new(), Vec::new());
    };
    let Some(arg_handles) = graph.static_arguments.span(app.arguments) else {
        return (Vec::new(), Vec::new(), Vec::new());
    };
    let mut type_arguments = Vec::with_capacity(arg_handles.len());
    let mut type_arg_refs = Vec::with_capacity(arg_handles.len());
    let mut type_arg_domains = Vec::with_capacity(arg_handles.len());
    for &arg_handle in arg_handles {
        let Some(arg_op) = graph.operands.try_get(arg_handle) else {
            type_arguments.push(0);
            type_arg_refs.push(syntax_trees::types::TypeReferenceHandle::invalid());
            type_arg_domains.push(Vec::new());
            continue;
        };
        if arg_op.structural_type.is_valid() {
            if let Some(span) = arg_op.declaration
                && let Some(crate::declaration_selection::product_operands::ProductOperandType::CanonicalConst(value)) =
                    graph.types.try_get(arg_op.structural_type)
                && let Some(application_identity::const_value::DecodedCanonicalConstValue::Variant {
                    case_name, fields, type_name,
                }) = value.decode_encoding()
                && type_name == value.type_name && fields.is_empty()
                && let Some(item) = root_index.item_by_span(span)
                && let syntax_trees::item::Item::Data(data) = typed.ast.root_item(item)
                && let Some(owner) = typed.resolved.item_symbol(&typed.dense_index, item)
                && let Some(&(symbol, _, _)) = typed.resolved.all_variant_owners().iter().find(|&&(_, parent, ordinal)| {
                    parent == owner && matches!(typed.ast.items.data_members(data.members).get(ordinal as usize),
                        Some(syntax_trees::item::DataMember::Variant(case))
                            if case.payload.is_empty() && case.name.as_str(&typed.ast) == case_name.as_ref())
                })
            {
                type_arguments.push(typed.typed.type_pool.intern_data(symbol.raw()).raw());
                type_arg_refs.push(syntax_trees::types::TypeReferenceHandle::invalid());
                type_arg_domains.push(Vec::new());
                continue;
            }
            let (ty_raw, ref_handle, domains) =
                resolve_provider_operand_type(typed, root_index, graph, arg_op.structural_type, 0);
            type_arguments.push(ty_raw);
            type_arg_refs.push(ref_handle);
            type_arg_domains.push(domains);
        } else if let Some(integer) = &arg_op.integer
            && let Some(value) = integer.value_u64()
        {
            type_arguments.push(typed.typed.type_pool.intern_const_u64(value).raw());
            type_arg_refs.push(syntax_trees::types::TypeReferenceHandle::invalid());
            type_arg_domains.push(Vec::new());
        } else {
            type_arguments.push(0);
            type_arg_refs.push(syntax_trees::types::TypeReferenceHandle::invalid());
            type_arg_domains.push(Vec::new());
        }
    }
    (type_arguments, type_arg_refs, type_arg_domains)
}

fn resolve_provider_operand_type(
    typed: &mut symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    root_index: &SelectionRootIndex,
    graph: &crate::declaration_selection::product_operands::ProductStaticOperandGraph,
    handle: arena::Handle<crate::declaration_selection::product_operands::ProductOperandType>,
    depth: usize,
) -> (u32, syntax_trees::types::TypeReferenceHandle, Vec<u32>) {
    use crate::declaration_selection::product_operands::ProductOperandType;
    use syntax_trees::item::Item;
    use typed_trees::side_table::TypeId;
    let invalid = syntax_trees::types::TypeReferenceHandle::invalid();
    if depth > 32 {
        return (0, invalid, Vec::new());
    }
    let Some(node) = graph.types.try_get(handle) else {
        return (0, invalid, Vec::new());
    };
    let unwrap_alias_ref = |typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
                            mut reference: syntax_trees::types::TypeReferenceHandle|
     -> syntax_trees::types::TypeReferenceHandle {
        for _ in 0..8 {
            if !reference.is_valid() {
                break;
            }
            if let syntax_trees::types::TypeReferenceNode::Named(_) =
                typed.ast.type_references.type_reference(reference)
                && let Some(symbol) = typed.resolved.type_symbol(&typed.dense_index, reference)
                && let Some(target) = root_index.item_by_symbol(symbol).and_then(|item| {
                    let Item::TypeAlias(alias) = typed.ast.root_item(item) else {
                        return None;
                    };
                    (alias.type_parameters.is_empty() && alias.expansion.is_valid())
                        .then_some(alias.expansion)
                })
            {
                reference = target;
                continue;
            }
            break;
        }
        reference
    };
    match node {
        ProductOperandType::Unit => (TypeId::UNIT.raw(), invalid, Vec::new()),
        ProductOperandType::Named(name_handle) => {
            let Some(name_entry) = graph.names.try_get(*name_handle) else {
                return (0, invalid, Vec::new());
            };
            let builtin = match name_entry.text.as_ref() {
                name if let Some(digits) = name.strip_prefix("bool") => {
                    numerics::integer_carrier::positive_decimal_width(digits)
                        .and_then(|width| typed.typed.type_pool.intern_boolean(width.get()))
                }
                "u8" => Some(TypeId::U8),
                "u16" => Some(TypeId::U16),
                "u32" => Some(TypeId::U32),
                "u64" => Some(TypeId::U64),
                "i8" => Some(TypeId::I8),
                "i16" => Some(TypeId::I16),
                "i32" => Some(TypeId::I32),
                "i64" => Some(TypeId::I64),
                "f32" => Some(TypeId::F32),
                "f64" => Some(TypeId::F64),
                "address" => Some(TypeId::ADDRESS),
                _ => None,
            };
            if let Some(ty) = builtin {
                return (ty.raw(), invalid, Vec::new());
            }
            let Some(decl_span) = name_entry.declaration else {
                return (0, invalid, Vec::new());
            };
            let found = root_index.item_by_span(decl_span).and_then(|item| {
                let sym = typed.resolved.item_symbol(&typed.dense_index, item)?;
                match typed.ast.root_item(item) {
                    Item::Data(data) if data.name.source_span() == decl_span => {
                        Some((sym, invalid))
                    }
                    Item::TypeAlias(alias) if alias.name.source_span() == decl_span => {
                        let target =
                            if alias.type_parameters.is_empty() && alias.expansion.is_valid() {
                                unwrap_alias_ref(typed, alias.expansion)
                            } else {
                                invalid
                            };
                        Some((sym, target))
                    }
                    Item::Capability(_)
                    | Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Data(_)
                    | Item::Domain(_)
                    | Item::Machine(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Trait(_)
                    | Item::TypeAlias(_)
                    | Item::Use(_) => None,
                }
            });
            let Some((sym, alias_ref)) = found else {
                return (0, invalid, Vec::new());
            };
            let ty_raw = typed
                .typed
                .symbol_type(sym.zero_based_index() as u32)
                .map_or(0, |ty| ty.raw());
            let mut domains = Vec::new();
            if alias_ref.is_valid()
                && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                    typed.ast.type_references.type_reference(alias_ref)
            {
                let count = typed.ast.type_references.constraints(*constraints).len();
                for constraint_index in 0..count {
                    if let Some(domain_sym) = typed.resolved.constraint_domain(
                        &typed.dense_index,
                        alias_ref,
                        constraint_index,
                    ) {
                        domains.push(domain_sym.raw());
                    }
                }
                domains.sort_unstable();
                domains.dedup();
            }
            (ty_raw, alias_ref, domains)
        }
        ProductOperandType::Generic {
            name, arguments, ..
        } => {
            let Some(name_entry) = graph.names.try_get(*name) else {
                return (0, invalid, Vec::new());
            };
            let Some(decl_span) = name_entry.declaration else {
                return (0, invalid, Vec::new());
            };
            let Some(arg_handles) = graph.type_arguments.span(*arguments) else {
                return (0, invalid, Vec::new());
            };
            let mut resolved_arguments = Vec::with_capacity(arg_handles.len());
            for &child in arg_handles {
                let (child_raw, _, _) =
                    resolve_provider_operand_type(typed, root_index, graph, child, depth + 1);
                if child_raw == 0 {
                    return (0, invalid, Vec::new());
                }
                resolved_arguments.push(child_raw);
            }
            let target = root_index.item_by_span(decl_span).and_then(|item| {
                let sym = typed.resolved.item_symbol(&typed.dense_index, item)?;
                match typed.ast.root_item(item) {
                    Item::Data(data) if data.name.source_span() == decl_span => Some((sym, None)),
                    Item::TypeAlias(alias) if alias.name.source_span() == decl_span => {
                        Some((sym, Some(alias)))
                    }
                    Item::Capability(_)
                    | Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Data(_)
                    | Item::Domain(_)
                    | Item::Machine(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Trait(_)
                    | Item::TypeAlias(_)
                    | Item::Use(_) => None,
                }
            });
            let Some((base_sym, alias_opt)) = target else {
                return (0, invalid, Vec::new());
            };
            if let Some(alias) = alias_opt {
                let parameters: Vec<String> = typed
                    .ast
                    .items
                    .type_parameters(alias.type_parameters)
                    .iter()
                    .map(|param| param.name.as_str(&typed.ast).to_owned())
                    .collect();
                let expanded = resolve_alias_expansion_type(
                    typed,
                    root_index,
                    &parameters,
                    &resolved_arguments,
                    alias.expansion,
                    depth + 1,
                );
                return (expanded, invalid, Vec::new());
            }
            let ty = typed
                .typed
                .type_pool
                .intern_generic_instance(base_sym.raw(), &resolved_arguments);
            (ty.raw(), invalid, Vec::new())
        }
        ProductOperandType::CanonicalConst(value) => {
            if let Some(application_identity::const_value::DecodedCanonicalConstValue::Integer {
                value: integer,
                integer_type,
            }) = value.decode_encoding()
                && integer_type.name() == *value.type_name
                && let Some(parsed) = integer.to_u64()
            {
                (
                    typed.typed.type_pool.intern_const_u64(parsed).raw(),
                    invalid,
                    Vec::new(),
                )
            } else {
                (0, invalid, Vec::new())
            }
        }
        ProductOperandType::Constrained { base, constraints } => {
            let (base_raw, base_ref, mut domains) =
                resolve_provider_operand_type(typed, root_index, graph, *base, depth + 1);
            if let Some(constraint_nodes) = graph.constraints.span(*constraints) {
                for constraint in constraint_nodes {
                    let name_handle = match constraint {
                        crate::declaration_selection::product_operands::ProductOperandConstraint::Named(name_handle)
                        | crate::declaration_selection::product_operands::ProductOperandConstraint::Domain { name: name_handle, .. } => Some(*name_handle),
                        crate::declaration_selection::product_operands::ProductOperandConstraint::Arithmetic(_)
                        | crate::declaration_selection::product_operands::ProductOperandConstraint::Invalid => None,
                    };
                    if let Some(name_handle) = name_handle
                        && let Some(decl_span) = graph
                            .names
                            .try_get(name_handle)
                            .and_then(|entry| entry.declaration)
                        && let Some(sym) = root_index.item_by_span(decl_span).and_then(|item| {
                            let Item::Domain(domain) = typed.ast.root_item(item) else {
                                return None;
                            };
                            (domain.name.source_span() == decl_span)
                                .then(|| typed.resolved.item_symbol(&typed.dense_index, item))
                                .flatten()
                        })
                    {
                        domains.push(sym.raw());
                    }
                }
            }
            domains.sort_unstable();
            domains.dedup();
            (base_raw, base_ref, domains)
        }
        ProductOperandType::Invalid
        | ProductOperandType::Reference { .. }
        | ProductOperandType::Array { .. }
        | ProductOperandType::Slice(_)
        | ProductOperandType::Dynamic { .. }
        | ProductOperandType::ConstExpression(_) => (0, invalid, Vec::new()),
    }
}

fn resolve_alias_expansion_type(
    typed: &mut symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    root_index: &SelectionRootIndex,
    parameter_names: &[String],
    parameter_arguments: &[u32],
    reference: syntax_trees::types::TypeReferenceHandle,
    depth: usize,
) -> u32 {
    use syntax_trees::item::Item;
    use syntax_trees::types::TypeReferenceNode;
    use typed_trees::side_table::TypeId;
    if depth > 32 || !reference.is_valid() {
        return 0;
    }
    let node = typed.ast.type_references.type_reference(reference).clone();
    match node {
        TypeReferenceNode::Unit => TypeId::UNIT.raw(),
        TypeReferenceNode::Named(ident) => {
            let text = ident.as_str(&typed.ast);
            if let Some(index) = parameter_names.iter().position(|name| name == text)
                && let Some(&arg_raw) = parameter_arguments.get(index)
            {
                return arg_raw;
            }
            if let Some(sym) = typed.resolved.type_symbol(&typed.dense_index, reference)
                && let Some(expansion) = root_index.item_by_symbol(sym).and_then(|item| {
                    let Item::TypeAlias(alias) = typed.ast.root_item(item) else {
                        return None;
                    };
                    (alias.type_parameters.is_empty() && alias.expansion.is_valid())
                        .then_some(alias.expansion)
                })
            {
                return resolve_alias_expansion_type(
                    typed,
                    root_index,
                    &[],
                    &[],
                    expansion,
                    depth + 1,
                );
            }
            typed
                .dense_index
                .type_reference_slot(reference)
                .and_then(|slot| typed.typed.type_reference_type(slot))
                .map_or(0, |ty| ty.raw())
        }
        TypeReferenceNode::Generic { arguments, .. } => {
            let argument_handles: Vec<_> = typed
                .ast
                .type_references
                .type_reference_handles(arguments)
                .to_vec();
            let mut resolved_arguments = Vec::with_capacity(argument_handles.len());
            for child in argument_handles {
                let child_raw = resolve_alias_expansion_type(
                    typed,
                    root_index,
                    parameter_names,
                    parameter_arguments,
                    child,
                    depth + 1,
                );
                if child_raw == 0 {
                    return 0;
                }
                resolved_arguments.push(child_raw);
            }
            let Some(base_sym) = typed.resolved.type_symbol(&typed.dense_index, reference) else {
                return 0;
            };
            let nested_alias = root_index.item_by_symbol(base_sym).and_then(|item| {
                let Item::TypeAlias(alias) = typed.ast.root_item(item) else {
                    return None;
                };
                let parameters: Vec<String> = typed
                    .ast
                    .items
                    .type_parameters(alias.type_parameters)
                    .iter()
                    .map(|param| param.name.as_str(&typed.ast).to_owned())
                    .collect();
                Some((parameters, alias.expansion))
            });
            if let Some((nested_params, nested_expansion)) = nested_alias {
                return resolve_alias_expansion_type(
                    typed,
                    root_index,
                    &nested_params,
                    &resolved_arguments,
                    nested_expansion,
                    depth + 1,
                );
            }
            typed
                .typed
                .type_pool
                .intern_generic_instance(base_sym.raw(), &resolved_arguments)
                .raw()
        }
        TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstExpression(_) => typed
            .dense_index
            .type_reference_slot(reference)
            .and_then(|slot| typed.typed.type_reference_type(slot))
            .map_or(0, |ty| ty.raw()),
    }
}
