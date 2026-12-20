use super::root_selection::is_subject_root_file;
use super::{
    Diagnostic, ProductSourceInputs, SideTableChosenDefaultLayout, SideTablePreparedProduct,
    SideTableProviderSelection, SideTableProviderWork, settle_provider_work_from_side_tables,
};

pub(super) fn settle_compiled_product_provider_work(
    prepared: &SideTablePreparedProduct,
    product: &ProductSourceInputs<'_>,
    prepared_defaults: &[SideTableChosenDefaultLayout],
) -> Vec<(String, SideTableProviderWork)> {
    let mut required_slots: Vec<symbol_resolved_trees::side_table::SymbolId> = prepared
        .providers
        .iter()
        .chain(prepared.default_providers.iter())
        .map(|selection| selection.subject.symbol)
        .collect();
    required_slots.sort_unstable();
    required_slots.dedup();

    let mut targets: Vec<&str> = product
        .realization_targets
        .iter()
        .chain(product.calling_targets.iter())
        .copied()
        .collect();
    targets.sort_unstable();
    targets.dedup();

    targets
        .into_iter()
        .map(|target| {
            let work = settle_provider_work_from_side_tables(
                &required_slots,
                &[],
                &prepared.providers,
                &prepared.default_providers,
                prepared_defaults,
                target,
            );
            (target.to_owned(), work)
        })
        .collect()
}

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
        let Some(trait_def) = typed
            .ast
            .root_item_handles()
            .iter()
            .find_map(|&item_handle| {
                if typed.resolved.item_symbol(&typed.dense_index, item_handle) != Some(trait_sym) {
                    return None;
                }
                let syntax_trees::item::Item::Trait(trait_def) = typed.ast.root_item(item_handle)
                else {
                    return None;
                };
                trait_def.is_boundary.then_some(trait_def)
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
            target_name: String::new(),
            schema_name,
            schema_application: None,
            trait_symbol_id: trait_sym.raw(),
            provider_name,
            provider_application: None,
            conformance_symbol_id: conf_sym.raw(),
            subject_type_args: Vec::new(),
            subject_type_arg_domains: Vec::new(),
            provider_type_args: Vec::new(),
            provider_type_arg_refs: Vec::new(),
            package,
            custody,
            selected: false,
            trait_is_toolchain: false,
            exported: false,
            methods,
            member_overrides: Vec::new(),
        });
    }
    Ok(())
}

pub(super) fn side_table_provider_to_selection(
    selection: &SideTableProviderSelection,
    activation: Option<&source_admission::RetainedDeclaration>,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Option<provider_choice_inputs::ProviderSelection> {
    let activation = activation?;
    let origin =
        source_declarations::declaration_selection::BuildSelectionOrigin::from_retained_parts(
            activation.clone(),
            activation.clone(),
            activation.span(),
            None,
        )
        .ok()?;
    Some(provider_choice_inputs::ProviderSelection {
        target: selection.target,
        subject: provider_choice_inputs::ProviderSelectionSubject::BoundaryTrait(
            provider_choice_inputs::ProviderSelectionIdentity {
                symbol: symbols::SymbolHandle::from_parts(selection.subject.symbol.raw(), 1),
                application: provider_choice_inputs::ProviderApplicationId::default(),
                applied: false,
                application_identity: None,
                package,
                canonical_path: selection.subject.path.clone(),
                authored_path: selection.subject.path.clone(),
            },
        ),
        provider_type: provider_choice_inputs::ProviderSelectionIdentity {
            symbol: symbols::SymbolHandle::from_parts(selection.provider.symbol.raw(), 1),
            application: provider_choice_inputs::ProviderApplicationId::default(),
            applied: false,
            application_identity: None,
            package,
            canonical_path: selection.provider.path.clone(),
            authored_path: selection.provider.path.clone(),
        },
        record_constants: Vec::new(),
        composition_mode: selection.composition_mode,
        origin,
    })
}

pub(super) fn collect_supplied_provider_declarations(
    explicit: &[SideTableProviderSelection],
    defaults: &[SideTableProviderSelection],
) -> Vec<(Option<String>, crate::SuppliedProviderDeclaration)> {
    let mut rows = Vec::with_capacity(explicit.len() + defaults.len());
    for selection in explicit.iter().chain(defaults.iter()) {
        let target = selection
            .target
            .map(|target| target.canonical_name().to_owned());
        let declaration = crate::SuppliedProviderDeclaration {
            slot: symbols::SymbolHandle::from_parts(selection.subject.symbol.raw(), 1),
            slot_application: None,
            provider: symbols::SymbolHandle::from_parts(selection.provider.symbol.raw(), 1),
            provider_application: None,
        };
        if !rows.iter().any(|(existing_target, existing_decl)| {
            existing_target == &target && existing_decl == &declaration
        }) {
            rows.push((target, declaration));
        }
    }
    rows
}

pub(super) fn resolve_provider_application_type_args(
    typed: &mut symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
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
    let mut type_args = Vec::with_capacity(arg_handles.len());
    let mut type_arg_refs = Vec::with_capacity(arg_handles.len());
    let mut type_arg_domains = Vec::with_capacity(arg_handles.len());
    for &arg_handle in arg_handles {
        let Some(arg_op) = graph.operands.try_get(arg_handle) else {
            type_args.push(0);
            type_arg_refs.push(syntax_trees::types::TypeReferenceHandle::invalid());
            type_arg_domains.push(Vec::new());
            continue;
        };
        if arg_op.structural_type.is_valid() {
            let (ty_raw, ref_handle, domains) =
                resolve_provider_operand_type(typed, graph, arg_op.structural_type, 0);
            type_args.push(ty_raw);
            type_arg_refs.push(ref_handle);
            type_arg_domains.push(domains);
        } else if let Some(integer) = &arg_op.integer
            && let Some(value) = integer.value_u64()
        {
            type_args.push(typed.typed.type_pool.intern_const_u64(value).raw());
            type_arg_refs.push(syntax_trees::types::TypeReferenceHandle::invalid());
            type_arg_domains.push(Vec::new());
        } else {
            type_args.push(0);
            type_arg_refs.push(syntax_trees::types::TypeReferenceHandle::invalid());
            type_arg_domains.push(Vec::new());
        }
    }
    (type_args, type_arg_refs, type_arg_domains)
}

fn resolve_provider_operand_type(
    typed: &mut symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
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
                && let Some(target) = typed.ast.root_item_handles().iter().find_map(|&item| {
                    if typed.resolved.item_symbol(&typed.dense_index, item) != Some(symbol) {
                        return None;
                    }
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
            let builtin = match name_entry.text.as_str() {
                "bool" => Some(TypeId::BOOL),
                "byte" | "u8" => Some(TypeId::U8),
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
            let found = typed.ast.root_item_handles().iter().find_map(|&item| {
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
                    _ => None,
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
                for idx in 0..count {
                    if let Some(domain_sym) =
                        typed
                            .resolved
                            .constraint_domain(&typed.dense_index, alias_ref, idx)
                    {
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
            let mut resolved_args = Vec::with_capacity(arg_handles.len());
            for &child in arg_handles {
                let (child_raw, _, _) =
                    resolve_provider_operand_type(typed, graph, child, depth + 1);
                if child_raw == 0 {
                    return (0, invalid, Vec::new());
                }
                resolved_args.push(child_raw);
            }
            let target = typed.ast.root_item_handles().iter().find_map(|&item| {
                let sym = typed.resolved.item_symbol(&typed.dense_index, item)?;
                match typed.ast.root_item(item) {
                    Item::Data(data) if data.name.source_span() == decl_span => Some((sym, None)),
                    Item::TypeAlias(alias) if alias.name.source_span() == decl_span => {
                        Some((sym, Some(alias)))
                    }
                    _ => None,
                }
            });
            let Some((base_sym, alias_opt)) = target else {
                return (0, invalid, Vec::new());
            };
            if let Some(alias) = alias_opt {
                let params: Vec<String> = typed
                    .ast
                    .items
                    .type_parameters(alias.type_parameters)
                    .iter()
                    .map(|param| param.name.as_str(&typed.ast).to_owned())
                    .collect();
                let expanded = resolve_alias_expansion_type(
                    typed,
                    &params,
                    &resolved_args,
                    alias.expansion,
                    depth + 1,
                );
                return (expanded, invalid, Vec::new());
            }
            let ty = typed
                .typed
                .type_pool
                .intern_generic_instance(base_sym.raw(), &resolved_args);
            (ty.raw(), invalid, Vec::new())
        }
        ProductOperandType::CanonicalConst(value) => {
            if let Some(application_identity::const_value::DecodedCanonicalConstValue::Integer {
                value: integer,
                integer_type,
            }) = value.decode_encoding()
                && integer_type.name() == value.type_name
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
                resolve_provider_operand_type(typed, graph, *base, depth + 1);
            if let Some(constraint_nodes) = graph.constraints.span(*constraints) {
                for constraint in constraint_nodes {
                    let name_handle = match constraint {
                        crate::declaration_selection::product_operands::ProductOperandConstraint::Named(h)
                        | crate::declaration_selection::product_operands::ProductOperandConstraint::Domain { name: h, .. } => Some(*h),
                        crate::declaration_selection::product_operands::ProductOperandConstraint::Arithmetic(_)
                        | crate::declaration_selection::product_operands::ProductOperandConstraint::Invalid => None,
                    };
                    if let Some(h) = name_handle
                        && let Some(decl_span) = graph.names.try_get(h).and_then(|e| e.declaration)
                        && let Some(sym) = typed.ast.root_item_handles().iter().find_map(|&item| {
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
    param_names: &[String],
    param_args: &[u32],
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
            if let Some(index) = param_names.iter().position(|name| name == text)
                && let Some(&arg_raw) = param_args.get(index)
            {
                return arg_raw;
            }
            if let Some(sym) = typed.resolved.type_symbol(&typed.dense_index, reference)
                && let Some(expansion) = typed.ast.root_item_handles().iter().find_map(|&item| {
                    if typed.resolved.item_symbol(&typed.dense_index, item) != Some(sym) {
                        return None;
                    }
                    let Item::TypeAlias(alias) = typed.ast.root_item(item) else {
                        return None;
                    };
                    (alias.type_parameters.is_empty() && alias.expansion.is_valid())
                        .then_some(alias.expansion)
                })
            {
                return resolve_alias_expansion_type(typed, &[], &[], expansion, depth + 1);
            }
            typed
                .dense_index
                .type_reference_slot(reference)
                .and_then(|slot| typed.typed.type_reference_type(slot))
                .map_or(0, |ty| ty.raw())
        }
        TypeReferenceNode::Generic { arguments, .. } => {
            let arg_handles: Vec<_> = typed
                .ast
                .type_references
                .type_reference_handles(arguments)
                .to_vec();
            let mut resolved_args = Vec::with_capacity(arg_handles.len());
            for child in arg_handles {
                let child_raw =
                    resolve_alias_expansion_type(typed, param_names, param_args, child, depth + 1);
                if child_raw == 0 {
                    return 0;
                }
                resolved_args.push(child_raw);
            }
            let Some(base_sym) = typed.resolved.type_symbol(&typed.dense_index, reference) else {
                return 0;
            };
            let nested_alias = typed.ast.root_item_handles().iter().find_map(|&item| {
                if typed.resolved.item_symbol(&typed.dense_index, item) != Some(base_sym) {
                    return None;
                }
                let Item::TypeAlias(alias) = typed.ast.root_item(item) else {
                    return None;
                };
                let params: Vec<String> = typed
                    .ast
                    .items
                    .type_parameters(alias.type_parameters)
                    .iter()
                    .map(|param| param.name.as_str(&typed.ast).to_owned())
                    .collect();
                Some((params, alias.expansion))
            });
            if let Some((nested_params, nested_expansion)) = nested_alias {
                return resolve_alias_expansion_type(
                    typed,
                    &nested_params,
                    &resolved_args,
                    nested_expansion,
                    depth + 1,
                );
            }
            typed
                .typed
                .type_pool
                .intern_generic_instance(base_sym.raw(), &resolved_args)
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
