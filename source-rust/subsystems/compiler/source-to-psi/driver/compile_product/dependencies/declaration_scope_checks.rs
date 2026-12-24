use super::super::Diagnostic;

pub(in super::super) fn validate_side_table_typed_member_scope(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    product_scope: Option<&declaration_scope::ProductDeclarationScope>,
    build_scope: Option<&declaration_scope::PackageDeclarationScope>,
) -> Result<(), Vec<Diagnostic>> {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::item::Item;
    use typed_trees::side_table::TypeKind;

    if product_scope.is_none() && build_scope.is_none() {
        return Ok(());
    }
    let mut data_owners: Vec<(u32, source_text::SourceId, &str)> = Vec::new();
    for &handle in typed.ast.root_item_handles() {
        let Item::Data(data_def) = typed.ast.root_item(handle) else {
            continue;
        };
        let Some(symbol) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
            continue;
        };
        data_owners.push((
            symbol.raw(),
            data_def.name.source_span().source_id,
            data_def.name.as_str(&typed.ast),
        ));
    }
    data_owners.sort_unstable_by_key(|entry| entry.0);

    for (_slot, handle) in typed.dense_index.expressions.handles() {
        let ExpressionNode::Member(member_handle) = typed.ast.expressions.expression(handle) else {
            continue;
        };
        let member = typed.ast.expressions.member(*member_handle);
        let Some(receiver_ty) = typed
            .dense_index
            .expression_slot(member.receiver)
            .and_then(|slot| typed.typed.expr_types.get_raw(slot))
            .and_then(typed_trees::side_table::TypeId::new)
        else {
            continue;
        };
        let carrier = typed.typed.type_pool.peel_references(receiver_ty);
        let Some(row) = typed.typed.type_pool.row(carrier) else {
            continue;
        };
        if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
            continue;
        }
        let Ok(index) = data_owners.binary_search_by_key(&row.data_first, |entry| entry.0) else {
            continue;
        };
        let (_, owner_source, owner_name) = data_owners[index];
        let span = member.member.source_span();
        let requester_source = span.source_id;
        if requester_source == owner_source {
            continue;
        }
        let Some(requester) = files.get(requester_source) else {
            continue;
        };
        let requester_pkg = requester.package_identity;
        let owner_pkg = files
            .get(owner_source)
            .and_then(|file| file.package_identity);
        let (Some(requester_pkg), Some(owner_pkg)) = (requester_pkg, owner_pkg) else {
            continue;
        };
        if requester_pkg == owner_pkg {
            continue;
        }
        let scope = match requester.dependency_scope {
            source_provenance::DependencyScope::Build => build_scope.or(product_scope),
            source_provenance::DependencyScope::Product => product_scope,
        };
        if let Some(scope) = scope
            && !scope.allows_declaration_selection(requester_pkg, owner_pkg)
        {
            let field_name = member.member.as_str(&typed.ast);
            return Err(vec![
                Diagnostic::error(format!(
                    "member `{owner_name}::{field_name}` belongs to another package without direct dependency authority"
                ))
                .with_source_span(span),
            ]);
        }
    }
    Ok(())
}

#[deny(clippy::wildcard_enum_match_arm)]
pub(in super::super) fn validate_side_table_declaration_scope(
    resolved: &symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    product_scope: Option<&declaration_scope::ProductDeclarationScope>,
    build_scope: Option<&declaration_scope::PackageDeclarationScope>,
) -> Result<(), Vec<Diagnostic>> {
    use syntax_trees::item::Item;
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};

    #[derive(Clone, Copy)]
    struct RootDeclInfo {
        owner_source: source_text::SourceId,
        item_handle: syntax_trees::item::ItemHandle,
        is_public: bool,
    }

    let root_handles = resolved.ast.root_item_handles();
    let mut max_raw: u32 = 0;
    let mut staged: Vec<(u32, RootDeclInfo)> = Vec::with_capacity(root_handles.len());
    for &handle in root_handles {
        let Some(symbol) = resolved
            .side_table
            .item_symbol(&resolved.dense_index, handle)
        else {
            continue;
        };
        let (owner_source, is_public) = match resolved.ast.root_item(handle) {
            Item::Machine(machine) => (machine.name.source_span().source_id, machine.is_public),
            Item::Trait(trait_def) => (trait_def.name.source_span().source_id, trait_def.is_public),
            Item::Data(data_def) => (data_def.name.source_span().source_id, data_def.is_public),
            Item::Const(const_def) => (const_def.name.source_span().source_id, const_def.is_public),
            Item::Domain(domain_def) => (
                domain_def.name.source_span().source_id,
                domain_def.is_public,
            ),
            Item::Conformance(conformance) => (
                conformance.trait_name.source_span().source_id,
                conformance.is_public,
            ),
            Item::TypeAlias(alias) => (alias.name.source_span().source_id, alias.is_public),
            Item::Capability(capability) => (capability.name.source_span().source_id, true),
            Item::Measure(measure) => {
                let Some(leaf) = resolved
                    .ast
                    .items
                    .identifier_path_members(measure.name)
                    .last()
                else {
                    continue;
                };
                (leaf.source_span().source_id, true)
            }
            Item::Package(_) | Item::Use(_) => continue,
        };
        let raw = symbol.raw();
        if raw > max_raw {
            max_raw = raw;
        }
        staged.push((
            raw,
            RootDeclInfo {
                owner_source,
                item_handle: handle,
                is_public,
            },
        ));
    }

    const DENSE_DECL_LIMIT: usize = 2_000_000;
    let use_dense = (max_raw as usize) < DENSE_DECL_LIMIT;
    let mut decl_dense: Vec<Option<RootDeclInfo>> = if use_dense {
        vec![None; max_raw as usize + 1]
    } else {
        Vec::new()
    };
    let mut decl_sparse: Vec<(u32, RootDeclInfo)> = Vec::new();
    if use_dense {
        for (raw, info) in staged {
            decl_dense[raw as usize] = Some(info);
        }
    } else {
        decl_sparse = staged;
        decl_sparse.sort_unstable_by_key(|entry| entry.0);
    }

    const DENSE_SOURCE_LIMIT: usize = 8192;
    let mut max_dense_source = 0usize;
    for file in files.files() {
        if file.source_id.0 < DENSE_SOURCE_LIMIT && file.source_id.0 >= max_dense_source {
            max_dense_source = file.source_id.0 + 1;
        }
    }
    let mut source_meta: Vec<
        Option<(
            Option<source_provenance::PackageKeyIdentity>,
            source_provenance::DependencyScope,
        )>,
    > = vec![None; max_dense_source];
    for file in files.files() {
        if file.source_id.0 < max_dense_source {
            source_meta[file.source_id.0] = Some((file.package_identity, file.dependency_scope));
        }
    }

    let lookup_decl = |target_raw: u32| -> Option<RootDeclInfo> {
        if use_dense {
            decl_dense.get(target_raw as usize).copied().flatten()
        } else {
            let index = decl_sparse
                .binary_search_by_key(&target_raw, |entry| entry.0)
                .ok()?;
            Some(decl_sparse[index].1)
        }
    };

    let lookup_source = |source_id: source_text::SourceId| {
        if source_id.0 < source_meta.len() {
            source_meta[source_id.0]
        } else {
            files
                .get(source_id)
                .map(|file| (file.package_identity, file.dependency_scope))
        }
    };

    let decl_name = |handle: syntax_trees::item::ItemHandle| -> &str {
        match resolved.ast.root_item(handle) {
            Item::Machine(machine) => machine.name.as_str(&resolved.ast),
            Item::Trait(trait_def) => trait_def.name.as_str(&resolved.ast),
            Item::Data(data_def) => data_def.name.as_str(&resolved.ast),
            Item::Const(const_def) => const_def.name.as_str(&resolved.ast),
            Item::Domain(domain_def) => domain_def.name.as_str(&resolved.ast),
            Item::Conformance(conformance) => conformance.trait_name.as_str(&resolved.ast),
            Item::TypeAlias(alias) => alias.name.as_str(&resolved.ast),
            Item::Capability(capability) => capability.name.as_str(&resolved.ast),
            Item::Measure(measure) => resolved
                .ast
                .items
                .identifier_path_members(measure.name)
                .last()
                .map_or("", |leaf| leaf.as_str(&resolved.ast)),
            Item::Package(_) | Item::Use(_) => "",
        }
    };

    let check_decl = |info: RootDeclInfo,
                      requester_source: source_text::SourceId,
                      span: source_text::SourceSpan|
     -> Result<(), Vec<Diagnostic>> {
        if requester_source == info.owner_source {
            return Ok(());
        }
        let Some((Some(requester_pkg), requester_scope)) = lookup_source(requester_source) else {
            return Ok(());
        };
        let Some((Some(owner_pkg), _)) = lookup_source(info.owner_source) else {
            return Ok(());
        };
        if requester_pkg == owner_pkg {
            return Ok(());
        }
        // A supplied library is visible to this Build. Rejoining the Build
        // with its Product does not promote that grant into the Product.
        let scope = match requester_scope {
            source_provenance::DependencyScope::Build => build_scope.or(product_scope),
            source_provenance::DependencyScope::Product => product_scope,
        };
        if let Some(scope) = scope
            && !scope.allows_declaration_selection(requester_pkg, owner_pkg)
        {
            let name = decl_name(info.item_handle);
            return Err(vec![
                Diagnostic::error(format!(
                    "selecting `{name}` from another package requires a direct dependency"
                ))
                .with_source_span(span),
            ]);
        }
        if !info.is_public {
            let name = decl_name(info.item_handle);
            return Err(vec![
                Diagnostic::error(format!("`{name}` is private to another package"))
                    .with_source_span(span),
            ]);
        }
        Ok(())
    };

    let expr_slots = resolved.side_table.expr_syms.as_slice();
    for (slot, handle) in resolved.dense_index.expressions.handles() {
        let target_raw = expr_slots[slot];
        if target_raw == 0 {
            continue;
        }
        let Some(info) = lookup_decl(target_raw) else {
            continue;
        };
        let span = resolved.ast.expressions.source_span(handle);
        check_decl(info, span.source_id, span)?;
    }

    let type_slots = resolved.side_table.type_syms.as_slice();
    for (slot, handle) in resolved.dense_index.type_references.handles() {
        let target_raw = type_slots[slot];
        match resolved.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Named(ident) => {
                if target_raw != 0
                    && let Some(info) = lookup_decl(target_raw)
                {
                    let span = ident.source_span();
                    check_decl(info, span.source_id, span)?;
                }
            }
            TypeReferenceNode::Generic { base_name, .. } => {
                if target_raw != 0
                    && let Some(info) = lookup_decl(target_raw)
                {
                    let span = base_name.source_span();
                    check_decl(info, span.source_id, span)?;
                }
            }
            TypeReferenceNode::StaticSelection(argument)
            | TypeReferenceNode::ConstructorCarrier(argument) => {
                if target_raw != 0
                    && let Some(info) = lookup_decl(target_raw)
                    && let Some(ident) = argument.path.last()
                {
                    let span = ident.source_span();
                    check_decl(info, span.source_id, span)?;
                }
            }
            TypeReferenceNode::FixedArray { length, .. } => match length {
                FixedArrayLength::ConstParameter(ident) | FixedArrayLength::ConstCall(ident) => {
                    if target_raw != 0
                        && let Some(info) = lookup_decl(target_raw)
                    {
                        let span = ident.source_span();
                        check_decl(info, span.source_id, span)?;
                    }
                }
                FixedArrayLength::Literal(_) | FixedArrayLength::Expression(_) => {}
            },
            TypeReferenceNode::Constrained { constraints, .. } => {
                let constraint_list = resolved.ast.type_references.constraints(*constraints);
                for (ordinal, constraint) in constraint_list.iter().enumerate() {
                    let target_raw = resolved
                        .side_table
                        .constraint_domain(&resolved.dense_index, handle, ordinal)
                        .map(|symbol| symbol.raw())
                        .or_else(|| {
                            (constraint_list.len() == 1 && target_raw != 0).then_some(target_raw)
                        });
                    if let Some(target_raw) = target_raw
                        && let Some(info) = lookup_decl(target_raw)
                    {
                        let span = constraint.name.source_span();
                        check_decl(info, span.source_id, span)?;
                    }
                }
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
    }

    Ok(())
}
