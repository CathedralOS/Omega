use super::Diagnostic;

pub(super) fn validate_side_table_typed_member_scope(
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
pub(super) fn validate_side_table_declaration_scope(
    resolved: &symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    product_scope: Option<&declaration_scope::ProductDeclarationScope>,
    build_scope: Option<&declaration_scope::PackageDeclarationScope>,
) -> Result<(), Vec<Diagnostic>> {
    use syntax_trees::item::Item;
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};

    let mut declarations: Vec<(u32, source_text::SourceId, bool, &str)> = Vec::new();
    for &handle in resolved.ast.root_item_handles() {
        let Some(symbol) = resolved
            .side_table
            .item_symbol(&resolved.dense_index, handle)
        else {
            continue;
        };
        let (decl_source, is_public, name) = match resolved.ast.root_item(handle) {
            Item::Machine(machine) => (
                machine.name.source_span().source_id,
                machine.is_public,
                machine.name.as_str(&resolved.ast),
            ),
            Item::Trait(trait_def) => (
                trait_def.name.source_span().source_id,
                trait_def.is_public,
                trait_def.name.as_str(&resolved.ast),
            ),
            Item::Data(data_def) => (
                data_def.name.source_span().source_id,
                data_def.is_public,
                data_def.name.as_str(&resolved.ast),
            ),
            Item::Const(const_def) => (
                const_def.name.source_span().source_id,
                const_def.is_public,
                const_def.name.as_str(&resolved.ast),
            ),
            Item::Domain(domain_def) => (
                domain_def.name.source_span().source_id,
                domain_def.is_public,
                domain_def.name.as_str(&resolved.ast),
            ),
            Item::Conformance(conformance) => (
                conformance.trait_name.source_span().source_id,
                conformance.is_public,
                conformance.trait_name.as_str(&resolved.ast),
            ),
            Item::TypeAlias(alias) => (
                alias.name.source_span().source_id,
                alias.is_public,
                alias.name.as_str(&resolved.ast),
            ),
            Item::Capability(capability) => (
                capability.name.source_span().source_id,
                true,
                capability.name.as_str(&resolved.ast),
            ),
            Item::Measure(measure) => {
                let Some(leaf) = resolved
                    .ast
                    .items
                    .identifier_path_members(measure.name)
                    .last()
                else {
                    continue;
                };
                (
                    leaf.source_span().source_id,
                    true,
                    leaf.as_str(&resolved.ast),
                )
            }
            Item::Package(_) | Item::Use(_) => continue,
        };
        declarations.push((symbol.raw(), decl_source, is_public, name));
    }
    declarations.sort_unstable_by_key(|entry| entry.0);

    let check_reference = |requester_source: source_text::SourceId,
                           target_raw: u32,
                           span: source_text::SourceSpan|
     -> Result<(), Vec<Diagnostic>> {
        let Ok(index) = declarations.binary_search_by_key(&target_raw, |entry| entry.0) else {
            return Ok(());
        };
        let (_, owner_source, is_public, name) = declarations[index];
        if requester_source == owner_source {
            return Ok(());
        }
        let Some(requester) = files.get(requester_source) else {
            return Ok(());
        };
        let requester_pkg = requester.package_identity;
        let owner_pkg = files
            .get(owner_source)
            .and_then(|file| file.package_identity);
        let (Some(requester_pkg), Some(owner_pkg)) = (requester_pkg, owner_pkg) else {
            return Ok(());
        };
        if requester_pkg == owner_pkg {
            return Ok(());
        }
        // A supplied library is visible to this Build. Rejoining the Build
        // with its Product does not promote that grant into the Product.
        let scope = match requester.dependency_scope {
            source_provenance::DependencyScope::Build => build_scope.or(product_scope),
            source_provenance::DependencyScope::Product => product_scope,
        };
        if let Some(scope) = scope
            && !scope.allows_declaration_selection(requester_pkg, owner_pkg)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "selecting `{name}` from another package requires a direct dependency"
                ))
                .with_source_span(span),
            ]);
        }
        if !is_public {
            return Err(vec![
                Diagnostic::error(format!("`{name}` is private to another package"))
                    .with_source_span(span),
            ]);
        }
        Ok(())
    };

    for (slot, handle) in resolved.dense_index.expressions.handles() {
        let Some(target_raw) = resolved.side_table.expr_syms.get_raw_slot(slot) else {
            continue;
        };
        let span = resolved.ast.expressions.source_span(handle);
        check_reference(span.source_id, target_raw, span)?;
    }

    for (slot, handle) in resolved.dense_index.type_references.handles() {
        match resolved.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Named(ident) => {
                if let Some(target_raw) = resolved.side_table.type_syms.get_raw_slot(slot) {
                    let span = ident.source_span();
                    check_reference(span.source_id, target_raw, span)?;
                }
            }
            TypeReferenceNode::Generic { base_name, .. } => {
                if let Some(target_raw) = resolved.side_table.type_syms.get_raw_slot(slot) {
                    let span = base_name.source_span();
                    check_reference(span.source_id, target_raw, span)?;
                }
            }
            TypeReferenceNode::StaticSelection(argument)
            | TypeReferenceNode::ConstructorCarrier(argument) => {
                if let Some(target_raw) = resolved.side_table.type_syms.get_raw_slot(slot)
                    && let Some(ident) = argument.path.last()
                {
                    let span = ident.source_span();
                    check_reference(span.source_id, target_raw, span)?;
                }
            }
            TypeReferenceNode::FixedArray { length, .. } => match length {
                FixedArrayLength::ConstParameter(ident) | FixedArrayLength::ConstCall(ident) => {
                    if let Some(target_raw) = resolved.side_table.type_syms.get_raw_slot(slot) {
                        let span = ident.source_span();
                        check_reference(span.source_id, target_raw, span)?;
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
                            (constraint_list.len() == 1)
                                .then(|| resolved.side_table.type_syms.get_raw_slot(slot))
                                .flatten()
                        });
                    if let Some(target_raw) = target_raw {
                        let span = constraint.name.source_span();
                        check_reference(span.source_id, target_raw, span)?;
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
