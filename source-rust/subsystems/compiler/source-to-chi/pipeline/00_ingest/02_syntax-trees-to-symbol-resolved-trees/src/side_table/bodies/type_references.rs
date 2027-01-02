// Type reference, mathematical type, generic argument, applied member,
// and static machine argument resolution for Stage 02 `side_table::bodies`.

use super::*;

pub(super) fn resolve_mathematical_type(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: MathematicalTypeHandle,
) {
    if !handle.is_valid() {
        return;
    }
    if !sink.enter_depth(SourceSpan::new(source_id, source_text::Span::new(0, 0))) {
        return;
    }
    resolve_mathematical_type_inner(ast, sink, symbols, scope, source_id, handle);
    sink.leave_depth();
}

fn resolve_mathematical_type_inner(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: MathematicalTypeHandle,
) {
    match ast.items.mathematical_type(handle) {
        MathematicalTypeNode::Ordinary(type_ref) => {
            if type_ref.is_valid() {
                resolve_reference(
                    ast,
                    sink,
                    symbols,
                    scope,
                    source_id,
                    *type_ref,
                    TypePosition::Mathematical,
                );
            }
        }
        MathematicalTypeNode::Arrow {
            binder,
            domain,
            codomain,
        } => {
            resolve_mathematical_type(ast, sink, symbols, scope, source_id, *domain);
            let next_scope = if let Some(binder_ident) = binder {
                let block_scope = symbols.insert_symbol(
                    SideTableSymbolKind::BlockScope,
                    Some(scope),
                    0,
                    source_id,
                    false,
                    None,
                );
                let name_id = symbols.intern_identifier(ast, binder_ident);
                let symbol = symbols.insert_symbol(
                    SideTableSymbolKind::Parameter,
                    Some(block_scope),
                    name_id,
                    source_id,
                    false,
                    None,
                );
                sink.side_table
                    .bind_parameter_symbol(binder_ident.source_span(), symbol);
                block_scope
            } else {
                scope
            };
            resolve_mathematical_type(ast, sink, symbols, next_scope, source_id, *codomain);
        }
        MathematicalTypeNode::Application { callee, arguments } => {
            resolve_mathematical_type(ast, sink, symbols, scope, source_id, *callee);
            for &arg in ast.expressions.expression_handles(*arguments) {
                resolve_expression(ast, sink, symbols, scope, source_id, arg, false);
            }
        }
    }
}

pub(super) fn resolve_generic_argument_type_reference(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
) -> Option<SymbolId> {
    resolve_reference(
        ast,
        sink,
        symbols,
        scope,
        source_id,
        handle,
        TypePosition::Argument,
    )
}

pub(super) fn resolve_service_reach_reference(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
) -> Option<SymbolId> {
    resolve_reference(
        ast,
        sink,
        symbols,
        scope,
        source_id,
        handle,
        TypePosition::Reach,
    )
}

pub(super) fn resolve_invocation_reference(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    invoke: TypeReferenceHandle,
) {
    if invoke.is_valid()
        && let TypeReferenceNode::Named(identifier) = ast.type_references.type_reference(invoke)
    {
        let text = identifier.as_str(ast);
        with_str_path_segments(text, |segments| {
            match symbols.resolve_qualified_path(
                sink.read_side_table(),
                scope,
                source_id,
                segments,
                NS_VALUE | NS_TYPE,
            ) {
                QualifiedNameLookup::Resolved { symbol, .. } => {
                    sink.bind_type_symbol(invoke, symbol);
                }
                QualifiedNameLookup::UnknownMember { parent } => {
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::UndeclaredIdentifier,
                        identifier.source_span(),
                        None,
                        Some(parent),
                    );
                }
                QualifiedNameLookup::NotFound => {
                    // `invokes |alias|::LeafBoundary` may name a package-private `boundary trait`
                    // declared in an imported module to declare the synchronous invocation ceiling;
                    // private non-trait declarations remain strictly refused.
                    let private_boundary_trait = (segments.len() == 2)
                        .then(|| {
                            let alias_name =
                                semantic_vocabulary::SourceLocator::alias_component(segments[0])?;
                            let alias_entry = symbols.lookup_file_alias(
                                sink.read_side_table(),
                                source_id,
                                alias_name,
                            )?;
                            let member_name_id = symbols.names.lookup(segments[1])?;
                            let child = symbols.find_direct_child_in_namespace(
                                alias_entry.target_scope,
                                member_name_id,
                                NS_TYPE,
                            )?;
                            (symbols.record(child)?.kind == SideTableSymbolKind::Trait)
                                .then_some(child)
                        })
                        .flatten();
                    if let Some(trait_symbol) = private_boundary_trait {
                        sink.bind_type_symbol(invoke, trait_symbol);
                    } else {
                        SideTableSymbolIndex::record_refusal(
                            sink.side_table,
                            ResolveRefusalKind::UndeclaredIdentifier,
                            identifier.source_span(),
                            None,
                            None,
                        );
                    }
                }
            }
        });
    } else {
        resolve_type_reference(ast, sink, symbols, scope, source_id, invoke);
    }
}

pub(crate) fn resolve_type_reference(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
) -> Option<SymbolId> {
    resolve_reference(
        ast,
        sink,
        symbols,
        scope,
        source_id,
        handle,
        TypePosition::Type,
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TypePosition {
    Type,
    Argument,
    Reach,
    Pattern,
    Mathematical,
}

pub(super) fn resolve_reference(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
    position: TypePosition,
) -> Option<SymbolId> {
    if !handle.is_valid() {
        return None;
    }
    // Iteratively unwrap linear type spines (`Slice`, `Reference`, `Generic` single-arg
    // wrappers) on a heap stack so deep valid types (e.g. 1,000-level `[[...u8...]]` or
    // `Wrap<Wrap<...>>`) never grow the Rust call stack while still failing closed at
    // `MAX_ITERATIVE_DEPTH`.
    let mut current_handle = handle;
    let mut current_position = position;
    let mut returns_inner = true;
    let mut iterative_depth: u16 = 0;
    let mut top_resolved: Option<SymbolId> = None;
    let mut top_recorded = false;
    loop {
        if !current_handle.is_valid() {
            break;
        }
        if let Some(existing) = sink.type_symbol(current_handle) {
            if !top_recorded && returns_inner {
                top_resolved = Some(existing);
            }
            break;
        }
        if iterative_depth >= ResolveSink::MAX_ITERATIVE_DEPTH {
            sink.record_depth_limit(SourceSpan::new(source_id, source_text::Span::new(0, 0)));
            break;
        }
        match ast.type_references.type_reference(current_handle) {
            TypeReferenceNode::Slice { element_type } => {
                returns_inner = false;
                current_handle = *element_type;
                current_position = TypePosition::Type;
                iterative_depth += 1;
            }
            TypeReferenceNode::Reference { referee, .. } => {
                current_handle = *referee;
                current_position = TypePosition::Type;
                iterative_depth += 1;
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                let argument_handles = ast.type_references.type_reference_handles(*arguments);
                if argument_handles.len() == 1 {
                    let base_symbol = resolve_named_or_generic_base(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        current_handle,
                        current_position,
                    );
                    if !top_recorded {
                        if returns_inner {
                            top_resolved = base_symbol;
                        }
                        top_recorded = true;
                    }
                    current_handle = argument_handles[0];
                    current_position = TypePosition::Argument;
                    returns_inner = false;
                    iterative_depth += 1;
                } else {
                    if !sink.enter_depth(SourceSpan::new(source_id, source_text::Span::new(0, 0))) {
                        break;
                    }
                    let resolved = resolve_reference_inner(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        current_handle,
                        current_position,
                    );
                    sink.leave_depth();
                    if !top_recorded && returns_inner {
                        top_resolved = resolved;
                    }
                    break;
                }
            }
            TypeReferenceNode::Named(_)
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {
                if !sink.enter_depth(SourceSpan::new(source_id, source_text::Span::new(0, 0))) {
                    break;
                }
                let resolved = resolve_reference_inner(
                    ast,
                    sink,
                    symbols,
                    scope,
                    source_id,
                    current_handle,
                    current_position,
                );
                sink.leave_depth();
                if !top_recorded && returns_inner {
                    top_resolved = resolved;
                }
                break;
            }
        }
    }
    top_resolved
}

// Match Omega's literal_application without rewriting syntax. Named widths
// and computed expressions still need the ordinary argument walk.
fn literal_boolean_width(
    ast: &SyntaxTrees,
    node: &TypeReferenceNode,
    text: &str,
) -> Result<Option<u64>, ResolveRefusalKind> {
    let TypeReferenceNode::Generic {
        lifetime_arguments,
        arguments,
        ..
    } = node
    else {
        return Ok(None);
    };
    if !text.starts_with("bool") || !symbols::BuiltinTypeAtom::is_builtin_type_spelling(text) {
        return Ok(None);
    }
    let invalid = ResolveRefusalKind::InvalidConstructorApplication;
    let [argument] = ast.type_references.type_reference_handles(*arguments) else {
        return Err(invalid);
    };
    if text != "bool" || !lifetime_arguments.is_empty() || !argument.is_valid() {
        return Err(invalid);
    }
    let TypeReferenceNode::ConstExpression(expr) = ast.type_references.type_reference(*argument)
    else {
        return Ok(None);
    };
    if !ast.expressions.contains_expression(*expr) {
        return Err(ResolveRefusalKind::InvalidHandle);
    }
    let ExpressionNode::Integer(literal) = ast.expressions.expression(*expr) else {
        return Ok(None);
    };
    if literal.landing().is_some() {
        return Ok(None);
    }
    literal
        .value_u64()
        .filter(|&width| width > 0)
        .map(Some)
        .ok_or(invalid)
}

// Preserve the receiver while the lexical scope and import aliases are
// available. An inherited member itself only identifies its declaring trait.
fn record_inherited_receiver(
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    reference: TypeReferenceHandle,
    member: SymbolId,
    path: &[&str],
) {
    if let Some(receiver) = inherited_receiver(sink, symbols, scope, source_id, member, path) {
        sink.side_table
            .inherited_receivers
            .push((reference, receiver));
    }
}

pub(super) fn inherited_receiver(
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    member: SymbolId,
    path: &[&str],
) -> Option<SymbolId> {
    let [receiver @ .., _] = path else {
        return None;
    };
    if receiver.is_empty() {
        return None;
    }
    let declaring = symbols
        .record(member)
        .filter(|row| row.kind == SideTableSymbolKind::State)
        .and_then(|row| row.parent())
        .filter(|&owner| {
            symbols
                .record(owner)
                .is_some_and(|row| row.kind == SideTableSymbolKind::Trait)
        })?;
    if let QualifiedNameLookup::Resolved { symbol, .. } =
        symbols.resolve_qualified_path(sink.read_side_table(), scope, source_id, receiver, NS_TYPE)
        && symbol != declaring
        && symbols
            .record(symbol)
            .is_some_and(|row| row.kind == SideTableSymbolKind::Trait)
    {
        Some(symbol)
    } else {
        None
    }
}

fn resolve_named_or_generic_base(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
    position: TypePosition,
) -> Option<SymbolId> {
    let node = ast.type_references.type_reference(handle);
    let (TypeReferenceNode::Named(name)
    | TypeReferenceNode::Generic {
        base_name: name, ..
    }) = node
    else {
        return None;
    };
    let text = name.as_str(ast);
    let named = matches!(node, TypeReferenceNode::Named(_));
    let reach = named && position == TypePosition::Reach;
    if reach && text == "_" {
        return None;
    }
    let namespaces = match position {
        TypePosition::Argument => NS_TYPE | NS_VALUE | NS_MATHEMATICAL | NS_CONFORMANCE,
        TypePosition::Pattern => NS_TYPE | NS_VALUE,
        TypePosition::Mathematical => NS_TYPE | NS_MATHEMATICAL | NS_VALUE,
        TypePosition::Type | TypePosition::Reach => NS_TYPE,
    };
    let canonical;
    let (text, namespaces) = match literal_boolean_width(ast, node, text) {
        Ok(Some(width)) => {
            canonical = format!("bool{width}");
            (canonical.as_str(), NS_TYPE)
        }
        Ok(None) => (text, namespaces),
        Err(kind) => {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                kind,
                name.source_span(),
                None,
                None,
            );
            return None;
        }
    };
    let result = match symbols.resolve_path_str(
        sink.read_side_table(),
        scope,
        source_id,
        text,
        namespaces,
    ) {
        QualifiedNameLookup::Resolved { symbol, .. } => Ok(symbol),
        QualifiedNameLookup::UnknownMember { parent } => Err(Some(parent)),
        QualifiedNameLookup::NotFound
            if reach && !contains_double_colon(text) && !text.as_bytes().contains(&b'|') =>
        {
            symbols
                .lookup_core_service_in_reaches(text)
                .or_else(|| symbols.find_unique_public_top_level_trait(text))
                .ok_or(None)
        }
        QualifiedNameLookup::NotFound => Err(None),
    };
    let arguments = if let TypeReferenceNode::Generic { arguments, .. } = node {
        ast.type_references.type_reference_handles(*arguments)
    } else {
        &[]
    };
    match result {
        Ok(symbol) => {
            sink.bind_type_symbol(handle, symbol);
            if contains_double_colon(text) {
                with_str_path_segments(text, |path| {
                    record_inherited_receiver(sink, symbols, scope, source_id, handle, symbol, path)
                });
            }
            validate_package_type_application(
                ast,
                sink,
                symbols,
                symbol,
                name.source_span(),
                arguments,
            );
        }
        Err(parent) => {
            if let Some(refusal) = with_str_path_segments(text, |segments| {
                private_import(sink, symbols, source_id, segments, name.source_span())
            }) {
                sink.side_table.record_refusal(refusal);
            } else {
                symbols.missing_type(sink.side_table, scope, handle, name.source_span(), parent);
            }
        }
    }
    result.ok()
}

fn resolve_reference_inner(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    handle: TypeReferenceHandle,
    position: TypePosition,
) -> Option<SymbolId> {
    let node = ast.type_references.type_reference(handle);
    match node {
        TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => {
            let resolved = resolve_named_or_generic_base(
                ast, sink, symbols, scope, source_id, handle, position,
            );
            if let TypeReferenceNode::Generic { arguments, .. } = node {
                for &argument in ast.type_references.type_reference_handles(*arguments) {
                    resolve_generic_argument_type_reference(
                        ast, sink, symbols, scope, source_id, argument,
                    );
                }
            }
            resolved
        }
        TypeReferenceNode::StaticSelection(argument)
        | TypeReferenceNode::ConstructorCarrier(argument) => {
            let namespaces = if position == TypePosition::Argument {
                NS_TYPE | NS_VALUE
            } else {
                NS_TYPE
            };
            let resolved = resolve_static_machine_argument(
                ast, sink, symbols, scope, source_id, argument, namespaces,
            );
            if let Some(symbol) = resolved {
                sink.bind_type_symbol(handle, symbol);
                with_identifier_path_segments(ast, &argument.path, |path| {
                    record_inherited_receiver(sink, symbols, scope, source_id, handle, symbol, path)
                });
            }
            resolved
        }
        TypeReferenceNode::Reference { referee, .. } => {
            resolve_type_reference(ast, sink, symbols, scope, source_id, *referee)
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let base_sym = resolve_type_reference(ast, sink, symbols, scope, source_id, *base_type);
            let constraints = ast.type_references.constraints(*constraints);
            let single = constraints.len() == 1;
            for (ordinal, domain_constraint) in constraints.iter().enumerate() {
                let domain_text = domain_constraint.name.as_str(ast);
                let mut domain_lookup = symbols.resolve_path_str(
                    sink.read_side_table(),
                    scope,
                    source_id,
                    domain_text,
                    NS_DOMAIN | NS_TYPE,
                );
                if matches!(
                    domain_lookup,
                    QualifiedNameLookup::NotFound | QualifiedNameLookup::UnknownMember { .. }
                ) && !domain_text.contains("::")
                    && !domain_text.starts_with('|')
                    && let Some(owner_sym) = base_sym
                    && let Some(owner_rec) = symbols.record(owner_sym)
                    && let Some(leaf_name_id) = symbols.names.lookup(domain_text)
                {
                    let candidate = symbols
                        .find_direct_child_in_namespace(owner_sym, leaf_name_id, NS_DOMAIN)
                        .or_else(|| {
                            owner_rec.parent().and_then(|owner_module| {
                                symbols.find_direct_domain_for_carrier(
                                    owner_module,
                                    leaf_name_id,
                                    symbols.domain_path_name_id(owner_sym),
                                    Some(owner_rec.name_id),
                                )
                            })
                        });
                    if let Some(domain_sym) = candidate
                        && let Some(domain_rec) = symbols.record(domain_sym)
                        && (domain_rec.source_id() == source_id || domain_rec.is_public())
                    {
                        domain_lookup = QualifiedNameLookup::Resolved {
                            symbol: domain_sym,
                            call_route: None,
                            public_only: false,
                        };
                    }
                }
                match domain_lookup {
                    QualifiedNameLookup::Resolved { symbol, .. }
                        if symbols
                            .record(symbol)
                            .is_some_and(|row| row.kind == SideTableSymbolKind::Domain) =>
                    {
                        // A lone domain still names the constrained occurrence.
                        // The base type retains its own independent symbol.
                        if single {
                            sink.bind_type_symbol(handle, symbol);
                        }
                        if symbols.unique_domain_declaration(symbol) {
                            if !single && let Some(dependencies) = &mut sink.member_types {
                                dependencies.push(symbol);
                            }
                            if !sink.side_table.bind_constraint_domain(
                                sink.dense_index,
                                handle,
                                ordinal,
                                symbol,
                            ) {
                                SideTableSymbolIndex::record_refusal(
                                    sink.side_table,
                                    ResolveRefusalKind::InvalidHandle,
                                    domain_constraint.name.source_span(),
                                    Some(symbol),
                                    None,
                                );
                            }
                        }
                    }
                    QualifiedNameLookup::NotFound | QualifiedNameLookup::UnknownMember { .. } => {
                        SideTableSymbolIndex::record_refusal(
                            sink.side_table,
                            ResolveRefusalKind::UndeclaredType,
                            domain_constraint.name.source_span(),
                            None,
                            None,
                        )
                    }
                    QualifiedNameLookup::Resolved { .. } => {}
                }
                for &arg in ast
                    .type_references
                    .type_reference_handles(domain_constraint.arguments)
                {
                    resolve_generic_argument_type_reference(
                        ast, sink, symbols, scope, source_id, arg,
                    );
                }
            }
            base_sym
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            resolve_type_reference(ast, sink, symbols, scope, source_id, *element_type);
            match length {
                FixedArrayLength::ConstParameter(ident) | FixedArrayLength::ConstCall(ident) => {
                    let text = ident.as_str(ast);
                    match symbols.resolve_path_str(
                        sink.read_side_table(),
                        scope,
                        source_id,
                        text,
                        NS_VALUE | NS_TYPE,
                    ) {
                        QualifiedNameLookup::Resolved { symbol, .. } => {
                            sink.bind_type_symbol(handle, symbol);
                        }
                        QualifiedNameLookup::NotFound
                        | QualifiedNameLookup::UnknownMember { .. } => {
                            SideTableSymbolIndex::record_refusal(
                                sink.side_table,
                                ResolveRefusalKind::UndeclaredIdentifier,
                                ident.source_span(),
                                None,
                                None,
                            )
                        }
                    }
                }
                FixedArrayLength::Expression(length_ref) => {
                    resolve_type_reference(ast, sink, symbols, scope, source_id, *length_ref);
                }
                FixedArrayLength::Literal(_) => {}
            }
            None
        }
        TypeReferenceNode::Slice { element_type } => {
            resolve_type_reference(ast, sink, symbols, scope, source_id, *element_type);
            None
        }
        TypeReferenceNode::Callable { signature } => {
            if signature.is_valid() {
                let sig = ast.items.state_signature(*signature);
                resolve_state_signature(ast, sink, symbols, scope, source_id, sig);
            }
            None
        }
        TypeReferenceNode::ConstExpression(expr) => {
            resolve_expression(ast, sink, symbols, scope, source_id, *expr, false)
        }
        TypeReferenceNode::SomeOpening(ident) => {
            if symbols::BuiltinTypeAtom::is_builtin_type_spelling(ident.as_str(ast)) {
                sink.side_table.record_refusal(ResolveRefusal {
                    kind: ResolveRefusalKind::BindingNameConflict,
                    span: ident.source_span(),
                    existing_symbol: None,
                    related_symbol: None,
                    type_lookup: Some(TypeLookup::BuiltinSomeOpening(handle)),
                });
                return None;
            }
            let name_id = symbols.intern_identifier(ast, ident);
            if let Some(existing) = symbols.find_direct_child_by_name_and_kind(
                scope,
                name_id,
                SideTableSymbolKind::GenericParam,
            ) {
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    ResolveRefusalKind::BindingNameConflict,
                    ident.source_span(),
                    Some(existing),
                    None,
                );
                return None;
            }
            let sym = symbols.insert_symbol(
                SideTableSymbolKind::GenericParam,
                Some(scope),
                name_id,
                source_id,
                false,
                None,
            );
            sink.bind_type_symbol(handle, sym);
            Some(sym)
        }
        TypeReferenceNode::Unit => {
            let unit = symbols.lexical_candidate(SymbolId::ROOT, "Unit", NS_TYPE);
            if let Some(symbol) = unit {
                sink.bind_type_symbol(handle, symbol);
            }
            unit
        }
    }
}

fn validate_package_type_application(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &SideTableSymbolIndex,
    base_symbol: SymbolId,
    base_span: SourceSpan,
    argument_handles: &[TypeReferenceHandle],
) {
    let target = symbols.follow_alias_target(base_symbol);
    let Some(item_handle) = symbols.item_handle(target) else {
        return;
    };
    let type_parameters = match ast.root_item(item_handle) {
        Item::Data(data) => ast.items.type_parameters(data.type_parameters),
        Item::TypeAlias(alias) => ast.items.type_parameters(alias.type_parameters),
        Item::Conformance(_)
        | Item::Const(_)
        | Item::Domain(_)
        | Item::Measure(_)
        | Item::Package(_)
        | Item::Use(_)
        | Item::Machine(_)
        | Item::Trait(_) => return,
    };
    if type_parameters.is_empty() && argument_handles.is_empty() {
        return;
    }
    let hidden_some_count = type_parameters
        .iter()
        .filter(|param| matches!(param.kind, TypeParameterKind::SomeType))
        .count();
    let public_count = type_parameters.len().saturating_sub(hidden_some_count);

    // The parser stores lifetime arguments separately from the type arguments.
    if argument_handles.iter().any(|&argument| {
        matches!(
            ast.type_references.type_reference(argument),
            TypeReferenceNode::SomeOpening(_)
        )
    }) {
        if argument_handles.len() > type_parameters.len() {
            SideTableSymbolIndex::record_refusal(
                sink.side_table,
                ResolveRefusalKind::InvalidConstructorApplication,
                base_span,
                None,
                Some(target),
            );
            return;
        }
        for (arg_index, &arg_handle) in argument_handles.iter().enumerate() {
            if let TypeReferenceNode::SomeOpening(ident) =
                ast.type_references.type_reference(arg_handle)
                && !matches!(
                    type_parameters.get(arg_index).map(|param| &param.kind),
                    Some(TypeParameterKind::SomeType)
                )
            {
                sink.side_table.record_refusal(ResolveRefusal {
                    kind: ResolveRefusalKind::InvalidConstructorApplication,
                    span: ident.source_span(),
                    existing_symbol: None,
                    related_symbol: Some(target),
                    type_lookup: Some(TypeLookup::SomeOpeningSlot),
                });
            }
        }
    } else if hidden_some_count > 0 && argument_handles.len() != public_count {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::InvalidConstructorApplication,
            base_span,
            None,
            Some(target),
        );
    }
}

pub(super) fn resolve_applied_member(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    symbol: SymbolId,
    span: SourceSpan,
    member: Option<&StaticMachineArgument>,
) -> Option<SymbolId> {
    let Some(member) = member.filter(|_| {
        symbols
            .record(symbol)
            .is_some_and(|record| record.kind == SideTableSymbolKind::Conformance)
    }) else {
        return Some(symbol);
    };
    let [name] = member.path.as_ref() else {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::UndeclaredIdentifier,
            span,
            None,
            Some(symbol),
        );
        return None;
    };
    let member_name = symbols.intern_identifier(ast, name);
    let Some(selected) = symbols.find_direct_child_by_name_and_kind(
        symbol,
        member_name,
        SideTableSymbolKind::Machine,
    ) else {
        SideTableSymbolIndex::record_refusal(
            sink.side_table,
            ResolveRefusalKind::UndeclaredIdentifier,
            name.source_span(),
            None,
            Some(symbol),
        );
        return None;
    };

    Some(selected)
}
/// Diagnose an inaccessible owner without granting access to its members.
pub(super) fn private_import(
    sink: &ResolveSink<'_>,
    symbols: &SideTableSymbolIndex,
    source_id: SourceId,
    segments: &[&str],
    span: SourceSpan,
) -> Option<ResolveRefusal> {
    let [qualifier, owner, ..] = segments else {
        return None;
    };
    let alias = semantic_vocabulary::SourceLocator::alias_component(qualifier)?;
    let binding = symbols.lookup_file_alias(sink.read_side_table(), source_id, alias)?;
    let symbol = symbols.find_direct_child_in_namespace(
        binding.target_scope,
        symbols.names.lookup(owner)?,
        NS_VALUE | NS_TYPE,
    )?;
    let record = symbols.record(symbol)?;
    if record.is_public() {
        return None;
    }
    let type_lookup = if record.kind == SideTableSymbolKind::Data {
        Some(TypeLookup::PrivateData(symbols.item_handle(symbol)?))
    } else if matches!(
        record.kind,
        SideTableSymbolKind::Machine | SideTableSymbolKind::Trait
    ) {
        None
    } else {
        return None;
    };
    Some(ResolveRefusal {
        kind: ResolveRefusalKind::PrivateInterface,
        span,
        existing_symbol: Some(symbol),
        related_symbol: None,
        type_lookup,
    })
}

pub(super) fn resolve_static_machine_argument(
    ast: &SyntaxTrees,
    sink: &mut ResolveSink<'_>,
    symbols: &mut SideTableSymbolIndex,
    scope: SymbolId,
    source_id: SourceId,
    argument: &StaticMachineArgument,
    namespace_mask: u32,
) -> Option<SymbolId> {
    if argument.type_reference.is_valid() {
        return resolve_generic_argument_type_reference(
            ast,
            sink,
            symbols,
            scope,
            source_id,
            argument.type_reference,
        );
    }
    if let Some(application) = &argument.application {
        for sub_argument in application.arguments.iter() {
            resolve_static_machine_argument(
                ast,
                sink,
                symbols,
                scope,
                source_id,
                sub_argument,
                NS_TYPE | NS_VALUE | NS_CONFORMANCE | NS_MATHEMATICAL,
            );
        }
        let mut next_member = application.member;
        let mut member_depth = 0usize;
        while next_member.is_valid() && member_depth < 16 {
            member_depth += 1;
            let Some(member) = ast.expressions.static_member(next_member) else {
                break;
            };
            if let Some(member_app) = &member.application {
                for sub_argument in member_app.arguments.iter() {
                    resolve_static_machine_argument(
                        ast,
                        sink,
                        symbols,
                        scope,
                        source_id,
                        sub_argument,
                        NS_TYPE | NS_VALUE | NS_CONFORMANCE | NS_MATHEMATICAL,
                    );
                }
                next_member = member_app.member;
            } else {
                break;
            }
        }
    }
    if argument.path.is_empty() {
        return None;
    }
    with_identifier_path_segments(ast, &argument.path, |segments| {
        if segments.len() == 1 && matches!(segments[0], "true" | "false") {
            return None;
        }
        let lookup = if segments.len() == 1 {
            let arg_span = argument.path[0].source_span();
            let pinned_parameter = if !arg_span.span.is_empty() {
                let matches_pinned_sym = |param_sym: SymbolId| {
                    symbols.record(param_sym).is_some_and(|record| {
                        matches!(
                            record.kind,
                            SideTableSymbolKind::GenericParam
                                | SideTableSymbolKind::GenericConstParam
                        ) && record.parent().is_some_and(|owner| {
                            let mut cursor = Some(scope);
                            let mut depth = 0usize;
                            while let Some(current_symbol) = cursor {
                                if current_symbol == owner {
                                    return true;
                                }
                                if depth >= 64 {
                                    break;
                                }
                                depth += 1;
                                cursor = symbols
                                    .record(current_symbol)
                                    .and_then(|record| record.parent());
                            }
                            false
                        })
                    })
                };
                sink.read_side_table()
                    .find_parameter_symbol_matching(arg_span, matches_pinned_sym)
                    .or_else(|| {
                        sink.side_table
                            .find_parameter_symbol_matching(arg_span, matches_pinned_sym)
                    })
            } else {
                None
            };
            if let Some(symbol) = pinned_parameter {
                QualifiedNameLookup::Resolved {
                    symbol,
                    call_route: None,
                    public_only: false,
                }
            } else {
                symbols.resolve_qualified_path(
                    sink.read_side_table(),
                    scope,
                    source_id,
                    segments,
                    namespace_mask | NS_CONFORMANCE,
                )
            }
        } else {
            symbols.resolve_qualified_path(
                sink.read_side_table(),
                scope,
                source_id,
                segments,
                namespace_mask | NS_CONFORMANCE,
            )
        };
        match lookup {
            QualifiedNameLookup::Resolved { symbol, .. } => {
                let symbol = resolve_applied_member(
                    ast,
                    sink,
                    symbols,
                    symbol,
                    argument.path[0].source_span(),
                    argument
                        .application
                        .as_ref()
                        .and_then(|application| ast.expressions.static_member(application.member)),
                )?;
                if let Some(name) = argument.path.last()
                    && let Some(declaration) = symbols.record(symbol)
                {
                    let descriptor = match declaration.kind {
                        SideTableSymbolKind::Data => StaticDescriptor::Data(symbol),
                        SideTableSymbolKind::Machine => StaticDescriptor::Machine(symbol),
                        SideTableSymbolKind::Conformance => StaticDescriptor::Conformance {
                            symbol,
                            implemented_trait: declaration.alias_target_symbol(),
                        },
                        SideTableSymbolKind::Root
                        | SideTableSymbolKind::Module
                        | SideTableSymbolKind::State
                        | SideTableSymbolKind::Trait
                        | SideTableSymbolKind::Domain
                        | SideTableSymbolKind::BuiltinType
                        | SideTableSymbolKind::TypeAlias
                        | SideTableSymbolKind::Constant
                        | SideTableSymbolKind::GenericParam
                        | SideTableSymbolKind::Parameter
                        | SideTableSymbolKind::Local
                        | SideTableSymbolKind::Variant
                        | SideTableSymbolKind::Field
                        | SideTableSymbolKind::LifetimeParam
                        | SideTableSymbolKind::BlockScope
                        | SideTableSymbolKind::PatternBinding
                        | SideTableSymbolKind::MathematicalDefinition
                        | SideTableSymbolKind::Proposition
                        | SideTableSymbolKind::BuiltinFunction
                        | SideTableSymbolKind::Measure
                        | SideTableSymbolKind::GenericConstParam
                        | SideTableSymbolKind::FixedCore
                        | SideTableSymbolKind::Namespace => StaticDescriptor::Declaration(symbol),
                    };
                    if sink
                        .side_table
                        .bind_static_descriptor(name.source_span(), descriptor)
                    {
                        sink.note_deferred_symbol(symbol);
                        return Some(symbol);
                    }
                    SideTableSymbolIndex::record_refusal(
                        sink.side_table,
                        ResolveRefusalKind::InvalidHandle,
                        name.source_span(),
                        Some(symbol),
                        None,
                    );
                    return None;
                }
                Some(symbol)
            }
            QualifiedNameLookup::UnknownMember { parent } => {
                let span = argument
                    .path
                    .last()
                    .map_or(SourceSpan::default(), |ident| ident.source_span());
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    if (namespace_mask & NS_TYPE) != 0 && (namespace_mask & NS_VALUE) == 0 {
                        ResolveRefusalKind::UndeclaredType
                    } else {
                        ResolveRefusalKind::UndeclaredIdentifier
                    },
                    span,
                    None,
                    Some(parent),
                );
                None
            }
            QualifiedNameLookup::NotFound => {
                if let Some(refusal) = private_import(
                    sink,
                    symbols,
                    source_id,
                    segments,
                    argument.path[0].source_span(),
                ) {
                    sink.side_table.record_refusal(refusal);
                    return None;
                }
                let span = argument
                    .path
                    .first()
                    .map_or(SourceSpan::default(), |ident| ident.source_span());
                SideTableSymbolIndex::record_refusal(
                    sink.side_table,
                    if (namespace_mask & NS_TYPE) != 0 && (namespace_mask & NS_VALUE) == 0 {
                        ResolveRefusalKind::UndeclaredType
                    } else {
                        ResolveRefusalKind::UndeclaredIdentifier
                    },
                    span,
                    None,
                    None,
                );
                None
            }
        }
    })
}
