// Support capture step that rejoins a dependency's Build selections (services, providers, native bindings) to its own declaration index for package handoff.
use super::super::{
    SideTableProviderSelectionIdentity, native_binding_declarations, provider_declarations,
    retained_application,
};
use crate::declaration_selection::product_operands::{
    ProductArrayLength, ProductOperandConstraint, ProductOperandType, ProductStaticOperandGraph,
};
use crate::declaration_selection::{
    BuildOperation, BuildSelectionOrigin, CapturedNativeIntent, NativeBindingFormation,
    ProductDeclarationOperand,
};
use crate::{PackageHandoffDeclarations, StageSource, source_inputs::SourceMap};
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::CapturedNativeDeclaration;
use source_admission::RetainedDeclaration;
use source_provenance::DependencyScope;
use source_text::{SourceId, SourceSpan};
use symbols::{BuiltinTypeAtom, SymbolKind};
use syntax_trees::item::{Item, TypeParameter, TypeParameterKind};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

fn invalid(reason: impl Into<String>) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason.into())
            .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing),
    ]
}

#[inline]
pub(in super::super) fn source_span_key(span: SourceSpan) -> (u32, u64) {
    (
        span.source_id.0 as u32,
        ((span.span.start as u64) << 32) | (span.span.end as u64),
    )
}

pub(in super::super) struct SelectionRootIndex {
    by_span: arena::FlatFnvMap<(u32, u64), syntax_trees::item::ItemHandle>,
    by_symbol: arena::FlatFnvMap<u32, syntax_trees::item::ItemHandle>,
    type_decls_by_name: crate::compile_product::policy::declaration_lookup::RootNameIndex,
}

impl SelectionRootIndex {
    fn decl_span_of(
        syntax: &SyntaxTrees,
        handle: syntax_trees::item::ItemHandle,
    ) -> Option<SourceSpan> {
        match syntax.root_item(handle) {
            Item::Data(data) => Some(data.name.source_span()),
            Item::TypeAlias(alias) => Some(alias.name.source_span()),
            Item::Domain(domain) => Some(domain.name.source_span()),
            Item::Trait(tr) => Some(tr.name.source_span()),
            Item::Conformance(conf) => Some(
                conf.alias
                    .as_ref()
                    .map_or_else(|| conf.trait_name.source_span(), |a| a.source_span()),
            ),
            Item::Capability(_)
            | Item::Const(_)
            | Item::Machine(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_) => None,
        }
    }

    fn type_decl_name_of(
        syntax: &SyntaxTrees,
        handle: syntax_trees::item::ItemHandle,
    ) -> Option<&str> {
        match syntax.root_item(handle) {
            Item::Data(data) => Some(data.name.as_str(syntax)),
            Item::TypeAlias(alias) => Some(alias.name.as_str(syntax)),
            Item::Trait(tr) => Some(tr.name.as_str(syntax)),
            Item::Domain(domain) => Some(domain.name.as_str(syntax)),
            _ => None,
        }
    }

    pub(in super::super) fn from_spans(syntax: &SyntaxTrees) -> Self {
        let mut by_span = arena::FlatFnvMap::new();
        let mut type_decls_by_name =
            crate::compile_product::policy::declaration_lookup::RootNameIndex::new();
        for &handle in syntax.root_item_handles() {
            if let Some(span) = Self::decl_span_of(syntax, handle) {
                let key = source_span_key(span);
                if !by_span.contains_key(key) {
                    by_span.insert(key, handle);
                }
            }
            if let Some(name) = Self::type_decl_name_of(syntax, handle) {
                type_decls_by_name.insert(name, handle);
            }
        }
        Self {
            by_span,
            by_symbol: arena::FlatFnvMap::new(),
            type_decls_by_name,
        }
    }

    pub(in super::super) fn new(
        syntax: &SyntaxTrees,
        dense: &DenseSyntaxIndex,
        resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    ) -> Self {
        let mut by_span = arena::FlatFnvMap::new();
        let mut by_symbol = arena::FlatFnvMap::new();
        let mut type_decls_by_name =
            crate::compile_product::policy::declaration_lookup::RootNameIndex::new();
        for &handle in syntax.root_item_handles() {
            if let Some(span) = Self::decl_span_of(syntax, handle) {
                let key = source_span_key(span);
                if !by_span.contains_key(key) {
                    by_span.insert(key, handle);
                }
            }
            if let Some(symbol) = resolved.item_symbol(dense, handle)
                && !by_symbol.contains_key(symbol.raw())
            {
                by_symbol.insert(symbol.raw(), handle);
            }
            if let Some(name) = Self::type_decl_name_of(syntax, handle) {
                type_decls_by_name.insert(name, handle);
            }
        }
        Self {
            by_span,
            by_symbol,
            type_decls_by_name,
        }
    }

    #[inline]
    pub(in super::super) fn item_by_span(
        &self,
        span: SourceSpan,
    ) -> Option<syntax_trees::item::ItemHandle> {
        self.by_span.get(source_span_key(span)).copied()
    }

    #[inline]
    pub(in super::super) fn item_by_symbol(
        &self,
        symbol: symbol_resolved_trees::side_table::SymbolId,
    ) -> Option<syntax_trees::item::ItemHandle> {
        self.by_symbol.get(symbol.raw()).copied()
    }

    pub(in super::super) fn iter_type_decls_named<'a>(
        &'a self,
        name: &str,
    ) -> impl Iterator<Item = syntax_trees::item::ItemHandle> + 'a {
        self.type_decls_by_name.iter_named(name)
    }
}

impl PackageHandoffDeclarations {
    pub fn capture(
        source: &StageSource<'_>,
        formations: &[NativeBindingFormation],
        authors: &SourceMap,
        handoff_target: Option<&str>,
        timings: &mut crate::CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        let inputs = &source.product;
        let package = inputs
            .subject
            .ok_or_else(|| invalid("dependency handoff requires a named package"))?;
        let policy = &inputs.policy;
        let activation = policy
            .activation
            .ok_or_else(|| invalid("dependency handoff lost its Build activation"))?;
        let has_provider_selections = policy
            .executed
            .iter()
            .any(|event| event.request.operation == BuildOperation::ProviderSelection);
        if !has_provider_selections
            && policy.native_bindings.is_empty()
            && let Some(fast_result) = capture_service_descriptions_without_materializing(
                source, package, activation, authors,
            )
        {
            return Ok(fast_result);
        }
        let request =
            crate::driver::side_table_pipeline::SideTablePipelineRequest::from_stage_source_declarations_only(
                source, timings,
            )?;
        let indexed =
            syntax_trees_to_symbol_resolved_trees::index_product_declarations(request.resolution);
        if !indexed.is_ok() {
            return Err(indexed
                .side_table
                .refusals()
                .iter()
                .map(|refusal| {
                    Diagnostic::error(format!(
                        "package declaration resolution refused ({:?})",
                        refusal.kind
                    ))
                    .with_source_span(refusal.span)
                })
                .collect());
        }
        let syntax = &indexed.ast;
        let dense = &indexed.dense_index;
        let resolved = &indexed.side_table;
        let files = &source.parsed.files;
        let scope = DependencyScope::Product;
        // Source IDs are local to each assembly, so we index `files.selected_files()`
        // by path once and pre-resolve each `authors` entry onto the single selected
        // file that continues its capture, avoiding O(events * files) full-text comparisons.
        let mut selected_by_path: Vec<(&std::path::Path, &source_admission::SourceFile)> = files
            .selected_files()
            .map(|file| (file.path.as_ref(), file))
            .collect();
        selected_by_path.sort_unstable_by_key(|&(path, _)| path);
        let rejoin_by_path = |original: &source_admission::SourceFile| -> Option<SourceId> {
            let target_path = original.path.as_ref();
            let start = selected_by_path.partition_point(|&(path, _)| path < target_path);
            let mut found = None;
            for &(path, file) in &selected_by_path[start..] {
                if path != target_path {
                    break;
                }
                if file.continues_capture_of(original) && found.replace(file.source_id).is_some() {
                    return None;
                }
            }
            found
        };
        let author_rejoined = std::cell::RefCell::new(Vec::<Option<Option<SourceId>>>::new());
        let rejoin_author_id = |author_id: SourceId| -> Option<SourceId> {
            let slot = author_id.0;
            if let Some(Some(resolved_id)) = author_rejoined.borrow().get(slot).copied() {
                return resolved_id;
            }
            let original = authors.get(author_id)?;
            let resolved_id = rejoin_by_path(original);
            let mut table = author_rejoined.borrow_mut();
            if table.len() <= slot {
                table.resize(slot + 1, None);
            }
            table[slot] = Some(resolved_id);
            resolved_id
        };
        let activated_file = rejoin_by_path(activation.source())
            .and_then(|id| files.get(id))
            .filter(|file| file.package_identity == Some(package))
            .ok_or_else(|| invalid("activation does not belong to the package"))?;
        let activation = RetainedDeclaration::from_retained_parts(
            activated_file.clone(),
            activation.span(),
            activation.kind(),
        )
        .map_err(invalid)?;
        let alias_index = super::super::ProductAliasIndex::new(files, resolved);
        let lookup = |operand: &ProductDeclarationOperand| -> Result<(Option<SourceId>, String), Vec<Diagnostic>> {
            if !operand.path.starts_with('|') {
                return Ok((None, operand.path.as_ref().to_owned()));
            }
            let owner = rejoin_author_id(operand.source_span.source_id)
                .ok_or_else(|| invalid(format!("missing selection author for {}", operand.path)))?;
            alias_index
                .resolve_selected(owner, &operand.path)
                .map(|(source, path)| (source, path.to_owned()))
                .map_err(invalid)
        };
        let author = |span: SourceSpan, occurrence: SourceSpan| {
            let file = rejoin_author_id(span.source_id)
                .and_then(|id| files.get(id))
                .filter(|file| {
                    file.package_identity == Some(package)
                        && authors.source_is_selected(span.source_id)
                        && span.source_id == occurrence.source_id
                        && file
                            .source
                            .get(occurrence.span.start..occurrence.span.end)
                            .is_some()
                })
                .ok_or_else(|| invalid("Build selection lost its package author"))?;
            // Retention erases assembly-local numbers. Keep this admitted file's
            // ID for callback alias resolution while the source map is live.
            RetainedDeclaration::from_retained_parts(file.clone(), span.span, SymbolKind::Machine)
                .map(|declaration| (declaration, file.source_id))
                .map_err(invalid)
        };
        let mut result = Self {
            providers: Vec::new(),
            native: Vec::new(),
            intents: Vec::new(),
            deferred_services: Vec::new(),
        };
        // ServiceDescription is a declaration request. The Build returns a
        // deferred reference and does not execute a provider selection for it.
        for request in policy
            .declared
            .iter()
            .filter(|request| request.operation == BuildOperation::ServiceDescription)
        {
            request.validate_shape().map_err(invalid)?;
            let [operand] = request.operands.as_ref() else {
                return Err(invalid("service description requires one boundary trait"));
            };
            let owner = rejoin_author_id(operand.source_span.source_id)
                .ok_or_else(|| invalid(format!("missing service author for {}", operand.path)))?;
            let occurrence = SourceSpan::new(owner, operand.source_span.span);
            let (_, definition) = super::super::declarations::find_unique_boundary_trait_in_syntax(
                syntax, dense, resolved, files, occurrence, &operand.path,
            ).ok_or_else(|| invalid(format!(
                "service description operand `{}` must name one visible boundary trait declaration", operand.path
            )))?;
            // A declaration alone cannot distinguish applications of a generic service.
            if !definition.type_parameters.is_empty() || !definition.lifetime_parameters.is_empty()
            {
                return Err(invalid(format!(
                    "dependency service `{}` requires an exact application identity",
                    operand.path
                )));
            }
            let span = definition.name.source_span();
            let file = files
                .file_at(span)
                .ok_or_else(|| invalid("missing service source"))?;
            let key = super::super::declarations::boundary_key(file, span).map_err(invalid)?;
            if let Some((_, previous)) = result
                .deferred_services
                .iter()
                .find(|(path, _)| path.as_ref() == operand.path.as_ref())
            {
                if *previous != key {
                    return Err(invalid(
                        "one deferred service path denotes distinct declarations",
                    ));
                }
            } else {
                result
                    .deferred_services
                    .push((Box::from(operand.path.as_ref()), key));
            }
        }
        let has_provider_selections = policy
            .executed
            .iter()
            .any(|event| event.request.operation == BuildOperation::ProviderSelection);
        if has_provider_selections {
            let scope_index =
                provider_declarations::ScopeItemIndex::build(syntax, dense, resolved, files, scope);
            let provider_operand =
                |operand: &ProductDeclarationOperand,
                 subject: bool|
                 -> Result<SideTableProviderSelectionIdentity, Vec<Diagnostic>> {
                    let (target, name) = lookup(operand)?;
                    let Some((handle, symbol)) =
                        scope_index.unique_provider_item(target, &name, subject)
                    else {
                        return Err(invalid(format!(
                            "{} requires one named Product declaration",
                            operand.path
                        )));
                    };
                    let application = if let Some(graph) = &operand.application {
                        let author_source = rejoin_author_id(operand.source_span.source_id)
                            .ok_or_else(|| {
                                invalid(format!("missing selection author for {}", operand.path))
                            })?;
                        let captured = capture_applied_provider_operand(
                            syntax,
                            dense,
                            resolved,
                            files,
                            authors,
                            scope,
                            handle,
                            &name,
                            &operand.path,
                            author_source,
                            graph,
                            &rejoin_by_path,
                        )?;
                        Some(captured)
                    } else {
                        None
                    };
                    Ok(SideTableProviderSelectionIdentity::from_operand(
                        symbol,
                        Box::from(operand.path.as_ref()),
                        application,
                    ))
                };
            for (ordinal, event) in policy.executed.iter().enumerate() {
                if event.request.operation != BuildOperation::ProviderSelection {
                    continue;
                }
                event.request.validate_shape().map_err(invalid)?;
                let [slot, implementation] = event.request.operands.as_ref() else {
                    return Err(invalid("provider selection lost its operands"));
                };
                let applies_to_handoff = handoff_target.is_none_or(|target_name| {
                    event.target.is_none_or(|choice_target| {
                        choice_target.canonical_name() == target_name
                            || choice_target
                                == semantic_vocabulary::source_selections::ProductTarget::Interpreter
                    })
                });
                if !applies_to_handoff {
                    let (slot_target, slot_name) = lookup(slot)?;
                    let Some((_, slot_symbol)) =
                        scope_index.unique_provider_item(slot_target, &slot_name, true)
                    else {
                        return Err(invalid(format!(
                            "{} requires one named Product declaration",
                            slot.path
                        )));
                    };
                    let (provider_target, provider_name) = lookup(implementation)?;
                    let Some((_, provider_symbol)) =
                        scope_index.unique_provider_item(provider_target, &provider_name, false)
                    else {
                        return Err(invalid(format!(
                            "{} requires one named Product declaration",
                            implementation.path
                        )));
                    };
                    if let Some((_, slot_span)) = scope_index.item_in_scope(slot_symbol)
                        && let Some((_, provider_span)) = scope_index.item_in_scope(provider_symbol)
                        && files
                            .get(slot_span.source_id)
                            .map(|file| file.path.as_ref())
                            != files
                                .get(provider_span.source_id)
                                .map(|file| file.path.as_ref())
                    {
                        // Cross-target selections whose implementation lives in a
                        // separate platform source file are never installed by
                        // `CompletedProviderDefaults::admit` (which only retains
                        // non-target defaults when `same_source_as_subject` holds).
                        continue;
                    }
                }
                let selecting = event
                    .selecting_machine
                    .ok_or_else(|| invalid("provider selection lost its author"))?;
                let occurrence = event.request.source_span;
                let (producer, _) = author(selecting, occurrence)?;
                let origin = BuildSelectionOrigin::from_retained_parts(
                    activation.clone(),
                    producer,
                    occurrence.span,
                    Some(ordinal as u64),
                )
                .map_err(invalid)?;
                let slot_identity = provider_operand(slot, true)?;
                let provider_identity = provider_operand(implementation, false)?;
                let provider_scope = provider_declarations::SideTableProviderScope {
                    syntax,
                    dense_index: dense,
                    resolved,
                    sources: files,
                    scope,
                    scope_index: Some(&scope_index),
                };
                let choice = provider_declarations::form_provider_selection_from_side_tables(
                    provider_scope,
                    slot_identity,
                    provider_identity,
                    provider_declarations::ProviderSelectionContext {
                        target: event.target,
                        composition_mode: event.composition.unwrap_or(
                            semantic_vocabulary::source_selections::CompositionMode::Fused,
                        ),
                        source_span: occurrence,
                    },
                )
                .map_err(|error| vec![error])?;
                result.providers.push(
                    provider_declarations::capture_provider_selection_from_side_tables(
                        provider_scope,
                        choice.selection,
                        choice.composition_mode,
                        origin,
                    )
                    .map_err(invalid)?,
                );
            }
        }
        if !policy.native_bindings.is_empty() {
            let mut services =
                native_binding_declarations::BoundaryServices::new(syntax, dense, resolved, files);
            let span_key = |span: SourceSpan| (span.source_id.0, span.span.start, span.span.end);
            let declared_by_span = {
                let mut rows: Vec<((usize, usize, usize), usize)> = policy
                    .declared
                    .iter()
                    .enumerate()
                    .filter(|(_, candidate)| candidate.operation == BuildOperation::NativeBinding)
                    .map(|(declared_index, candidate)| {
                        (span_key(candidate.source_span), declared_index)
                    })
                    .collect();
                rows.sort_unstable_by_key(|&(key, _)| key);
                rows
            };
            let formations_by_span = {
                let mut rows: Vec<(((usize, usize, usize), (usize, usize, usize)), usize)> =
                    formations
                        .iter()
                        .enumerate()
                        .map(|(formation_index, row)| {
                            (
                                (span_key(row.author), span_key(row.request.source_span)),
                                formation_index,
                            )
                        })
                        .collect();
                rows.sort_by_key(|&(key, _)| key);
                rows
            };
            for event in policy.native_bindings {
                if handoff_target.is_some_and(|target| event.target.canonical_name() != target) {
                    continue;
                }
                let request = &event.request;
                request.validate_shape().map_err(invalid)?;
                let [operand] = request.operands.as_ref() else {
                    return Err(invalid("native binding lost its operand"));
                };
                let req_span_key = span_key(request.source_span);
                let declared_start =
                    declared_by_span.partition_point(|&(key, _)| key < req_span_key);
                let is_declared = request.operation == BuildOperation::NativeBinding
                    && declared_by_span[declared_start..]
                        .iter()
                        .take_while(|&&(key, _)| key == req_span_key)
                        .any(|&(_, declared_index)| policy.declared[declared_index] == *request);
                if !is_declared {
                    return Err(invalid("native binding lost its checked formation"));
                }
                let (target, path) = lookup(operand)?;
                let mut selected = services.named(target, &path).map_err(invalid)?;
                let span = selected.span;
                let file = files
                    .file_at(span)
                    .ok_or_else(|| invalid("missing native requirement source"))?;
                let requirement = RetainedDeclaration::from_retained_parts(
                    file.clone(),
                    span.span,
                    SymbolKind::State,
                )
                .map_err(invalid)?;
                let (producer, author_source) =
                    author(event.selecting_machine, request.source_span)?;
                let formation_key = (span_key(event.selecting_machine), req_span_key);
                let formation_start =
                    formations_by_span.partition_point(|&(key, _)| key < formation_key);
                let formation = formations_by_span[formation_start..]
                    .iter()
                    .take_while(|&&(key, _)| key == formation_key)
                    .map(|&(_, formation_index)| &formations[formation_index])
                    .find(|row| {
                        row.request == *request
                            && row.author == event.selecting_machine
                            && row.resolution_stratum == producer.source().resolution_stratum
                    })
                    .ok_or_else(|| {
                        invalid("native binding has no checked author and occurrence")
                    })?;
                let application = if let Some(graph) = &operand.application {
                    let mut anchored_graph = (**graph).clone();
                    let mut missing_author_source = false;
                    anchored_graph.remap_source_spans(|span| {
                        match rejoin_author_id(span.source_id) {
                            Some(rejoined) => SourceSpan::new(rejoined, span.span),
                            None => {
                                missing_author_source = true;
                                span
                            }
                        }
                    });
                    if missing_author_source {
                        return Err(invalid(
                            "native binding application references a source outside the package",
                        ));
                    }
                    let mut callback_anchors = Vec::new();
                    services
                        .apply_arguments_with_anchors(
                            &mut selected,
                            &anchored_graph,
                            author_source,
                            |argument_handle, declaration| {
                                callback_anchors.push((argument_handle, declaration));
                            },
                        )
                        .map_err(invalid)?;
                    for (argument_handle, declaration) in callback_anchors {
                        if anchored_graph.operands.try_get(argument_handle).is_none() {
                            return Err(invalid(
                                "native binding callback operand handle out of bounds",
                            ));
                        }
                        anchored_graph.operands.get_mut(argument_handle).declaration =
                            Some(declaration);
                    }
                    Some(
                        retained_application::capture_from_side_tables(
                            anchored_graph,
                            files,
                            selected.identity().to_owned(),
                        )
                        .map_err(invalid)?,
                    )
                } else {
                    None
                };
                result.intents.push(CapturedNativeIntent {
                    declaration: u32::try_from(result.native.len())
                        .map_err(|_| invalid("too many native declarations"))?,
                    target: event.target,
                    locator: event.locator.clone(),
                });
                result.native.push(CapturedNativeDeclaration {
                    application,
                    source: formation.seal(package).map_err(invalid)?,
                    requirement,
                    requirement_identity: Box::from(selected.identity()),
                    service_declaration: selected.service.commitment(),
                    dependency_alias: None,
                });
            }
        }
        Ok(result)
    }
}

fn capture_service_descriptions_without_materializing(
    source: &StageSource<'_>,
    package: semantic_vocabulary::PackageKeyIdentity,
    activation: &RetainedDeclaration,
    authors: &SourceMap,
) -> Option<PackageHandoffDeclarations> {
    let files = &source.parsed.files;
    let primary = source.parsed.roots.first().copied()?;
    let mut selected_by_path: Vec<(&std::path::Path, &source_admission::SourceFile)> = files
        .selected_files()
        .map(|file| (file.path.as_ref(), file))
        .collect();
    selected_by_path.sort_unstable_by_key(|&(path, _)| path);
    let rejoin_by_path = |original: &source_admission::SourceFile| -> Option<SourceId> {
        let target_path = original.path.as_ref();
        let start = selected_by_path.partition_point(|&(path, _)| path < target_path);
        let mut found = None;
        for &(path, file) in &selected_by_path[start..] {
            if path != target_path {
                break;
            }
            if file.continues_capture_of(original) && found.replace(file.source_id).is_some() {
                return None;
            }
        }
        found
    };
    let activated_file = rejoin_by_path(activation.source())
        .and_then(|id| files.get(id))
        .filter(|file| file.package_identity == Some(package))?;
    RetainedDeclaration::from_retained_parts(
        activated_file.clone(),
        activation.span(),
        activation.kind(),
    )
    .ok()?;

    let service_requests: Vec<&crate::declaration_selection::ProductDeclarationRequest> = source
        .product
        .policy
        .declared
        .iter()
        .filter(|request| request.operation == BuildOperation::ServiceDescription)
        .map(|request| request.as_ref())
        .collect();
    let mut result = PackageHandoffDeclarations {
        providers: Vec::new(),
        native: Vec::new(),
        intents: Vec::new(),
        deferred_services: Vec::new(),
    };
    if service_requests.is_empty() {
        return Some(result);
    }

    // Service requests need only the selected boundary trait headers.
    struct FastBoundaryTrait {
        name: std::sync::Arc<str>,
        source_id: SourceId,
        span: SourceSpan,
        is_public: bool,
        is_generic: bool,
    }
    let mut boundary_traits: Vec<FastBoundaryTrait> = Vec::new();
    for header in source.parsed.declaration_headers(primary).ok()? {
        let crate::DeclarationKind::BoundaryTrait { generic } = header.kind else {
            continue;
        };
        let source_id = header.span.source_id;
        let Some(file) = files.get(source_id) else {
            continue;
        };
        if !files.source_is_selected(source_id) || file.dependency_scope != DependencyScope::Product
        {
            continue;
        }
        boundary_traits.push(FastBoundaryTrait {
            name: std::sync::Arc::from(header.name),
            source_id,
            span: header.span,
            is_public: header.is_public,
            is_generic: generic,
        });
    }

    let mut author_rejoined: Vec<Option<Option<SourceId>>> = Vec::new();
    let mut rejoin_author_id = |author_id: SourceId| -> Option<SourceId> {
        let slot = author_id.0;
        if let Some(Some(resolved_id)) = author_rejoined.get(slot).copied() {
            return resolved_id;
        }
        let original = authors.get(author_id)?;
        let resolved_id = rejoin_by_path(original);
        if author_rejoined.len() <= slot {
            author_rejoined.resize(slot + 1, None);
        }
        author_rejoined[slot] = Some(resolved_id);
        resolved_id
    };

    for request in service_requests {
        request.validate_shape().ok()?;
        let [operand] = request.operands.as_ref() else {
            return None;
        };
        let owner = rejoin_author_id(operand.source_span.source_id)?;
        let occurrence = SourceSpan::new(owner, operand.source_span.span);
        let rejoined_occurrence = files
            .get(occurrence.source_id)
            .and_then(|original| files.rejoined_source_id(original))
            .map_or(occurrence, |source_id| {
                SourceSpan::new(source_id, occurrence.span)
            });
        let occurrence_file = files.file_at(rejoined_occurrence)?;
        let occurrence_package = occurrence_file.package_identity;
        let occurrence_root = &occurrence_file.package_root;
        let locator = semantic_vocabulary::SourceLocator::parse(&operand.path)?;
        let target_source = if let Some(alias) = locator.alias {
            let mut matched = source.parsed.imports.iter().filter_map(|binding| {
                if binding.reference_source() != rejoined_occurrence.source_id {
                    return None;
                }
                let (bound_alias, target) = binding.file_alias_target()?;
                if bound_alias != alias {
                    return None;
                }
                let target_file = files.get(target)?;
                (files.source_is_selected(target)
                    && target_file.dependency_scope == DependencyScope::Product)
                    .then_some(target)
            });
            let target = matched.next()?;
            if matched.next().is_some() {
                return None;
            }
            Some(target)
        } else {
            None
        };
        let mut matched_traits = boundary_traits.iter().filter(|candidate| {
            if candidate.name.as_ref() != locator.declaration {
                return false;
            }
            if target_source.is_some_and(|expected| expected != candidate.source_id) {
                return false;
            }
            let Some(item_file) = files.get(candidate.source_id) else {
                return false;
            };
            let same_package = match (occurrence_package, item_file.package_identity) {
                (Some(left), Some(right)) => left == right,
                (None, None) => {
                    occurrence_root == &item_file.package_root
                        || item_file.package_root.starts_with(occurrence_root)
                        || occurrence_root.as_ref() == std::path::Path::new(".")
                }
                (Some(_), None) | (None, Some(_)) => false,
            };
            same_package || candidate.is_public
        });
        let matched = matched_traits.next()?;
        if matched_traits.next().is_some() || matched.is_generic {
            return None;
        }
        let file = files.get(matched.source_id)?;
        let key = super::super::declarations::boundary_key(file, matched.span).ok()?;
        if let Some((_, previous)) = result
            .deferred_services
            .iter()
            .find(|(path, _)| path.as_ref() == operand.path.as_ref())
        {
            if *previous != key {
                return None;
            }
        } else {
            result
                .deferred_services
                .push((Box::from(operand.path.as_ref()), key));
        }
    }
    Some(result)
}

fn qualified_declaration_identity(
    files: &SourceMap,
    declaration_span: SourceSpan,
    name: &str,
) -> Result<String, Vec<Diagnostic>> {
    let file = files
        .get(declaration_span.source_id)
        .ok_or_else(|| invalid(format!("missing declaration source for `{name}`")))?;
    let filename = file
        .logical_filename()
        .map_err(|_| invalid(format!("missing logical filename for `{name}`")))?;
    let qualified = format!("{filename}::{name}");
    Ok(match file.package_identity {
        Some(package) => {
            application_identity::type_identity::package_declaration_identity(package, &qualified)
        }
        None => qualified,
    })
}

#[derive(Clone, Copy)]
struct TypeSelectionContext<'a> {
    syntax: &'a SyntaxTrees,
    resolved: &'a symbol_resolved_trees::side_table::ResolvedSideTable,
    root_index: &'a SelectionRootIndex,
    files: &'a SourceMap,
    scope: DependencyScope,
}

#[derive(Clone, Copy)]
pub(crate) struct ConformanceApplicationInputs<'a> {
    pub(crate) syntax: &'a SyntaxTrees,
    pub(crate) dense: &'a DenseSyntaxIndex,
    pub(crate) resolved: &'a symbol_resolved_trees::side_table::ResolvedSideTable,
    pub(crate) files: &'a SourceMap,
    pub(crate) scope: DependencyScope,
}

fn resolve_product_type_declaration(
    context: TypeSelectionContext<'_>,
    author_source: SourceId,
    authored_path: &str,
    expected_type_arguments: usize,
    expected_lifetimes: usize,
) -> Result<(SourceSpan, String), Vec<Diagnostic>> {
    let TypeSelectionContext {
        syntax,
        resolved,
        root_index,
        files,
        scope,
    } = context;
    let (target, name) = if authored_path.starts_with('|') {
        super::super::ProductNames {
            sources: files,
            resolved,
        }
        .resolve(author_source, authored_path)
        .map(|(source, resolved_name)| (source, resolved_name.to_owned()))
        .map_err(invalid)?
    } else {
        (None, authored_path.to_owned())
    };
    let mut matches = root_index
        .iter_type_decls_named(&name)
        .filter_map(|handle| {
            let (identifier, lifetime_count, type_param_count) = match syntax.root_item(handle) {
                Item::Data(definition) => (
                    &definition.name,
                    definition.lifetime_parameters.len(),
                    definition.type_parameters.len(),
                ),
                Item::TypeAlias(definition) => (
                    &definition.name,
                    definition.lifetime_parameters.len(),
                    definition.type_parameters.len(),
                ),
                Item::Trait(definition) => (
                    &definition.name,
                    definition.lifetime_parameters.len(),
                    definition.type_parameters.len(),
                ),
                Item::Domain(definition) => (&definition.name, 0, definition.type_parameters.len()),
                _ => return None,
            };
            let span = identifier.source_span();
            let file = files.get(span.source_id)?;
            (identifier.as_str(syntax) == name
                && target.is_none_or(|expected| span.source_id == expected)
                && files.source_is_selected(span.source_id)
                && file.dependency_scope == scope)
                .then_some((span, lifetime_count, type_param_count))
        });
    let (span, lifetime_count, type_param_count) = match (matches.next(), matches.next()) {
        (Some(found), None) => found,
        _ => {
            return Err(invalid(format!(
                "applied provider type argument `{authored_path}` must name one visible Product type declaration"
            )));
        }
    };
    if lifetime_count != expected_lifetimes || type_param_count != expected_type_arguments {
        return Err(invalid(format!(
            "applied provider type argument `{authored_path}` has mismatched static arity"
        )));
    }
    let identity = qualified_declaration_identity(files, span, &name)?;
    Ok((span, identity))
}

// Product selection rejoins the Build and provider source maps. Resolve a
// case against the selected declaration in that map before retaining it.
fn provider_case(
    context: TypeSelectionContext<'_>,
    source: SourceId,
    path: &str,
) -> Option<(
    SourceSpan,
    application_identity::const_value::CanonicalConstValue,
)> {
    use application_identity::const_value::{CanonicalConstValue, DecodedCanonicalConstValue};
    let (carrier, member) = path.rsplit_once("::")?;
    let (span, identity) = resolve_product_type_declaration(context, source, carrier, 0, 0).ok()?;
    let Item::Data(data) = context
        .syntax
        .root_item(context.root_index.item_by_span(span)?)
    else {
        return None;
    };
    let mut cases = context
        .syntax
        .items
        .data_members(data.members)
        .iter()
        .filter_map(|item| {
            let syntax_trees::item::DataMember::Variant(case) = item else {
                return None;
            };
            (case.name.as_str(context.syntax) == member && case.payload.is_empty()).then_some(case)
        });
    let (Some(case), None) = (cases.next(), cases.next()) else {
        return None;
    };
    let decoded = DecodedCanonicalConstValue::Variant {
        type_name: identity.into(),
        case_name: case.name.as_str(context.syntax).into(),
        fields: Vec::new(),
    };
    Some((span, CanonicalConstValue::from_decoded(&decoded, path)?))
}

fn capture_operand_type(
    context: TypeSelectionContext<'_>,
    author_source: SourceId,
    graph: &mut ProductStaticOperandGraph,
    type_handle: arena::Handle<ProductOperandType>,
    allow_const: bool,
    depth: usize,
) -> Result<String, Vec<Diagnostic>> {
    let TypeSelectionContext {
        syntax,
        resolved,
        root_index,
        ..
    } = context;
    if depth > 32 {
        return Err(invalid(
            "applied provider type argument exceeds nesting limit",
        ));
    }
    let node = graph
        .types
        .try_get(type_handle)
        .cloned()
        .ok_or_else(|| invalid("applied provider type argument is missing"))?;
    match node {
        ProductOperandType::CanonicalConst(value) => {
            if !allow_const {
                return Err(invalid(
                    "applied provider type parameter cannot receive a const value",
                ));
            }
            Ok(format!("const({}:{})", value.type_name, value.encoding))
        }
        ProductOperandType::Unit => Ok("()".to_owned()),
        ProductOperandType::Named(name_handle) => {
            let name_text = graph
                .names
                .try_get(name_handle)
                .ok_or_else(|| invalid("applied provider type name is missing"))?
                .text
                .clone();
            if BuiltinTypeAtom::is_builtin_type_spelling(&name_text) {
                return Ok(name_text.into_string());
            }
            let (declaration_span, identity) =
                resolve_product_type_declaration(context, author_source, &name_text, 0, 0)?;
            graph.names.get_mut(name_handle).declaration = Some(declaration_span);
            if let Some(expanded) =
                expand_type_alias_identity(context, declaration_span, &[], depth + 1)
            {
                return Ok(expanded);
            }
            Ok(identity)
        }
        ProductOperandType::Generic {
            name: name_handle,
            lifetimes,
            arguments,
        } => {
            let name_text = graph
                .names
                .try_get(name_handle)
                .ok_or_else(|| invalid("applied provider generic type name is missing"))?
                .text
                .clone();
            let lifetime_names: Vec<String> = graph
                .names
                .span(lifetimes)
                .ok_or_else(|| invalid("applied provider generic lifetimes are missing"))?
                .iter()
                .map(|entry| entry.text.as_ref().to_owned())
                .collect();
            let argument_handles: Vec<_> = graph
                .type_arguments
                .span(arguments)
                .ok_or_else(|| invalid("applied provider generic arguments are missing"))?
                .to_vec();
            let (declaration_span, base_identity) = resolve_product_type_declaration(
                context,
                author_source,
                &name_text,
                argument_handles.len(),
                lifetime_names.len(),
            )?;
            graph.names.get_mut(name_handle).declaration = Some(declaration_span);
            let mut formatted_type_arguments = Vec::with_capacity(argument_handles.len());
            for &arg_handle in &argument_handles {
                formatted_type_arguments.push(capture_operand_type(
                    context,
                    author_source,
                    graph,
                    arg_handle,
                    true,
                    depth + 1,
                )?);
            }
            if let Some(params) = root_index
                .item_by_span(declaration_span)
                .and_then(|handle| match syntax.root_item(handle) {
                    Item::TypeAlias(alias) if alias.name.source_span() == declaration_span => {
                        Some(syntax.items.type_parameters(alias.type_parameters))
                    }
                    Item::Data(data) if data.name.source_span() == declaration_span => {
                        Some(syntax.items.type_parameters(data.type_parameters))
                    }
                    _ => None,
                })
            {
                for (ordinal, &arg_handle) in argument_handles.iter().enumerate() {
                    if let Some(param) = params.get(ordinal)
                        && param.bounds.multiplicity != language_core::Multiplicity::Affine
                        && let Some(arg_node) = graph.types.try_get(arg_handle)
                        && let Some(arg_name_handle) = match arg_node {
                            ProductOperandType::Named(h)
                            | ProductOperandType::Generic { name: h, .. } => Some(*h),
                            ProductOperandType::Invalid
                            | ProductOperandType::Unit
                            | ProductOperandType::Reference { .. }
                            | ProductOperandType::Array { .. }
                            | ProductOperandType::Slice(_)
                            | ProductOperandType::Constrained { .. }
                            | ProductOperandType::Dynamic { .. }
                            | ProductOperandType::CanonicalConst(_)
                            | ProductOperandType::ConstExpression(_) => None,
                        }
                        && let Some(arg_decl_span) = graph
                            .names
                            .try_get(arg_name_handle)
                            .and_then(|entry| entry.declaration)
                        && let Some(arg_data) =
                            root_index.item_by_span(arg_decl_span).and_then(|handle| {
                                let Item::Data(data) = syntax.root_item(handle) else {
                                    return None;
                                };
                                (data.name.source_span() == arg_decl_span).then_some(data)
                            })
                        && arg_data.properties.multiplicity != param.bounds.multiplicity
                    {
                        use language_core::Multiplicity;
                        let actual = match arg_data.properties.multiplicity {
                            Multiplicity::Linear => "`[linear]`",
                            Multiplicity::Affine => "neither `[copy]` nor `[linear]`",
                            Multiplicity::Unrestricted => "`[copy]`",
                        };
                        let required = match param.bounds.multiplicity {
                            Multiplicity::Linear => "linear",
                            Multiplicity::Unrestricted => "copy",
                            Multiplicity::Affine => unreachable!("unconstrained binder"),
                        };
                        let arg_name = arg_data.name.as_str(syntax);
                        let param_name = param.name.as_str(syntax);
                        return Err(invalid(format!(
                            "type argument `{arg_name}` for `{param_name}` has {actual} but the binder requires `[{required}]`"
                        )));
                    }
                }
            }
            if let Some(expanded) = expand_type_alias_identity(
                context,
                declaration_span,
                &formatted_type_arguments,
                depth + 1,
            ) {
                return Ok(expanded);
            }
            let mut formatted_parts = lifetime_names;
            formatted_parts.extend(formatted_type_arguments);
            Ok(format!("{base_identity}<{}>", formatted_parts.join(", ")))
        }
        ProductOperandType::Array { element, length } => {
            let element_identity =
                capture_operand_type(context, author_source, graph, element, false, depth + 1)?;
            let ProductArrayLength::Literal(count) = length else {
                return Err(invalid(
                    "applied provider array type argument requires a resolved constant length",
                ));
            };
            Ok(format!("[{element_identity}; {count}]"))
        }
        ProductOperandType::Slice(element) => {
            let element_identity =
                capture_operand_type(context, author_source, graph, element, false, depth + 1)?;
            Ok(format!("[{element_identity}]"))
        }
        ProductOperandType::Reference {
            referee,
            access,
            lifetime,
        } => {
            let referee_identity =
                capture_operand_type(context, author_source, graph, referee, false, depth + 1)?;
            let lifetime_prefix = match lifetime {
                Some(handle) => {
                    let text: &str = graph
                        .names
                        .try_get(handle)
                        .ok_or_else(|| invalid("applied provider reference lifetime is missing"))?
                        .text
                        .as_ref();
                    format!("{text} ")
                }
                None => String::new(),
            };
            let access_prefix = match access {
                language_core::ReferenceAccess::Shared => "@",
                language_core::ReferenceAccess::Mutable => "@mutable ",
                language_core::ReferenceAccess::WriteOnly => "@write ",
            };
            Ok(format!(
                "{access_prefix}{lifetime_prefix}{referee_identity}"
            ))
        }
        ProductOperandType::Constrained { base, constraints } => {
            let base_identity =
                capture_operand_type(context, author_source, graph, base, false, depth + 1)?;
            let constraint_nodes: Vec<ProductOperandConstraint> = graph
                .constraints
                .span(constraints)
                .ok_or_else(|| invalid("applied provider constraints are missing"))?
                .to_vec();
            if constraint_nodes.is_empty() {
                return Err(invalid(
                    "applied provider constrained type argument has no constraints",
                ));
            }
            let mut formatted_constraints = Vec::with_capacity(constraint_nodes.len());
            for constraint in constraint_nodes {
                match constraint {
                    ProductOperandConstraint::Named(name_handle) => {
                        let name_text = graph
                            .names
                            .try_get(name_handle)
                            .ok_or_else(|| invalid("applied provider domain name is missing"))?
                            .text
                            .clone();
                        let (declaration_span, identity) = resolve_product_type_declaration(
                            context,
                            author_source,
                            &name_text,
                            0,
                            0,
                        )?;
                        graph.names.get_mut(name_handle).declaration = Some(declaration_span);
                        if let Some(base_decl_span) =
                            graph.types.try_get(base).and_then(|node| match node {
                                ProductOperandType::Named(name_handle)
                                | ProductOperandType::Generic {
                                    name: name_handle, ..
                                } => graph
                                    .names
                                    .try_get(*name_handle)
                                    .and_then(|entry| entry.declaration),
                                ProductOperandType::Invalid
                                | ProductOperandType::Unit
                                | ProductOperandType::Reference { .. }
                                | ProductOperandType::Array { .. }
                                | ProductOperandType::Slice(_)
                                | ProductOperandType::Constrained { .. }
                                | ProductOperandType::Dynamic { .. }
                                | ProductOperandType::CanonicalConst(_)
                                | ProductOperandType::ConstExpression(_) => None,
                            })
                            && let Some((_, base_symbol)) = resolved
                                .data_declarations
                                .iter()
                                .find(|row| row.0 == base_decl_span)
                        {
                            let carrier =
                                resolved.domain_carriers.iter().find_map(|&(span, symbol)| {
                                    (span == declaration_span).then_some(symbol)
                                });
                            if carrier != Some(*base_symbol) {
                                return Err(invalid(format!(
                                    "domain `{name_text}` does not qualify `{base_identity}`"
                                )));
                            }
                        }
                        formatted_constraints.push(identity);
                    }
                    ProductOperandConstraint::Arithmetic(domain) => {
                        formatted_constraints.push(format!("arithmetic({domain:?})"));
                    }
                    ProductOperandConstraint::Domain {
                        name: name_handle,
                        arguments,
                    } => {
                        let name_text = graph
                            .names
                            .try_get(name_handle)
                            .ok_or_else(|| invalid("applied provider domain name is missing"))?
                            .text
                            .clone();
                        let argument_handles: Vec<_> = graph
                            .type_arguments
                            .span(arguments)
                            .ok_or_else(|| {
                                invalid("applied provider domain arguments are missing")
                            })?
                            .to_vec();
                        let (declaration_span, base_domain_identity) =
                            resolve_product_type_declaration(
                                context,
                                author_source,
                                &name_text,
                                argument_handles.len(),
                                0,
                            )?;
                        graph.names.get_mut(name_handle).declaration = Some(declaration_span);
                        let mut formatted_arguments = Vec::with_capacity(argument_handles.len());
                        for arg_handle in argument_handles {
                            formatted_arguments.push(capture_operand_type(
                                context,
                                author_source,
                                graph,
                                arg_handle,
                                true,
                                depth + 1,
                            )?);
                        }
                        formatted_constraints.push(format!(
                            "{base_domain_identity}<{}>",
                            formatted_arguments.join(", ")
                        ));
                    }
                    ProductOperandConstraint::Invalid => {
                        return Err(invalid(
                            "applied provider constrained type argument has an invalid constraint",
                        ));
                    }
                }
            }
            formatted_constraints.sort_unstable();
            formatted_constraints.dedup();
            Ok(format!(
                "{base_identity} in {}",
                formatted_constraints.join(" & ")
            ))
        }
        ProductOperandType::Invalid
        | ProductOperandType::Dynamic { .. }
        | ProductOperandType::ConstExpression(_) => Err(invalid(
            "applied provider static argument uses an unsupported or unclosed type form",
        )),
    }
}

pub(crate) fn canonicalize_applied_provider_operand_with_graph(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    files: &SourceMap,
    scope: DependencyScope,
    declaration_handle: syntax_trees::item::ItemHandle,
    declaration_name: &str,
    authored_path: &str,
    author_source: SourceId,
    graph: &ProductStaticOperandGraph,
) -> Result<(ProductStaticOperandGraph, String), Vec<Diagnostic>> {
    let rejoin = |file: &source_admission::SourceFile| Some(file.source_id);
    capture_applied_provider_operand(
        syntax,
        dense,
        resolved,
        files,
        files,
        scope,
        declaration_handle,
        declaration_name,
        authored_path,
        author_source,
        graph,
        &rejoin,
    )
}

pub(crate) fn format_conformance_satisfied_application(
    inputs: ConformanceApplicationInputs<'_>,
    conformance: &syntax_trees::item::ConformanceItem,
    provider_symbol: symbol_resolved_trees::side_table::SymbolId,
    provider_graph: Option<&ProductStaticOperandGraph>,
) -> Option<(symbol_resolved_trees::side_table::SymbolId, String)> {
    let ConformanceApplicationInputs {
        syntax,
        dense,
        resolved,
        files,
        scope,
    } = inputs;
    let root_index = SelectionRootIndex::new(syntax, dense, resolved);
    let conf_source = conformance.trait_name.source_span().source_id;
    let conf_scope = files
        .get(conf_source)
        .map(|file| file.dependency_scope)
        .unwrap_or(scope);
    let (trait_symbol, trait_span, trait_name) = if let Some(trait_symbol) =
        resolved.conformance_trait(provider_symbol)
        && let Some((span, name)) = root_index.item_by_symbol(trait_symbol).and_then(|handle| {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                return None;
            };
            Some((
                definition.name.source_span(),
                definition.name.as_str(syntax),
            ))
        }) {
        (trait_symbol, span, name)
    } else {
        let authored_trait = conformance.trait_name.as_str(syntax);
        let (target_source, leaf_name) = if authored_trait.starts_with('|') {
            super::super::ProductNames {
                sources: files,
                resolved,
            }
            .resolve(conf_source, authored_trait)
            .ok()?
        } else {
            (None, authored_trait)
        };
        let mut matches = root_index
            .iter_type_decls_named(leaf_name)
            .filter_map(|handle| {
                let Item::Trait(definition) = syntax.root_item(handle) else {
                    return None;
                };
                let span = definition.name.source_span();
                let name = definition.name.as_str(syntax);
                let file = files.get(span.source_id)?;
                if name != leaf_name || file.dependency_scope != scope {
                    return None;
                }
                if let Some(expected_source) = target_source
                    && span.source_id != expected_source
                {
                    let expected_file = files.get(expected_source)?;
                    if file.path != expected_file.path {
                        return None;
                    }
                }
                let symbol = resolved.item_symbol(dense, handle)?;
                Some((symbol, span, name))
            });
        let found = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        found
    };
    let trait_base = qualified_declaration_identity(files, trait_span, trait_name).ok()?;
    let conf_parameters = syntax.items.type_parameters(conformance.type_parameters);
    let mut parameter_subst: Vec<(&str, String)> = Vec::new();
    if !conf_parameters.is_empty() {
        let graph = provider_graph?;
        let root_op = graph.operands.try_get(graph.root)?;
        let app = graph.applications.try_get(root_op.application)?;
        let argument_handles = graph.static_arguments.span(app.arguments)?;
        if argument_handles.len() != conf_parameters.len() {
            return None;
        }
        for (&arg_handle, param) in argument_handles.iter().zip(conf_parameters.iter()) {
            let arg_op = graph.operands.try_get(arg_handle)?;
            let formatted = if arg_op.structural_type.is_valid() {
                format_anchored_operand_type(
                    syntax,
                    &root_index,
                    files,
                    graph,
                    arg_op.structural_type,
                    0,
                )?
            } else if let Some(integer) = &arg_op.integer {
                format!("const(integer:{integer:?})")
            } else {
                return None;
            };
            parameter_subst.push((param.name.as_str(syntax), formatted));
        }
    }
    let mut parts: Vec<String> = conformance
        .trait_lifetime_arguments
        .iter()
        .map(|lt| format!("'{}", lt.as_str(syntax)))
        .collect();
    let context = TypeSelectionContext {
        syntax,
        resolved,
        root_index: &root_index,
        files,
        scope: conf_scope,
    };
    for &arg_ref in syntax
        .type_references
        .type_reference_handles(conformance.trait_arguments)
    {
        parts.push(format_syntax_type_ref_identity(
            context,
            dense,
            conf_source,
            arg_ref,
            &parameter_subst,
            0,
        )?);
    }
    if parts.is_empty() {
        Some((trait_symbol, trait_base))
    } else {
        Some((trait_symbol, format!("{trait_base}<{}>", parts.join(", "))))
    }
}

fn expand_type_alias_identity(
    context: TypeSelectionContext<'_>,
    declaration_span: SourceSpan,
    formatted_arguments: &[String],
    depth: usize,
) -> Option<String> {
    let TypeSelectionContext {
        syntax, root_index, ..
    } = context;
    if depth > 32 {
        return None;
    }
    let alias = root_index.item_by_span(declaration_span).and_then(|item| {
        if let Item::TypeAlias(alias) = syntax.root_item(item)
            && alias.name.source_span() == declaration_span
        {
            Some(alias)
        } else {
            None
        }
    })?;
    let parameters = syntax.items.type_parameters(alias.type_parameters);
    if parameters.len() != formatted_arguments.len() {
        return None;
    }
    let parameter_subst: Vec<(&str, String)> = parameters
        .iter()
        .zip(formatted_arguments.iter())
        .map(|(param, arg)| (param.name.as_str(syntax), arg.clone()))
        .collect();
    format_alias_expansion_identity(
        context,
        declaration_span.source_id,
        alias.expansion,
        &parameter_subst,
        depth + 1,
    )
}

fn format_alias_expansion_identity(
    context: TypeSelectionContext<'_>,
    author_source: SourceId,
    handle: syntax_trees::types::TypeReferenceHandle,
    parameter_subst: &[(&str, String)],
    depth: usize,
) -> Option<String> {
    use syntax_trees::types::TypeReferenceNode;
    let syntax = context.syntax;
    if depth > 32 || !handle.is_valid() {
        return None;
    }
    match syntax.type_references.type_reference(handle) {
        TypeReferenceNode::Unit => Some("()".to_owned()),
        TypeReferenceNode::Named(ident) => {
            let name = ident.as_str(syntax);
            if let Some((_, subst)) = parameter_subst.iter().find(|(param, _)| *param == name) {
                return Some(subst.clone());
            }
            if BuiltinTypeAtom::is_builtin_type_spelling(name) {
                return Some(name.to_owned());
            }
            let (declaration_span, id) =
                resolve_product_type_declaration(context, author_source, name, 0, 0).ok()?;
            if let Some(expanded) =
                expand_type_alias_identity(context, declaration_span, &[], depth + 1)
            {
                return Some(expanded);
            }
            Some(id)
        }
        TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments,
            arguments,
        } => {
            let argument_handles = syntax.type_references.type_reference_handles(*arguments);
            let (declaration_span, base_id) = resolve_product_type_declaration(
                context,
                author_source,
                base_name.as_str(syntax),
                argument_handles.len(),
                lifetime_arguments.len(),
            )
            .ok()?;
            let mut formatted_arguments = Vec::with_capacity(argument_handles.len());
            for &arg in argument_handles {
                formatted_arguments.push(format_alias_expansion_identity(
                    context,
                    author_source,
                    arg,
                    parameter_subst,
                    depth + 1,
                )?);
            }
            if let Some(expanded) = expand_type_alias_identity(
                context,
                declaration_span,
                &formatted_arguments,
                depth + 1,
            ) {
                return Some(expanded);
            }
            let mut parts: Vec<String> = lifetime_arguments
                .iter()
                .map(|lt| format!("'{}", lt.as_str(syntax)))
                .collect();
            parts.extend(formatted_arguments);
            Some(format!("{base_id}<{}>", parts.join(", ")))
        }
        TypeReferenceNode::Reference {
            access,
            lifetime,
            referee,
        } => {
            let referee_id = format_alias_expansion_identity(
                context,
                author_source,
                *referee,
                parameter_subst,
                depth + 1,
            )?;
            let lifetime_prefix = lifetime
                .as_ref()
                .map(|lt| format!("'{} ", lt.as_str(syntax)))
                .unwrap_or_default();
            let access_prefix = match access {
                language_core::ReferenceAccess::Shared => "@",
                language_core::ReferenceAccess::Mutable => "@mutable ",
                language_core::ReferenceAccess::WriteOnly => "@write ",
            };
            Some(format!("{access_prefix}{lifetime_prefix}{referee_id}"))
        }
        TypeReferenceNode::Slice {
            element_type: element,
        } => Some(format!(
            "[{}]",
            format_alias_expansion_identity(
                context,
                author_source,
                *element,
                parameter_subst,
                depth + 1
            )?
        )),
        TypeReferenceNode::FixedArray {
            element_type: element,
            length,
        } => {
            let elem = format_alias_expansion_identity(
                context,
                author_source,
                *element,
                parameter_subst,
                depth + 1,
            )?;
            let syntax_trees::types::FixedArrayLength::Literal(count) = length else {
                return None;
            };
            Some(format!("[{elem}; {count}]"))
        }
        TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_) => None,
    }
}

fn format_anchored_operand_type(
    syntax: &SyntaxTrees,
    root_index: &SelectionRootIndex,
    files: &SourceMap,
    graph: &ProductStaticOperandGraph,
    type_handle: arena::Handle<ProductOperandType>,
    depth: usize,
) -> Option<String> {
    if depth > 32 {
        return None;
    }
    let decl_name_for_span = |decl_span: SourceSpan| -> Option<&str> {
        let item = root_index.item_by_span(decl_span)?;
        match syntax.root_item(item) {
            Item::Data(data) if data.name.source_span() == decl_span => {
                Some(data.name.as_str(syntax))
            }
            Item::TypeAlias(alias) if alias.name.source_span() == decl_span => {
                Some(alias.name.as_str(syntax))
            }
            Item::Trait(tr) if tr.name.source_span() == decl_span => Some(tr.name.as_str(syntax)),
            Item::Domain(dom) if dom.name.source_span() == decl_span => {
                Some(dom.name.as_str(syntax))
            }
            Item::Conformance(conf) => conf
                .alias
                .as_ref()
                .filter(|alias| alias.source_span() == decl_span)
                .map(|alias| alias.as_str(syntax)),
            _ => None,
        }
    };
    match graph.types.try_get(type_handle)? {
        ProductOperandType::CanonicalConst(value) => {
            Some(format!("const({}:{})", value.type_name, value.encoding))
        }
        ProductOperandType::Unit => Some("()".to_owned()),
        ProductOperandType::Named(name_handle) => {
            let entry = graph.names.try_get(*name_handle)?;
            if BuiltinTypeAtom::is_builtin_type_spelling(&entry.text) {
                return Some(entry.text.as_ref().to_owned());
            }
            let decl_span = entry.declaration?;
            let declaration_name = decl_name_for_span(decl_span).unwrap_or(entry.text.as_ref());
            qualified_declaration_identity(files, decl_span, declaration_name).ok()
        }
        ProductOperandType::Generic {
            name,
            lifetimes,
            arguments,
        } => {
            let entry = graph.names.try_get(*name)?;
            let decl_span = entry.declaration?;
            let declaration_name = decl_name_for_span(decl_span).unwrap_or(entry.text.as_ref());
            let base_id =
                qualified_declaration_identity(files, decl_span, declaration_name).ok()?;
            let mut parts: Vec<String> = graph
                .names
                .span(*lifetimes)?
                .iter()
                .map(|lt| lt.text.as_ref().to_owned())
                .collect();
            for &arg in graph.type_arguments.span(*arguments)? {
                parts.push(format_anchored_operand_type(
                    syntax,
                    root_index,
                    files,
                    graph,
                    arg,
                    depth + 1,
                )?);
            }
            Some(format!("{base_id}<{}>", parts.join(", ")))
        }
        ProductOperandType::Array { element, length } => {
            let elem = format_anchored_operand_type(
                syntax,
                root_index,
                files,
                graph,
                *element,
                depth + 1,
            )?;
            let ProductArrayLength::Literal(count) = length else {
                return None;
            };
            Some(format!("[{elem}; {count}]"))
        }
        ProductOperandType::Slice(element) => Some(format!(
            "[{}]",
            format_anchored_operand_type(syntax, root_index, files, graph, *element, depth + 1)?
        )),
        ProductOperandType::Reference {
            referee,
            access,
            lifetime,
        } => {
            let referee_id = format_anchored_operand_type(
                syntax,
                root_index,
                files,
                graph,
                *referee,
                depth + 1,
            )?;
            let lifetime_prefix = match lifetime {
                Some(handle) => format!("{} ", graph.names.try_get(*handle)?.text),
                None => String::new(),
            };
            let access_prefix = match access {
                language_core::ReferenceAccess::Shared => "@",
                language_core::ReferenceAccess::Mutable => "@mutable ",
                language_core::ReferenceAccess::WriteOnly => "@write ",
            };
            Some(format!("{access_prefix}{lifetime_prefix}{referee_id}"))
        }
        ProductOperandType::Constrained { base, constraints } => {
            let base_id =
                format_anchored_operand_type(syntax, root_index, files, graph, *base, depth + 1)?;
            let constraint_entries = graph.constraints.span(*constraints)?;
            if constraint_entries.is_empty() {
                return None;
            }
            let mut formatted_constraints = Vec::with_capacity(constraint_entries.len());
            for constraint in constraint_entries {
                match constraint {
                    ProductOperandConstraint::Named(name_handle) => {
                        let entry = graph.names.try_get(*name_handle)?;
                        let decl_span = entry.declaration?;
                        let declaration_name =
                            decl_name_for_span(decl_span).unwrap_or(entry.text.as_ref());
                        formatted_constraints.push(
                            qualified_declaration_identity(files, decl_span, declaration_name)
                                .ok()?,
                        );
                    }
                    ProductOperandConstraint::Arithmetic(domain) => {
                        formatted_constraints.push(format!("arithmetic({domain:?})"));
                    }
                    ProductOperandConstraint::Domain {
                        name: name_handle,
                        arguments,
                    } => {
                        let entry = graph.names.try_get(*name_handle)?;
                        let decl_span = entry.declaration?;
                        let declaration_name =
                            decl_name_for_span(decl_span).unwrap_or(entry.text.as_ref());
                        let base_dom =
                            qualified_declaration_identity(files, decl_span, declaration_name)
                                .ok()?;
                        let mut parts = Vec::new();
                        for &arg in graph.type_arguments.span(*arguments)? {
                            parts.push(format_anchored_operand_type(
                                syntax,
                                root_index,
                                files,
                                graph,
                                arg,
                                depth + 1,
                            )?);
                        }
                        formatted_constraints.push(format!("{base_dom}<{}>", parts.join(", ")));
                    }
                    ProductOperandConstraint::Invalid => return None,
                }
            }
            formatted_constraints.sort_unstable();
            formatted_constraints.dedup();
            Some(format!(
                "{base_id} in {}",
                formatted_constraints.join(" & ")
            ))
        }
        ProductOperandType::Invalid
        | ProductOperandType::Dynamic { .. }
        | ProductOperandType::ConstExpression(_) => None,
    }
}

fn format_syntax_type_ref_identity(
    context: TypeSelectionContext<'_>,
    dense: &DenseSyntaxIndex,
    author_source: SourceId,
    handle: syntax_trees::types::TypeReferenceHandle,
    parameter_subst: &[(&str, String)],
    depth: usize,
) -> Option<String> {
    use syntax_trees::types::TypeReferenceNode;
    let TypeSelectionContext {
        syntax,
        resolved,
        root_index,
        files,
        ..
    } = context;
    if depth > 32 || !handle.is_valid() {
        return None;
    }
    let resolve_symbol_id = |symbol: symbol_resolved_trees::side_table::SymbolId| {
        let item = root_index.item_by_symbol(symbol)?;
        match syntax.root_item(item) {
            Item::Data(data) => Some((data.name.source_span(), data.name.as_str(syntax))),
            Item::TypeAlias(alias) => Some((alias.name.source_span(), alias.name.as_str(syntax))),
            Item::Trait(tr) => Some((tr.name.source_span(), tr.name.as_str(syntax))),
            Item::Conformance(conf) => conf
                .alias
                .as_ref()
                .map(|alias| (alias.source_span(), alias.as_str(syntax))),
            _ => None,
        }
    };
    match syntax.type_references.type_reference(handle) {
        TypeReferenceNode::Unit => Some("()".to_owned()),
        TypeReferenceNode::Named(ident) => {
            let name = ident.as_str(syntax);
            if let Some((_, subst)) = parameter_subst.iter().find(|(param, _)| *param == name) {
                return Some(subst.clone());
            }
            if BuiltinTypeAtom::is_builtin_type_spelling(name) {
                return Some(name.to_owned());
            }
            if let Some((_, value)) = provider_case(context, author_source, name) {
                return Some(format!("const({}:{})", value.type_name, value.encoding));
            }
            if let Some(symbol) = resolved.type_symbol(dense, handle)
                && let Some((span, decl_name)) = resolve_symbol_id(symbol)
            {
                return qualified_declaration_identity(files, span, decl_name).ok();
            }
            resolve_product_type_declaration(context, author_source, name, 0, 0)
                .ok()
                .map(|(_, id)| id)
                .or_else(|| {
                    let mut local = root_index.iter_type_decls_named(name).filter_map(|item| {
                        let (span, decl_name) = match syntax.root_item(item) {
                            Item::Data(data) => (data.name.source_span(), data.name.as_str(syntax)),
                            Item::TypeAlias(alias) => {
                                (alias.name.source_span(), alias.name.as_str(syntax))
                            }
                            Item::Trait(tr) => (tr.name.source_span(), tr.name.as_str(syntax)),
                            Item::Domain(dom) => (dom.name.source_span(), dom.name.as_str(syntax)),
                            _ => return None,
                        };
                        (span.source_id == author_source && decl_name == name)
                            .then_some((span, decl_name))
                    });
                    let (span, decl_name) = local.next()?;
                    local
                        .next()
                        .is_none()
                        .then(|| qualified_declaration_identity(files, span, decl_name).ok())?
                })
        }
        TypeReferenceNode::Generic {
            base_name,
            lifetime_arguments,
            arguments,
        } => {
            let argument_handles = syntax.type_references.type_reference_handles(*arguments);
            let base_id = if let Some(symbol) = resolved.type_symbol(dense, handle)
                && let Some((span, decl_name)) = resolve_symbol_id(symbol)
            {
                qualified_declaration_identity(files, span, decl_name).ok()?
            } else {
                resolve_product_type_declaration(
                    context,
                    author_source,
                    base_name.as_str(syntax),
                    argument_handles.len(),
                    lifetime_arguments.len(),
                )
                .ok()?
                .1
            };
            let mut parts: Vec<String> = lifetime_arguments
                .iter()
                .map(|lt| format!("'{}", lt.as_str(syntax)))
                .collect();
            for &arg in argument_handles {
                parts.push(format_syntax_type_ref_identity(
                    context,
                    dense,
                    author_source,
                    arg,
                    parameter_subst,
                    depth + 1,
                )?);
            }
            Some(format!("{base_id}<{}>", parts.join(", ")))
        }
        TypeReferenceNode::Reference {
            access,
            lifetime,
            referee,
        } => {
            let referee_id = format_syntax_type_ref_identity(
                context,
                dense,
                author_source,
                *referee,
                parameter_subst,
                depth + 1,
            )?;
            let lifetime_prefix = lifetime
                .as_ref()
                .map_or_else(String::new, |lt| format!("'{} ", lt.as_str(syntax)));
            let access_prefix = match access {
                language_core::ReferenceAccess::Shared => "@",
                language_core::ReferenceAccess::Mutable => "@mutable ",
                language_core::ReferenceAccess::WriteOnly => "@write ",
            };
            Some(format!("{access_prefix}{lifetime_prefix}{referee_id}"))
        }
        TypeReferenceNode::Slice { element_type } => Some(format!(
            "[{}]",
            format_syntax_type_ref_identity(
                context,
                dense,
                author_source,
                *element_type,
                parameter_subst,
                depth + 1,
            )?
        )),
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let elem = format_syntax_type_ref_identity(
                context,
                dense,
                author_source,
                *element_type,
                parameter_subst,
                depth + 1,
            )?;
            match length {
                syntax_trees::types::FixedArrayLength::Literal(count) => {
                    Some(format!("[{elem}; {count}]"))
                }
                syntax_trees::types::FixedArrayLength::Expression(length_ref) => {
                    if let TypeReferenceNode::ConstExpression(expr) =
                        syntax.type_references.type_reference(*length_ref)
                        && let syntax_trees::expression::ExpressionNode::Integer(lit) =
                            syntax.expressions.expression(*expr)
                        && let Some(count) = lit.value_u64()
                    {
                        Some(format!("[{elem}; {count}]"))
                    } else {
                        None
                    }
                }
                syntax_trees::types::FixedArrayLength::ConstParameter(_)
                | syntax_trees::types::FixedArrayLength::ConstCall(_) => None,
            }
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let base_id = format_syntax_type_ref_identity(
                context,
                dense,
                author_source,
                *base_type,
                parameter_subst,
                depth + 1,
            )?;
            let constraint_list = syntax.type_references.constraints(*constraints);
            if constraint_list.is_empty() {
                return None;
            }
            let mut formatted_constraints = Vec::with_capacity(constraint_list.len());
            for constraint in constraint_list {
                let name_text = constraint.name.as_str(syntax);
                let argument_handles = syntax
                    .type_references
                    .type_reference_handles(constraint.arguments);
                let dom_id = resolve_product_type_declaration(
                    context,
                    author_source,
                    name_text,
                    argument_handles.len(),
                    0,
                )
                .ok()
                .map(|(_, id)| id)
                .or_else(|| {
                    let mut local =
                        root_index
                            .iter_type_decls_named(name_text)
                            .filter_map(|item| {
                                let Item::Domain(dom) = syntax.root_item(item) else {
                                    return None;
                                };
                                let span = dom.name.source_span();
                                let decl_name = dom.name.as_str(syntax);
                                (span.source_id == author_source
                                    && decl_name == name_text
                                    && dom.type_parameters.len() == argument_handles.len())
                                .then_some((span, decl_name))
                            });
                    let (span, decl_name) = local.next()?;
                    local
                        .next()
                        .is_none()
                        .then(|| qualified_declaration_identity(files, span, decl_name).ok())?
                })?;
                if argument_handles.is_empty() {
                    formatted_constraints.push(dom_id);
                } else {
                    let mut parts = Vec::with_capacity(argument_handles.len());
                    for &arg in argument_handles {
                        parts.push(format_syntax_type_ref_identity(
                            context,
                            dense,
                            author_source,
                            arg,
                            parameter_subst,
                            depth + 1,
                        )?);
                    }
                    formatted_constraints.push(format!("{dom_id}<{}>", parts.join(", ")));
                }
            }
            formatted_constraints.sort_unstable();
            formatted_constraints.dedup();
            Some(format!(
                "{base_id} in {}",
                formatted_constraints.join(" & ")
            ))
        }
        TypeReferenceNode::ConstExpression(expr) => match syntax.expressions.expression(*expr) {
            syntax_trees::expression::ExpressionNode::Integer(lit) => {
                Some(format!("const(integer:{lit:?})"))
            }
            syntax_trees::expression::ExpressionNode::Name {
                members,
                application: None,
            } => {
                let [single] = syntax.expressions.identifier_path_members(*members) else {
                    return None;
                };
                let name = single.as_str(syntax);
                parameter_subst
                    .iter()
                    .find(|(param, _)| *param == name)
                    .map(|(_, subst)| subst.clone())
            }
            _ => None,
        },
        TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::SomeOpening(_) => None,
    }
}

fn capture_applied_provider_operand(
    syntax: &SyntaxTrees,
    _dense: &DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    files: &SourceMap,
    authors: &SourceMap,
    scope: DependencyScope,
    declaration_handle: syntax_trees::item::ItemHandle,
    declaration_name: &str,
    authored_path: &str,
    author_source: SourceId,
    graph: &ProductStaticOperandGraph,
    rejoin: &impl Fn(&source_admission::SourceFile) -> Option<SourceId>,
) -> Result<(ProductStaticOperandGraph, String), Vec<Diagnostic>> {
    let (declaration_span, lifetime_parameters, type_parameters): (
        SourceSpan,
        &[syntax_trees::identifier::Identifier],
        &[TypeParameter],
    ) = match syntax.root_item(declaration_handle) {
        Item::Trait(definition) => (
            definition.name.source_span(),
            &definition.lifetime_parameters,
            syntax.items.type_parameters(definition.type_parameters),
        ),
        Item::Machine(machine) => (
            machine.name.source_span(),
            &machine.lifetime_parameters,
            syntax.items.type_parameters(machine.type_parameters),
        ),
        Item::Conformance(record) => {
            let alias = record.alias.as_ref().ok_or_else(|| {
                invalid(format!(
                    "{authored_path} requires one named Product declaration"
                ))
            })?;
            (
                alias.source_span(),
                &record.lifetime_parameters,
                syntax.items.type_parameters(record.type_parameters),
            )
        }
        _ => {
            return Err(invalid(format!(
                "{authored_path} requires one named Product declaration"
            )));
        }
    };
    if lifetime_parameters.is_empty() && type_parameters.is_empty() {
        return Err(invalid(format!(
            "{authored_path} takes no static arguments"
        )));
    }
    // Remap every authored span in the static operand graph to the rejoined
    // `SourceMap` before validating arity and anchoring nested type declarations.
    let mut captured_graph = graph.clone();
    let mut missing_source = false;
    captured_graph.remap_source_spans(|span| {
        let Some(rejoined_id) = authors.file_at(span).and_then(rejoin) else {
            missing_source = true;
            return span;
        };
        SourceSpan::new(rejoined_id, span.span)
    });
    if missing_source {
        return Err(invalid(format!(
            "applied provider selection `{authored_path}` lost its authored source file"
        )));
    }
    let root_handle = captured_graph.root;
    let application_handle = captured_graph
        .operands
        .try_get(root_handle)
        .ok_or_else(|| {
            invalid(format!(
                "applied provider `{authored_path}` lost its root operand"
            ))
        })?
        .application;
    let application = captured_graph
        .applications
        .try_get(application_handle)
        .cloned()
        .ok_or_else(|| {
            invalid(format!(
                "applied provider `{authored_path}` lost its static application"
            ))
        })?;
    if application.member.is_valid() {
        return Err(invalid(format!(
            "applied provider `{authored_path}` cannot select a member"
        )));
    }
    let lifetime_names: Vec<String> = captured_graph
        .names
        .span(application.lifetimes)
        .ok_or_else(|| {
            invalid(format!(
                "applied provider `{authored_path}` lost its lifetime arguments"
            ))
        })?
        .iter()
        .map(|entry| entry.text.as_ref().to_owned())
        .collect();
    let argument_handles: Vec<_> = captured_graph
        .static_arguments
        .span(application.arguments)
        .ok_or_else(|| {
            invalid(format!(
                "applied provider `{authored_path}` lost its static arguments"
            ))
        })?
        .to_vec();
    if lifetime_names.len() != lifetime_parameters.len()
        || argument_handles.len() != type_parameters.len()
    {
        return Err(vec![
            Diagnostic::error(format!(
                "`{authored_path}` takes {} static argument(s) and this provider choice gives it {}",
                lifetime_parameters.len() + type_parameters.len(),
                lifetime_names.len() + argument_handles.len(),
            ))
            .with_refusal_kind(DriverRefusalKind::ProviderApplicationMismatch),
        ]);
    }
    captured_graph.operands.get_mut(root_handle).declaration = Some(declaration_span);
    let mut formatted_parts = lifetime_names;
    let mut root_index: Option<SelectionRootIndex> = None;
    for (&arg_handle, parameter) in argument_handles.iter().zip(type_parameters.iter()) {
        let argument_operand = captured_graph
            .operands
            .try_get(arg_handle)
            .cloned()
            .ok_or_else(|| invalid("applied provider static argument is missing"))?;
        match &parameter.kind {
            TypeParameterKind::Const { type_reference } => {
                let expected_type_name = if type_reference.is_valid() {
                    match syntax.type_references.type_reference(*type_reference) {
                        syntax_trees::types::TypeReferenceNode::Named(ident) => {
                            Some(ident.as_str(syntax))
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                let param_name = parameter.name.as_str(syntax);
                if argument_operand.structural_type.is_valid() {
                    if let Some(ProductOperandType::Named(name)) = captured_graph
                        .types
                        .try_get(argument_operand.structural_type)
                    {
                        let context = TypeSelectionContext {
                            syntax,
                            resolved,
                            files,
                            scope,
                            root_index: root_index
                                .get_or_insert_with(|| SelectionRootIndex::from_spans(syntax)),
                        };
                        let path = &captured_graph.names.get(*name).text;
                        let (span, value) = provider_case(context, author_source, path)
                            .ok_or_else(|| {
                                invalid(format!(
                                    "expected a closed constant for `{param_name}`, found `{path}`"
                                ))
                            })?;
                        let expected = expected_type_name
                            .ok_or_else(|| invalid("missing case parameter type"))?;
                        let (expected_span, _) = resolve_product_type_declaration(
                            context,
                            parameter.name.source_span().source_id,
                            expected,
                            0,
                            0,
                        )?;
                        if span != expected_span {
                            return Err(invalid(format!(
                                "case `{path}` does not belong to `{expected}`"
                            )));
                        }
                        formatted_parts
                            .push(format!("const({}:{})", value.type_name, value.encoding));
                        captured_graph.operands.get_mut(arg_handle).declaration = Some(span);
                        *captured_graph
                            .types
                            .get_mut(argument_operand.structural_type) =
                            ProductOperandType::CanonicalConst(value);
                        continue;
                    }
                    let Some(ProductOperandType::CanonicalConst(value)) = captured_graph
                        .types
                        .try_get(argument_operand.structural_type)
                    else {
                        return Err(invalid(format!(
                            "const parameter in `{authored_path}` requires an evaluated constant value"
                        )));
                    };
                    if let Some(expected) = expected_type_name
                        && &*value.type_name != expected
                    {
                        let literal_text = match value.decode_encoding() {
                            Some(
                                application_identity::const_value::DecodedCanonicalConstValue::Integer {
                                    value: int_val,
                                    ..
                                },
                            ) => int_val.to_string(),
                            _ => value.encoding.to_string(),
                        };
                        return Err(invalid(format!(
                            "cannot supply the value parameter `{param_name}` of type `{expected}` the literal `{literal_text}` of type `{}`",
                            value.type_name
                        )));
                    }
                    formatted_parts.push(format!("const({}:{})", value.type_name, value.encoding));
                } else if let Some(integer) = &argument_operand.integer {
                    if let Some(expected) = expected_type_name
                        && let Some(landing) = integer.landing()
                    {
                        let actual_name = landing.landed_type.name();
                        if actual_name != expected {
                            return Err(invalid(format!(
                                "cannot supply the value parameter `{param_name}` of type `{expected}` the literal `{}` of type `{actual_name}`",
                                integer.canonical_spelling()
                            )));
                        }
                    }
                    formatted_parts.push(format!("const(integer:{integer:?})"));
                } else {
                    return Err(invalid(format!(
                        "const parameter in `{authored_path}` requires an evaluated constant value"
                    )));
                }
            }
            TypeParameterKind::Type => {
                if argument_operand.structural_type.is_valid() {
                    let root_index =
                        root_index.get_or_insert_with(|| SelectionRootIndex::from_spans(syntax));
                    let context = TypeSelectionContext {
                        syntax,
                        resolved,
                        root_index,
                        files,
                        scope,
                    };
                    let formatted = capture_operand_type(
                        context,
                        author_source,
                        &mut captured_graph,
                        argument_operand.structural_type,
                        false,
                        0,
                    )?;
                    formatted_parts.push(formatted);
                } else {
                    return Err(invalid(format!(
                        "type parameter in `{authored_path}` requires a closed type argument"
                    )));
                }
            }
            _ => {
                return Err(invalid(format!(
                    "applied provider `{authored_path}` uses an unsupported static parameter kind"
                )));
            }
        }
    }
    let base_identity = qualified_declaration_identity(files, declaration_span, declaration_name)?;
    let full_identity = format!("{base_identity}<{}>", formatted_parts.join(", "));
    Ok((captured_graph, full_identity))
}

impl crate::InterpretedProviderSelections {
    /// Resolve and capture interpreter-targeted Build provider selections for an
    /// immediate returned successor Build over frozen `SyntaxTrees` and Stage 02
    /// side-tables.
    pub fn capture_for_successor(
        parsed: &crate::ParsedStageSources,
        activation: Option<&RetainedDeclaration>,
        executed: &[crate::declaration_selection::ExecutedProductSelection],
        timings: &mut crate::CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        if !executed
            .iter()
            .any(|event| event.request.operation == BuildOperation::ProviderSelection)
        {
            return Ok(Self::default());
        }
        let activation = activation
            .ok_or_else(|| invalid("successor provider selection lost its Build activation"))?;
        let mut parsed = parsed.clone();
        parsed.syntax.materialize_all_deferred(timings)?;
        let syntax = std::sync::Arc::unwrap_or_clone(parsed.syntax.trees);
        let files = parsed.files;
        let resolution = syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
            syntax,
            sources: Some(std::sync::Arc::clone(&files)),
            top_level_bindings: parsed.imports,
        };
        let indexed = syntax_trees_to_symbol_resolved_trees::index_product_declarations(resolution);
        if !indexed.is_ok() {
            return Err(indexed
                .side_table
                .refusals()
                .iter()
                .map(|refusal| {
                    Diagnostic::error(format!(
                        "successor provider resolution refused ({:?})",
                        refusal.kind
                    ))
                    .with_source_span(refusal.span)
                })
                .collect());
        }
        let syntax = &indexed.ast;
        let dense = &indexed.dense_index;
        let resolved = &indexed.side_table;
        let files = files.as_ref();
        let rejoin = |original: &source_admission::SourceFile| {
            let mut matches = files
                .selected_files()
                .filter(|file| file.continues_capture_of(original));
            let first = matches.next()?;
            matches.next().is_none().then_some(first.source_id)
        };
        let activated_file = rejoin(activation.source())
            .and_then(|id| files.get(id))
            .ok_or_else(|| invalid("successor provider activation lost its source file"))?;
        let activation = RetainedDeclaration::from_retained_parts(
            activated_file.clone(),
            activation.span(),
            activation.kind(),
        )
        .map_err(invalid)?;

        let lookup = |operand: &ProductDeclarationOperand| -> Result<(Option<SourceId>, String), Vec<Diagnostic>> {
            if !operand.path.starts_with('|') {
                return Ok((None, operand.path.as_ref().to_owned()));
            }
            super::super::ProductNames {
                sources: files,
                resolved,
            }
            .resolve(operand.source_span.source_id, &operand.path)
            .map(|(source, path)| (source, path.to_owned()))
            .map_err(invalid)
        };
        let provider_operand_index = executed
            .iter()
            .any(|event| event.request.operation == BuildOperation::ProviderSelection)
            .then(|| {
                let mut index =
                    crate::compile_product::policy::declaration_lookup::RootNameIndex::new();
                for &handle in syntax.root_item_handles() {
                    let identifier = match syntax.root_item(handle) {
                        Item::Trait(definition) if definition.is_boundary => &definition.name,
                        Item::Machine(machine) if machine.boundary => &machine.name,
                        Item::Conformance(record) => match record.alias.as_ref() {
                            Some(alias) => alias,
                            None => continue,
                        },
                        Item::Capability(_)
                        | Item::Const(_)
                        | Item::Data(_)
                        | Item::Domain(_)
                        | Item::Measure(_)
                        | Item::Package(_)
                        | Item::Use(_)
                        | Item::Machine(_)
                        | Item::Trait(_)
                        | Item::TypeAlias(_) => continue,
                    };
                    if files.source_is_selected(identifier.source_span().source_id) {
                        index.insert(identifier.as_str(syntax), handle);
                    }
                }
                index
            });
        let resolve_operand = |operand: &ProductDeclarationOperand,
                               subject: bool|
         -> Result<
            (SideTableProviderSelectionIdentity, DependencyScope),
            Vec<Diagnostic>,
        > {
            let (target, name) = lookup(operand)?;
            let scope = target
                .and_then(|id| files.get(id))
                .map(|file| file.dependency_scope)
                .unwrap_or(DependencyScope::Product);
            let mut candidates = provider_operand_index
                .as_ref()
                .into_iter()
                .flat_map(|index| index.iter_named(&name))
                .filter_map(|handle| {
                    let identifier = match syntax.root_item(handle) {
                        Item::Trait(definition) if subject && definition.is_boundary => {
                            &definition.name
                        }
                        Item::Machine(machine) if subject && machine.boundary => &machine.name,
                        Item::Conformance(record) if !subject => record.alias.as_ref()?,
                        _ => return None,
                    };
                    let id = identifier.source_span().source_id;
                    (identifier.as_str(syntax) == name
                        && target.is_none_or(|expected| id == expected)
                        && files.get(id)?.dependency_scope == scope)
                        .then(|| {
                            resolved
                                .item_symbol(dense, handle)
                                .map(|symbol| (handle, symbol))
                        })
                        .flatten()
                });
            let (handle, symbol) = match (candidates.next(), candidates.next()) {
                (Some(found), None) => found,
                _ => {
                    return Err(invalid(format!(
                        "{} requires one named Product declaration",
                        operand.path
                    )));
                }
            };
            let application = if let Some(graph) = &operand.application {
                let captured = capture_applied_provider_operand(
                    syntax,
                    dense,
                    resolved,
                    files,
                    files,
                    scope,
                    handle,
                    &name,
                    &operand.path,
                    operand.source_span.source_id,
                    graph,
                    &rejoin,
                )?;
                Some(captured)
            } else {
                None
            };
            Ok((
                SideTableProviderSelectionIdentity::from_operand(
                    symbol,
                    Box::from(operand.path.as_ref()),
                    application,
                ),
                scope,
            ))
        };

        let mut overrides = Vec::new();
        for (ordinal, event) in executed.iter().enumerate() {
            if event.request.operation != BuildOperation::ProviderSelection {
                continue;
            }
            event.request.validate_shape().map_err(invalid)?;
            let [slot, implementation] = event.request.operands.as_ref() else {
                return Err(invalid("provider selection lost its operands"));
            };
            let selecting = event
                .selecting_machine
                .ok_or_else(|| invalid("provider selection lost its author"))?;
            let occurrence = event.request.source_span;
            let producer_file = files
                .file_at(selecting)
                .filter(|file| {
                    files.source_is_selected(selecting.source_id)
                        && selecting.source_id == occurrence.source_id
                        && file
                            .source
                            .get(occurrence.span.start..occurrence.span.end)
                            .is_some()
                })
                .ok_or_else(|| invalid("Build selection lost its author file"))?;
            let producer = RetainedDeclaration::from_retained_parts(
                producer_file.clone(),
                selecting.span,
                SymbolKind::Machine,
            )
            .map_err(invalid)?;
            let origin = BuildSelectionOrigin::from_retained_parts(
                activation.clone(),
                producer,
                occurrence.span,
                Some(ordinal as u64),
            )
            .map_err(invalid)?;
            let (slot_identity, slot_scope) = resolve_operand(slot, true)?;
            let (provider_identity, _provider_scope) = resolve_operand(implementation, false)?;
            let provider_scope = provider_declarations::SideTableProviderScope {
                syntax,
                dense_index: dense,
                resolved,
                sources: files,
                scope: slot_scope,
                scope_index: None,
            };
            let choice = provider_declarations::form_provider_selection_from_side_tables(
                provider_scope,
                slot_identity,
                provider_identity,
                provider_declarations::ProviderSelectionContext {
                    target: event.target,
                    composition_mode: event
                        .composition
                        .unwrap_or(semantic_vocabulary::source_selections::CompositionMode::Fused),
                    source_span: occurrence,
                },
            )
            .map_err(|error| vec![error])?;
            let retained = provider_declarations::capture_provider_selection_from_side_tables(
                provider_scope,
                choice.selection,
                choice.composition_mode,
                origin,
            )
            .map_err(invalid)?;
            if !overrides.contains(&retained) {
                overrides.push(retained);
            }
        }
        Ok(Self {
            overrides,
            defaults: Vec::new(),
        })
    }
}

pub(crate) fn validate_native_access_provider_arguments(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    files: &SourceMap,
    conformance: &syntax_trees::item::ConformanceItem,
    provider_graph: Option<&ProductStaticOperandGraph>,
) -> Result<(), Diagnostic> {
    use arena::Handle;
    use symbol_resolved_trees::declaration_selection::product_operands::{
        ProductOperandConstraint, ProductOperandType, ProductStaticOperand,
    };
    use syntax_trees::types::TypeReferenceNode;

    let Some(alias) = conformance.alias.as_ref() else {
        return Ok(());
    };
    if alias.as_str(syntax) != "NativeAccess" {
        return Ok(());
    }
    if !files
        .get(conformance.trait_name.source_span().source_id)
        .is_some_and(|file| file.origin == source_files::SourceOrigin::Toolchain)
    {
        return Ok(());
    }
    let Some(graph) = provider_graph else {
        return Ok(());
    };
    let Some(root_op) = graph.operands.try_get(graph.root) else {
        return Ok(());
    };
    let Some(app) = graph.applications.try_get(root_op.application) else {
        return Ok(());
    };
    let Some(arg_handles) = graph.static_arguments.span(app.arguments) else {
        return Ok(());
    };
    if arg_handles.len() != 4 {
        return Ok(());
    }

    let root_index = SelectionRootIndex::new(syntax, dense, resolved);
    let find_item_by_span = |decl_span: SourceSpan| -> Option<(
        syntax_trees::item::ItemHandle,
        symbol_resolved_trees::side_table::SymbolId,
    )> {
        let handle = root_index.item_by_span(decl_span)?;
        Some((handle, resolved.item_symbol(dense, handle)?))
    };

    let find_item_by_symbol = |symbol: symbol_resolved_trees::side_table::SymbolId|
     -> Option<syntax_trees::item::ItemHandle> {
        root_index.item_by_symbol(symbol)
    };

    let resolve_named_decl_in_source = |author_source: SourceId,
                                        authored_path: &str,
                                        expected_type_arguments: usize,
                                        expected_lifetimes: usize|
     -> Option<(
        syntax_trees::item::ItemHandle,
        symbol_resolved_trees::side_table::SymbolId,
    )> {
        let scope = files.get(author_source)?.dependency_scope;
        if authored_path.starts_with('|') {
            let context = TypeSelectionContext {
                syntax,
                resolved,
                root_index: &root_index,
                files,
                scope,
            };
            let (decl_span, _) = resolve_product_type_declaration(
                context,
                author_source,
                authored_path,
                expected_type_arguments,
                expected_lifetimes,
            )
            .ok()?;
            return find_item_by_span(decl_span);
        }
        let mut matches = root_index
            .iter_type_decls_named(authored_path)
            .filter_map(|handle| {
                let (identifier, lifetime_count, type_param_count) = match syntax.root_item(handle)
                {
                    Item::Data(definition) => (
                        &definition.name,
                        definition.lifetime_parameters.len(),
                        definition.type_parameters.len(),
                    ),
                    Item::TypeAlias(definition) => (
                        &definition.name,
                        definition.lifetime_parameters.len(),
                        definition.type_parameters.len(),
                    ),
                    Item::Trait(definition) => (
                        &definition.name,
                        definition.lifetime_parameters.len(),
                        definition.type_parameters.len(),
                    ),
                    Item::Domain(definition) => {
                        (&definition.name, 0, definition.type_parameters.len())
                    }
                    _ => return None,
                };
                let span = identifier.source_span();
                (span.source_id == author_source
                    && identifier.as_str(syntax) == authored_path
                    && lifetime_count == expected_lifetimes
                    && type_param_count == expected_type_arguments)
                    .then(|| resolved.item_symbol(dense, handle).map(|sym| (handle, sym)))
                    .flatten()
            });
        let first = matches.next()?;
        matches.next().is_none().then_some(first)
    };

    // `PackageHandoffDeclarations::capture` runs `index_product_declarations`
    // without resolving type references inside alias bodies, so fall back to
    // source-anchored declaration lookup when `resolved.type_symbol` is absent.
    let resolve_type_ref_symbol =
        |handle: syntax_trees::types::TypeReferenceHandle| -> Option<symbol_resolved_trees::side_table::SymbolId> {
            if let Some(sym) = resolved.type_symbol(dense, handle) {
                return Some(sym);
            }
            match syntax.type_references.type_reference(handle) {
                TypeReferenceNode::Named(ident) => resolve_named_decl_in_source(
                    ident.source_span().source_id,
                    ident.as_str(syntax),
                    0,
                    0,
                )
                .map(|(_, sym)| sym),
                TypeReferenceNode::Generic {
                    base_name,
                    arguments,
                    lifetime_arguments,
                    ..
                } => resolve_named_decl_in_source(
                    base_name.source_span().source_id,
                    base_name.as_str(syntax),
                    syntax.type_references.type_reference_handles(*arguments).len(),
                    lifetime_arguments.len(),
                )
                .map(|(_, sym)| sym),
                _ => None,
            }
        };

    let unwrap_alias_type_ref =
        |mut handle: syntax_trees::types::TypeReferenceHandle| -> syntax_trees::types::TypeReferenceHandle {
            for _ in 0..16 {
                if !handle.is_valid() {
                    break;
                }
                if let TypeReferenceNode::Named(_) = syntax.type_references.type_reference(handle)
                    && let Some(sym) = resolve_type_ref_symbol(handle)
                    && let Some(item) = find_item_by_symbol(sym)
                    && let Item::TypeAlias(alias_def) = syntax.root_item(item)
                    && alias_def.type_parameters.is_empty()
                {
                    let next = if alias_def.expansion.is_valid() {
                        alias_def.expansion
                    } else {
                        alias_def.authored_expansion
                    };
                    if next.is_valid() {
                        handle = next;
                        continue;
                    }
                }
                break;
            }
            handle
        };

    let unwrap_operand_to_alias_ref =
        |type_handle: Handle<ProductOperandType>| -> Option<syntax_trees::types::TypeReferenceHandle> {
            let op_ty = graph.types.try_get(type_handle)?;
            if let ProductOperandType::Named(name_handle) = op_ty
                && let Some(entry) = graph.names.try_get(*name_handle)
                && let Some(decl_span) = entry.declaration
                && let Some((item_handle, _)) = find_item_by_span(decl_span)
                && let Item::TypeAlias(alias_def) = syntax.root_item(item_handle)
                && alias_def.type_parameters.is_empty()
            {
                let exp = if alias_def.expansion.is_valid() {
                    alias_def.expansion
                } else {
                    alias_def.authored_expansion
                };
                if exp.is_valid() {
                    return Some(unwrap_alias_type_ref(exp));
                }
            }
            None
        };

    let resolve_operand_symbol =
        |type_handle: Handle<ProductOperandType>| -> Option<symbol_resolved_trees::side_table::SymbolId> {
            if let Some(expanded) = unwrap_operand_to_alias_ref(type_handle) {
                return resolve_type_ref_symbol(expanded);
            }
            let op_ty = graph.types.try_get(type_handle)?;
            match op_ty {
                ProductOperandType::Named(name_handle)
                | ProductOperandType::Generic {
                    name: name_handle, ..
                } => {
                    let decl_span = graph.names.try_get(*name_handle)?.declaration?;
                    Some(find_item_by_span(decl_span)?.1)
                }
                _ => None,
            }
        };

    let authored_operand_text = |arg_handle: Handle<ProductStaticOperand>| -> String {
        let Some(operand) = graph.operands.try_get(arg_handle) else {
            return "<unknown>".to_owned();
        };
        if let Some(ProductOperandType::Named(name_handle)) =
            graph.types.try_get(operand.structural_type)
            && let Some(entry) = graph.names.try_get(*name_handle)
        {
            return entry.text.as_ref().to_owned();
        }
        if let Some(entries) = graph.names.span(operand.path)
            && !entries.is_empty()
        {
            return entries
                .iter()
                .map(|entry| entry.text.as_ref())
                .collect::<Vec<_>>()
                .join("::");
        }
        "<unknown>".to_owned()
    };

    let p_op = graph.operands.try_get(arg_handles[0]);
    let t_op = graph.operands.try_get(arg_handles[1]);
    let s_op = graph.operands.try_get(arg_handles[2]);
    let (Some(p_op), Some(t_op), Some(s_op)) = (p_op, t_op, s_op) else {
        return Ok(());
    };
    let t_authored = authored_operand_text(arg_handles[1]);
    let s_authored = authored_operand_text(arg_handles[2]);
    let t_symbol = resolve_operand_symbol(t_op.structural_type);

    // A storage alias may forward a parameter other than the first. Follow
    // its resolved constructor and project the stored parameter back through
    // each application. Cycles and missing declarations have no projection.
    let storage_parameter = |mut constructor, mut arity| {
        let mut projections = Vec::new();
        while !resolved.layout_storage_symbols.contains(&constructor) {
            if projections.len() >= syntax.root_item_handles().len() {
                return None;
            }
            let Item::TypeAlias(alias) = syntax.root_item(find_item_by_symbol(constructor)?) else {
                return None;
            };
            let parameters = syntax.items.type_parameters(alias.type_parameters);
            if parameters.len() != arity {
                return None;
            }
            let expansion = if alias.expansion.is_valid() {
                alias.expansion
            } else {
                alias.authored_expansion
            };
            let TypeReferenceNode::Generic { arguments, .. } =
                syntax.type_references.type_reference(expansion)
            else {
                return None;
            };
            let arguments = syntax.type_references.type_reference_handles(*arguments);
            projections.push((parameters, arguments));
            constructor = resolve_type_ref_symbol(expansion)?;
            arity = arguments.len();
        }
        if arity != 2 {
            return None;
        }
        let mut ordinal = 0usize;
        for (parameters, arguments) in projections.into_iter().rev() {
            let TypeReferenceNode::Named(name) = syntax
                .type_references
                .type_reference(*arguments.get(ordinal)?)
            else {
                return None;
            };
            ordinal = parameters
                .iter()
                .position(|parameter| parameter.name.as_str(syntax) == name.as_str(syntax))?;
        }
        Some(ordinal)
    };
    let storage_stored = if let Some(expanded) = unwrap_operand_to_alias_ref(s_op.structural_type) {
        match syntax.type_references.type_reference(expanded) {
            TypeReferenceNode::Generic { arguments, .. } => {
                let args = syntax.type_references.type_reference_handles(*arguments);
                let first = resolve_type_ref_symbol(expanded)
                    .and_then(|symbol| storage_parameter(symbol, args.len()))
                    .and_then(|ordinal| args.get(ordinal))
                    .copied()
                    .map(unwrap_alias_type_ref);
                first.map(|arg_ref| {
                    let sym = resolve_type_ref_symbol(arg_ref);
                    let label = match syntax.type_references.type_reference(arg_ref) {
                        TypeReferenceNode::Named(ident)
                        | TypeReferenceNode::Generic {
                            base_name: ident, ..
                        } => ident.as_str(syntax).to_owned(),
                        _ => "<unknown>".to_owned(),
                    };
                    (sym, label)
                })
            }
            _ => None,
        }
    } else if let Some(ProductOperandType::Generic { arguments, .. }) =
        graph.types.try_get(s_op.structural_type)
        && let Some(constructor) = resolve_operand_symbol(s_op.structural_type)
        && let Some(arg_list) = graph.type_arguments.span(*arguments)
        && let Some(ordinal) = storage_parameter(constructor, arg_list.len())
        && let Some(&first_arg) = arg_list.get(ordinal)
    {
        let sym = resolve_operand_symbol(first_arg);
        let label = match graph.types.try_get(first_arg) {
            Some(ProductOperandType::Named(nh))
            | Some(ProductOperandType::Generic { name: nh, .. }) => graph
                .names
                .try_get(*nh)
                .map(|entry| entry.text.as_ref().to_owned())
                .unwrap_or_else(|| "<unknown>".to_owned()),
            _ => "<unknown>".to_owned(),
        };
        Some((sym, label))
    } else {
        None
    };

    let Some((stored_sym, stored_label)) = storage_stored else {
        return Err(Diagnostic::error(format!(
            "`{s_authored}` is an ordinary value type; `NativeAccess` requires `LayoutStorage<T, L>`"
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    };
    if let (Some(stored_sym), Some(expected_sym)) = (stored_sym, t_symbol)
        && stored_sym != expected_sym
    {
        return Err(Diagnostic::error(format!(
            "storage represents `{stored_label}`, but the operation requires `{t_authored}`"
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    }

    // 2. Validate P: must be a domain-qualified type `T in D` where D carries an `access` policy,
    //    and whose carrier base matches T.
    let (p_has_access_policy, p_base_symbol) =
        if let Some(expanded) = unwrap_operand_to_alias_ref(p_op.structural_type) {
            if let TypeReferenceNode::Constrained {
                base_type: base,
                constraints,
            } = syntax.type_references.type_reference(expanded)
            {
                let base_ref = unwrap_alias_type_ref(*base);
                let base_sym = resolve_type_ref_symbol(base_ref);
                let base_name = match syntax.type_references.type_reference(base_ref) {
                    TypeReferenceNode::Named(ident)
                    | TypeReferenceNode::Generic {
                        base_name: ident, ..
                    } => Some(ident.as_str(syntax)),
                    _ => None,
                };
                let constraint_slice = syntax.type_references.constraints(*constraints);
                let constraint_count = constraint_slice.len();
                let has_policy =
                    constraint_slice
                        .iter()
                        .enumerate()
                        .any(|(constraint_index, constraint)| {
                            let domain_item = resolved
                                .constraint_domain(dense, expanded, constraint_index)
                                .or_else(|| {
                                    (constraint_count == 1)
                                        .then(|| resolved.type_symbol(dense, expanded))
                                        .flatten()
                                })
                                .and_then(find_item_by_symbol)
                                .or_else(|| {
                                    let authored = constraint.name.as_str(syntax);
                                    let author_source = constraint.name.source_span().source_id;
                                    let argument_count = syntax
                                        .type_references
                                        .type_reference_handles(constraint.arguments)
                                        .len();
                                    resolve_named_decl_in_source(
                                        author_source,
                                        authored,
                                        argument_count,
                                        0,
                                    )
                                    .or_else(|| {
                                        if !authored.starts_with('|') && !authored.contains("::") {
                                            let owner = base_name?;
                                            let qualified = format!("{owner}::{authored}");
                                            resolve_named_decl_in_source(
                                                author_source,
                                                &qualified,
                                                argument_count,
                                                0,
                                            )
                                        } else {
                                            None
                                        }
                                    })
                                    .map(|(item, _)| item)
                                });
                            domain_item.is_some_and(|item| {
                                matches!(
                                    syntax.root_item(item),
                                    Item::Domain(dom) if dom.access_policy.is_some()
                                )
                            })
                        });
                (has_policy, base_sym)
            } else {
                (false, None)
            }
        } else if let Some(ProductOperandType::Constrained { base, constraints }) =
            graph.types.try_get(p_op.structural_type)
        {
            let base_sym = resolve_operand_symbol(*base);
            let has_policy = graph.constraints.span(*constraints).is_some_and(|entries| {
                entries.iter().any(|constraint| {
                    let name_handle = match constraint {
                        ProductOperandConstraint::Named(nh)
                        | ProductOperandConstraint::Domain { name: nh, .. } => Some(*nh),
                        ProductOperandConstraint::Arithmetic(_)
                        | ProductOperandConstraint::Invalid => None,
                    };
                    name_handle
                        .and_then(|nh| graph.names.try_get(nh))
                        .and_then(|entry| entry.declaration)
                        .and_then(find_item_by_span)
                        .is_some_and(|(item, _)| {
                            matches!(
                                syntax.root_item(item),
                                Item::Domain(dom) if dom.access_policy.is_some()
                            )
                        })
                })
            });
            (has_policy, base_sym)
        } else {
            (false, None)
        };

    if !p_has_access_policy {
        return Err(Diagnostic::error(
            "resident placement index P must carry an evaluated observation-backed access policy",
        )
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    }
    if let (Some(base_sym), Some(expected_sym)) = (p_base_symbol, t_symbol)
        && base_sym != expected_sym
    {
        return Err(Diagnostic::error(
            "resident placement index P must qualify the semantic type T",
        )
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration_selection::product_operands::{
        ProductArrayLength, ProductOperandName, ProductOperandType, ProductStaticApplication,
        ProductStaticOperand, ProductStaticOperandGraph,
    };
    use application_identity::const_value::CanonicalConstValue;
    use source_admission::{SourceFile, SourceOrigin, SourceResolutionStratum};
    use source_text::Span;
    use std::sync::Arc;

    fn test_source_map() -> (SourceMap, SourceId, SourceId) {
        let provider_source = "public boundary trait Reading<const Tag: u64> {
    machine total() -> u64 reaches none;
}
public data Mode [copy] { case Read; case Write; }
public data Foreign [copy] { case Read; }
public boundary trait Mapping<const M: Mode> {
    machine map() -> u64 reaches none;
}
public boundary trait Qualified<T> {
    machine value() -> u64 reaches none;
}
public boundary trait Plain {
    machine total() -> u64 reaches none;
}
FirstReading<T, const Tag: u64> satisfies Reading<Tag> {
    machine total() -> u64 { 1100u64 }
}
data Holder<T> { value: T; }
data Tag {}
domain Tag::Left;
domain Tag::Right;
";
        let build_source = "use main/provider.omg;
machine build() {}
";
        let provider_id = SourceId(0);
        let build_id = SourceId(1);
        let provider_file = SourceFile {
            source_id: provider_id,
            origin: SourceOrigin::User,
            resolution_stratum: SourceResolutionStratum::Base,
            dependency_scope: DependencyScope::Product,
            package_identity: None,
            path: std::path::Path::new("main/provider.omg").into(),
            package_root: std::path::Path::new(".").into(),
            source: source_admission::SlabStr::from(provider_source),
        };
        let build_file = SourceFile {
            source_id: build_id,
            origin: SourceOrigin::User,
            resolution_stratum: SourceResolutionStratum::Base,
            dependency_scope: DependencyScope::Build,
            package_identity: None,
            path: std::path::Path::new("build.omg").into(),
            package_root: std::path::Path::new(".").into(),
            source: source_admission::SlabStr::from(build_source),
        };
        let map = SourceMap::from_files(vec![provider_file, build_file]);
        (map, provider_id, build_id)
    }

    fn const_u64_operand(
        graph: &mut ProductStaticOperandGraph,
        value: u64,
    ) -> arena::Handle<ProductStaticOperand> {
        let spelling = value.to_string();
        let encoding = format!("integer3:u64{}:{spelling}", spelling.len());
        let value_type = graph.types.insert(ProductOperandType::CanonicalConst(
            CanonicalConstValue::new("u64", encoding, spelling),
        ));
        graph.operands.insert(ProductStaticOperand {
            structural_type: value_type,
            ..Default::default()
        })
    }

    fn named_type_operand(
        graph: &mut ProductStaticOperandGraph,
        name: &str,
        span: SourceSpan,
    ) -> arena::Handle<ProductStaticOperand> {
        let name_handle = graph.names.insert(ProductOperandName {
            text: Box::from(name),
            source_span: span,
            ..Default::default()
        });
        let value_type = graph.types.insert(ProductOperandType::Named(name_handle));
        graph.operands.insert(ProductStaticOperand {
            structural_type: value_type,
            ..Default::default()
        })
    }

    fn holder_array_operand(
        graph: &mut ProductStaticOperandGraph,
        span: SourceSpan,
    ) -> arena::Handle<ProductStaticOperand> {
        let u64_name = graph.names.insert(ProductOperandName {
            text: Box::from("u64"),
            source_span: span,
            ..Default::default()
        });
        let u64_ty = graph.types.insert(ProductOperandType::Named(u64_name));
        let holder_name = graph.names.insert(ProductOperandName {
            text: Box::from("Holder"),
            source_span: span,
            ..Default::default()
        });
        let holder_arguments = graph.type_arguments.insert_many([u64_ty]);
        let holder_type = graph.types.insert(ProductOperandType::Generic {
            name: holder_name,
            lifetimes: arena::HandleSpan::default(),
            arguments: holder_arguments,
        });
        let array_type = graph.types.insert(ProductOperandType::Array {
            element: holder_type,
            length: ProductArrayLength::Literal(2),
        });
        graph.operands.insert(ProductStaticOperand {
            structural_type: array_type,
            ..Default::default()
        })
    }

    fn root_graph(
        root_name: &str,
        span: SourceSpan,
        build_args: impl FnOnce(
            &mut ProductStaticOperandGraph,
        ) -> Vec<arena::Handle<ProductStaticOperand>>,
    ) -> ProductStaticOperandGraph {
        let mut graph = ProductStaticOperandGraph::default();
        let path = graph.names.insert_many([ProductOperandName {
            text: Box::from(root_name),
            source_span: span,
            ..Default::default()
        }]);
        let arguments = build_args(&mut graph);
        let app = graph.applications.insert(ProductStaticApplication {
            lifetimes: arena::HandleSpan::default(),
            arguments: graph.static_arguments.insert_many(arguments),
            member: arena::Handle::default(),
        });
        graph.root = graph.operands.insert(ProductStaticOperand {
            path,
            application: app,
            ..Default::default()
        });
        graph
    }

    #[test]
    fn applied_provider_operands_capture_valid_and_refuse_mismatches() {
        let (files, provider_id, build_id) = test_source_map();
        let parsed = crate::ParsedStageSources::parse(
            Arc::new(files.clone()),
            vec![provider_id, build_id],
            vec![],
        )
        .expect("test sources parse");
        let mut request = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(
            parsed.syntax.into_trees(),
        );
        request.sources = Some(Arc::new(files.clone()));
        let indexed = syntax_trees_to_symbol_resolved_trees::index_product_declarations(request);
        assert!(indexed.is_ok(), "test sources resolve");
        let syntax = &indexed.ast;
        let dense = &indexed.dense_index;
        let resolved = &indexed.side_table;
        let find_handle = |name: &str| {
            syntax
                .root_item_handles()
                .iter()
                .copied()
                .find(|&handle| match syntax.root_item(handle) {
                    Item::Trait(def) => def.name.as_str(syntax) == name,
                    Item::Conformance(conf) => conf
                        .alias
                        .as_ref()
                        .is_some_and(|a| a.as_str(syntax) == name),
                    _ => false,
                })
                .expect("item exists")
        };
        let reading_handle = find_handle("Reading");
        let plain_handle = find_handle("Plain");
        let first_reading_handle = find_handle("FirstReading");
        let build_span = SourceSpan::new(build_id, Span::new(0, 1));
        let rejoin = |original: &SourceFile| Some(original.source_id);

        let mapping = |name: &str| {
            let graph = root_graph("Mapping", build_span, |graph| {
                vec![named_type_operand(graph, name, build_span)]
            });
            capture_applied_provider_operand(
                syntax,
                dense,
                resolved,
                &files,
                &files,
                DependencyScope::Product,
                find_handle("Mapping"),
                "Mapping",
                "Mapping",
                build_id,
                &graph,
                &rejoin,
            )
            .map(|(_, id)| id)
        };
        let read = mapping("Mode::Read").expect("read mode");
        let write = mapping("Mode::Write").expect("write mode");
        assert_ne!(read, write);
        assert!(mapping("Foreign::Read").is_err());
        assert!(mapping("Mode::Unknown").is_err());

        // Positive 1: Reading<17u64>
        let reading_graph = root_graph("Reading", build_span, |graph| {
            vec![const_u64_operand(graph, 17)]
        });
        let (captured_reading, reading_id) = capture_applied_provider_operand(
            syntax,
            dense,
            resolved,
            &files,
            &files,
            DependencyScope::Product,
            reading_handle,
            "Reading",
            "Reading",
            build_id,
            &reading_graph,
            &rejoin,
        )
        .expect("Reading<17> captures cleanly");
        assert!(reading_id.contains("Reading<const(u64:"));
        assert!(
            captured_reading
                .operands
                .get(captured_reading.root)
                .declaration
                .is_some()
        );

        let root = std::ptr::from_ref(captured_reading.operands.get(captured_reading.root));
        let identity = SideTableProviderSelectionIdentity::from_operand(
            symbol_resolved_trees::side_table::SymbolId::new(1).unwrap(),
            "Reading".into(),
            Some((captured_reading, reading_id)),
        );
        let (_, retained) = identity.into_retained(&files).unwrap();
        let retained = retained.unwrap();
        assert_eq!(
            root,
            std::ptr::from_ref(retained.graph.operands.get(retained.graph.root))
        );

        // Positive 2: FirstReading<[Holder<u64>; 2], 17u64>
        let provider_graph = root_graph("FirstReading", build_span, |graph| {
            vec![
                holder_array_operand(graph, build_span),
                const_u64_operand(graph, 17),
            ]
        });
        let (captured_provider, provider_id) = capture_applied_provider_operand(
            syntax,
            dense,
            resolved,
            &files,
            &files,
            DependencyScope::Product,
            first_reading_handle,
            "FirstReading",
            "FirstReading",
            build_id,
            &provider_graph,
            &rejoin,
        )
        .expect("FirstReading<[Holder<u64>; 2], 17> captures cleanly");
        assert!(provider_id.contains("FirstReading<["));
        assert!(provider_id.contains("Holder<u64>; 2]"));
        assert!(
            captured_provider
                .names
                .iter()
                .any(|(_, entry)| entry.text.as_ref() == "Holder" && entry.declaration.is_some()),
            "nested user type Holder must retain its declaration anchor"
        );

        // Negative 1: arity mismatch refused fail-closed
        let wrong_arity = root_graph("FirstReading", build_span, |graph| {
            vec![const_u64_operand(graph, 17)]
        });
        let error = capture_applied_provider_operand(
            syntax,
            dense,
            resolved,
            &files,
            &files,
            DependencyScope::Product,
            first_reading_handle,
            "FirstReading",
            "FirstReading",
            build_id,
            &wrong_arity,
            &rejoin,
        )
        .expect_err("arity mismatch must be refused");
        assert_eq!(
            error[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::ProviderApplicationMismatch
            ))
        );

        // Negative 2: non-generic declaration given static args refused
        let non_generic = root_graph("Plain", build_span, |graph| {
            vec![const_u64_operand(graph, 1)]
        });
        assert!(
            capture_applied_provider_operand(
                syntax,
                dense,
                resolved,
                &files,
                &files,
                DependencyScope::Product,
                plain_handle,
                "Plain",
                "Plain",
                build_id,
                &non_generic,
                &rejoin,
            )
            .is_err()
        );

        // Negative 3: const parameter given non-const type refused
        let type_for_const = root_graph("Reading", build_span, |graph| {
            vec![named_type_operand(graph, "u64", build_span)]
        });
        assert!(
            capture_applied_provider_operand(
                syntax,
                dense,
                resolved,
                &files,
                &files,
                DependencyScope::Product,
                reading_handle,
                "Reading",
                "Reading",
                build_id,
                &type_for_const,
                &rejoin,
            )
            .is_err()
        );

        // Negative 4: type parameter given const value refused
        let const_for_type = root_graph("FirstReading", build_span, |graph| {
            vec![const_u64_operand(graph, 1), const_u64_operand(graph, 17)]
        });
        assert!(
            capture_applied_provider_operand(
                syntax,
                dense,
                resolved,
                &files,
                &files,
                DependencyScope::Product,
                first_reading_handle,
                "FirstReading",
                "FirstReading",
                build_id,
                &const_for_type,
                &rejoin,
            )
            .is_err()
        );

        // Positive 3: constrained domain arguments anchor declarations and normalize order
        let qualified_handle = find_handle("Qualified");
        let make_constrained = |domains: &[&str]| {
            root_graph("Qualified", build_span, |graph| {
                let tag_name = graph.names.insert(ProductOperandName {
                    text: Box::from("Tag"),
                    source_span: build_span,
                    ..Default::default()
                });
                let base = graph.types.insert(ProductOperandType::Named(tag_name));
                let constraint_nodes: Vec<_> = domains
                    .iter()
                    .map(|domain| {
                        let domain_name = graph.names.insert(ProductOperandName {
                            text: Box::from(*domain),
                            source_span: build_span,
                            ..Default::default()
                        });
                        ProductOperandConstraint::Named(domain_name)
                    })
                    .collect();
                let constraints = graph.constraints.insert_many(constraint_nodes);
                let constrained = graph
                    .types
                    .insert(ProductOperandType::Constrained { base, constraints });
                vec![graph.operands.insert(ProductStaticOperand {
                    structural_type: constrained,
                    ..Default::default()
                })]
            })
        };
        let left_right = make_constrained(&["Tag::Left", "Tag::Right"]);
        let right_left = make_constrained(&["Tag::Right", "Tag::Left"]);
        let (captured_lr, id_lr) = capture_applied_provider_operand(
            syntax,
            dense,
            resolved,
            &files,
            &files,
            DependencyScope::Product,
            qualified_handle,
            "Qualified",
            "Qualified",
            build_id,
            &left_right,
            &rejoin,
        )
        .expect("constrained domain argument captures cleanly");
        let (_, id_rl) = capture_applied_provider_operand(
            syntax,
            dense,
            resolved,
            &files,
            &files,
            DependencyScope::Product,
            qualified_handle,
            "Qualified",
            "Qualified",
            build_id,
            &right_left,
            &rejoin,
        )
        .expect("reordered constrained domain argument captures cleanly");
        assert_eq!(id_lr, id_rl, "domain constraint sets normalize order");
        assert!(
            captured_lr
                .names
                .iter()
                .any(|(_, entry)| entry.text.as_ref() == "Tag::Left" && entry.declaration.is_some()),
            "domain declaration anchor must be retained"
        );

        // Negative 5: empty constraint set and unknown domain fail closed
        let empty_constraints = make_constrained(&[]);
        assert!(
            capture_applied_provider_operand(
                syntax,
                dense,
                resolved,
                &files,
                &files,
                DependencyScope::Product,
                qualified_handle,
                "Qualified",
                "Qualified",
                build_id,
                &empty_constraints,
                &rejoin,
            )
            .is_err()
        );
        let unknown_domain = make_constrained(&["Tag::Missing"]);
        assert!(
            capture_applied_provider_operand(
                syntax,
                dense,
                resolved,
                &files,
                &files,
                DependencyScope::Product,
                qualified_handle,
                "Qualified",
                "Qualified",
                build_id,
                &unknown_domain,
                &rejoin,
            )
            .is_err()
        );
    }
}
