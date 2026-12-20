pub(super) fn build_side_table_calling_locations(
    module: &terminal_psi::TerminalModule,
    ast: &syntax_trees::SyntaxTrees,
    files: &crate::source_inputs::SourceMap,
) -> Vec<(terminal_psi::TerminalIdentityIndex, String, u32, u32)> {
    if module.interfaces.calling_policy_requests.is_empty() {
        return Vec::new();
    }
    let mut locations = Vec::new();
    for request in &module.interfaces.calling_policy_requests {
        let Ok(declaration) = request.declaration else {
            continue;
        };
        if locations.iter().any(|&(id, _, _, _)| id == declaration) {
            continue;
        }
        let target_name = request
            .display_name
            .rsplit("::")
            .next()
            .unwrap_or(request.display_name.as_str());
        let span = ast.root_item_handles().iter().find_map(|&handle| {
            let syntax_trees::item::Item::Trait(trait_def) = ast.root_item(handle) else {
                return None;
            };
            if trait_def.name.as_str(ast) != target_name {
                return None;
            }
            ast.type_references
                .type_reference_handles(trait_def.parents)
                .iter()
                .find_map(|&parent_ref| {
                    let syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } =
                        ast.type_references.type_reference(parent_ref)
                    else {
                        return None;
                    };
                    let base = base_name.as_str(ast);
                    (base == "Calling" || base.ends_with("::Calling"))
                        .then_some(base_name.source_span())
                })
                .or_else(|| Some(trait_def.name.source_span()))
        });
        let Some(span) = span else {
            continue;
        };
        let Some(file) = files.file_at(span) else {
            continue;
        };
        let prefix = file.source.get(..span.span.start).unwrap_or("");
        let line = u32::try_from(prefix.bytes().filter(|&b| b == b'\n').count() + 1).unwrap_or(1);
        let col_bytes = prefix.rsplit('\n').next().map_or(0, str::len);
        let column = u32::try_from(col_bytes + 1).unwrap_or(1);
        let display_path = file
            .logical_filename()
            .unwrap_or_else(|_| file.path.display().to_string());
        locations.push((declaration, display_path, line, column));
    }
    locations.sort_unstable_by_key(|&(id, _, _, _)| id);
    locations.dedup_by_key(|(id, _, _, _)| *id);
    locations
}

pub(crate) fn build_side_table_dependency_calls(
    elaboration: &terminal_check_tables::program::Elaboration,
    collected_calls: &[prepared_typed_trees_to_lowered_program::SideTableCallSite],
    imports: &[crate::source_symbols::SourceScopedTopLevelBinding],
) -> Vec<lowered_source_publication::SourceDependencyCallSummary> {
    use semantic_vocabulary::{
        InvocationSite, SourceLocator, dependency_reach::DependencyCallOrigin,
    };

    if collected_calls.is_empty() || imports.is_empty() {
        return Vec::new();
    }
    // Resolve each lowered call against the importing file's own alias.
    // The same package can be reached through distinct dependency edges.
    let mut alias_edges: Vec<_> = imports
        .iter()
        .filter_map(|binding| {
            let (alias, _) = binding.file_import_alias()?;
            Some((
                (binding.reference_source().0, alias),
                binding.dependency_edge(),
            ))
        })
        .collect();
    alias_edges.sort_unstable_by_key(|&(key, _)| key);
    let span_key =
        |span: source_text::SourceSpan| (span.source_id.0, span.span.start, span.span.end);
    let mut calls_by_span: Vec<((usize, usize, usize), &str)> = collected_calls
        .iter()
        .map(|call| (span_key(call.span), call.path.as_str()))
        .collect();
    calls_by_span.sort_unstable();
    calls_by_span.dedup();

    let mut summaries = Vec::new();
    for machine in &elaboration.module.machines {
        let Some(machine_sources) = elaboration.sources.get(machine.id) else {
            continue;
        };
        let sites = machine
            .module_invocations()
            .map(|invocation| invocation.site)
            .chain(
                machine
                    .boundary_invocations()
                    .map(|invocation| invocation.site),
            );
        for site in sites {
            let span = match site {
                InvocationSite::Operation(operation) => machine_sources
                    .operations
                    .get(operation)
                    .and_then(|origin| origin.span()),
                InvocationSite::ExternalCompletion(edge) | InvocationSite::InvokeNoNormal(edge) => {
                    machine_sources
                        .edges
                        .get(edge)
                        .and_then(|origin| origin.span())
                }
                InvocationSite::Cleanup { .. } => None,
            };
            let Some(span) = span else {
                continue;
            };
            let key = span_key(span);
            let start = calls_by_span.partition_point(|&(candidate, _)| candidate < key);
            let mut matching_paths = calls_by_span[start..]
                .iter()
                .take_while(|&&(candidate, _)| candidate == key);
            let Some(&(_, path)) = matching_paths.next() else {
                continue;
            };
            if matching_paths.next().is_some() {
                continue;
            }
            let Some(alias) = SourceLocator::parse(path)
                .and_then(|locator| locator.alias)
                .or_else(|| SourceLocator::alias_component(path))
            else {
                continue;
            };
            let key = (span.source_id.0, alias);
            let start = alias_edges.partition_point(|&(candidate, _)| candidate < key);
            let end = alias_edges.partition_point(|&(candidate, _)| candidate <= key);
            let [(_, edge)] = &alias_edges[start..end] else {
                continue;
            };
            let origin = edge.map(|(alias, package)| DependencyCallOrigin {
                alias: alias.to_owned(),
                package,
            });
            summaries.push(lowered_source_publication::SourceDependencyCallSummary {
                machine: machine.id,
                site,
                path: path.to_owned(),
                span,
                origin,
            });
        }
    }
    summaries
}
