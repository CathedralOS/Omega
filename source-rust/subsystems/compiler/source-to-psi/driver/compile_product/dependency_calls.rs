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

    let collect_machine =
        |machine: &terminal_psi::TerminalMachine,
         out: &mut Vec<lowered_source_publication::SourceDependencyCallSummary>| {
            let Some(machine_sources) = elaboration.sources.get(machine.id) else {
                return;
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
                    InvocationSite::ExternalCompletion(edge)
                    | InvocationSite::InvokeNoNormal(edge) => machine_sources
                        .edges
                        .get(edge)
                        .and_then(|origin| origin.span()),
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
                out.push(lowered_source_publication::SourceDependencyCallSummary {
                    machine: machine.id,
                    site,
                    path: path.to_owned(),
                    span,
                    origin,
                });
            }
        };

    let machines = &elaboration.module.machines;
    if worker_budget::current_workers() > 1 && machines.len() >= 128 {
        use worker_budget::prelude::*;
        let chunk_results: Vec<Vec<lowered_source_publication::SourceDependencyCallSummary>> =
            machines
                .par_chunks(128)
                .map(|chunk| {
                    let mut local = Vec::new();
                    for machine in chunk {
                        collect_machine(machine, &mut local);
                    }
                    local
                })
                .collect();
        let total: usize = chunk_results.iter().map(Vec::len).sum();
        let mut summaries = Vec::with_capacity(total);
        for local in chunk_results {
            summaries.extend(local);
        }
        summaries
    } else {
        let mut summaries = Vec::new();
        for machine in machines {
            collect_machine(machine, &mut summaries);
        }
        summaries
    }
}
