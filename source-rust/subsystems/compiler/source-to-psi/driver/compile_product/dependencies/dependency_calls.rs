pub(crate) fn build_side_table_dependency_calls(
    elaboration: &terminal_check_tables::program::Elaboration,
    module: &terminal_psi::TerminalModule,
    collected_calls: &[prepared_typed_trees_to_lowered_program::SideTableCallSite],
    imports: &[crate::source_symbols::SourceScopedTopLevelBinding],
) -> Vec<lowered_source_publication::SourceDependencyCallSummary> {
    use semantic_vocabulary::{
        InvocationSite, SourceLocator, dependency_reach::DependencyCallOrigin,
    };

    if collected_calls.is_empty() || imports.is_empty() {
        return Vec::new();
    }
    // Resolve each lowered call against the importing file's own alias using
    // O(1) flat hash tables instead of per-call binary searches.
    let hash_alias = |source_id: usize, alias: &str| -> (u64, u64) {
        let mut hash = 0xcbf29ce484222325u64;
        for &byte in alias.as_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x100000001b3);
        }
        (source_id as u64, hash)
    };
    let mut alias_entries: Vec<(
        usize,
        &str,
        Option<(&str, semantic_vocabulary::PackageKeyIdentity)>,
    )> = Vec::with_capacity(imports.len());
    let mut alias_heads: arena::FlatFnvMap<(u64, u64), u32> =
        arena::FlatFnvMap::with_capacity(imports.len());
    let mut alias_next: Vec<u32> = Vec::with_capacity(imports.len());
    for binding in imports {
        let Some((alias, _)) = binding.file_import_alias() else {
            continue;
        };
        let source_id = binding.reference_source().0;
        let bucket_key = hash_alias(source_id, alias);
        let entry_index = alias_entries.len() as u32;
        let previous = alias_heads.get(bucket_key).copied().unwrap_or(u32::MAX);
        alias_entries.push((source_id, alias, binding.dependency_edge()));
        alias_next.push(previous);
        alias_heads.insert(bucket_key, entry_index);
    }

    const AMBIGUOUS_SPAN: u32 = u32::MAX - 1;
    let span_key = |span: source_text::SourceSpan| -> (u64, u64) {
        (
            ((span.source_id.0 as u64) << 32) | (span.span.start as u64),
            span.span.end as u64,
        )
    };
    let mut call_paths: Vec<&str> = Vec::with_capacity(collected_calls.len());
    let mut span_to_path: arena::FlatFnvMap<(u64, u64), u32> =
        arena::FlatFnvMap::with_capacity(collected_calls.len());
    for call in collected_calls {
        let key = span_key(call.span);
        let path = call.path.as_ref();
        match span_to_path.get(key).copied() {
            None => {
                let slot = call_paths.len() as u32;
                call_paths.push(path);
                span_to_path.insert(key, slot);
            }
            Some(AMBIGUOUS_SPAN) => {}
            Some(existing_slot) => {
                if call_paths[existing_slot as usize] != path {
                    span_to_path.insert(key, AMBIGUOUS_SPAN);
                }
            }
        }
    }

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
                let Some(&path_slot) = span_to_path.get(span_key(span)) else {
                    continue;
                };
                if path_slot == AMBIGUOUS_SPAN {
                    continue;
                }
                let path = call_paths[path_slot as usize];
                let Some(alias) = SourceLocator::parse(path)
                    .and_then(|locator| locator.alias)
                    .or_else(|| SourceLocator::alias_component(path))
                else {
                    continue;
                };
                let mut cursor = alias_heads
                    .get(hash_alias(span.source_id.0, alias))
                    .copied()
                    .unwrap_or(u32::MAX);
                let mut matched_edge: Option<
                    Option<(&str, semantic_vocabulary::PackageKeyIdentity)>,
                > = None;
                let mut ambiguous = false;
                while cursor != u32::MAX {
                    let (entry_source, entry_alias, entry_edge) = alias_entries[cursor as usize];
                    if entry_source == span.source_id.0
                        && entry_alias == alias
                        && matched_edge.replace(entry_edge).is_some()
                    {
                        ambiguous = true;
                        break;
                    }
                    cursor = alias_next[cursor as usize];
                }
                if ambiguous {
                    continue;
                }
                let Some(edge) = matched_edge else {
                    continue;
                };
                let origin = edge.map(|(alias, package)| DependencyCallOrigin {
                    alias: alias.into(),
                    package,
                });
                out.push(lowered_source_publication::SourceDependencyCallSummary {
                    machine: machine.id,
                    site,
                    path: Box::from(path),
                    span,
                    origin,
                });
            }
        };

    let mut summaries = Vec::new();
    for machine in &module.machines {
        collect_machine(machine, &mut summaries);
    }
    summaries
}
